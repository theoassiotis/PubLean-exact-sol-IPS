module

public import InterlacingDiffusions.Reflection.ClosedUnequalReflection

/-! Construct continuous physical rows recursively from driving paths
with weakly interlacing initial values, including one common starting point. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Reflection

/-- Driving paths for the ordinary Gelfand–Tsetlin array. Only the initial
values of adjacent driving rows must interlace. -/
structure ClosedGTInputs where
  path (k : ℕ) : Fin (k + 1) → C(ℝ≥0, ℝ)
  initial (k : ℕ) : unequalInterlaces (fun i => path (k + 1) i 0) (fun i => path k i 0)

private def closedGTWithBounds (D : ClosedGTInputs) :
    (k : ℕ) → {r : Fin (k + 1) → C(ℝ≥0, ℝ) //
      (∀ t, Monotone (fun i => r i t)) ∧ ∀ i, r i 0 = D.path k i 0}
  | 0 => ⟨D.path 0, fun t i j _ => by
    have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    exact le_of_eq (congrArg (fun k => D.path 0 k t) hij), fun _ => rfl⟩
  | k + 1 =>
    let q := closedGTWithBounds D k
    let E : ClosedUnequalData k :=
      ⟨D.path (k + 1), q.val, q.property.1, by
        simpa only [q.property.2] using D.initial k⟩
    ⟨closedUnequalReflection E, closedUnequalReflection_monotone E,
      closedUnequalReflection_initial E⟩

/-- The continuous position of the chosen row and coordinate. -/
@[no_expose]
def closedGTMap (D : ClosedGTInputs) (k : ℕ) : Fin (k + 1) → C(ℝ≥0, ℝ) :=
  (closedGTWithBounds D k).val

theorem closedGTMap_ordered (D : ClosedGTInputs) (k : ℕ) (t : ℝ≥0) :
    Monotone (fun i => closedGTMap D k i t) :=
  (closedGTWithBounds D k).property.1 t

theorem closedGTMap_initial (D : ClosedGTInputs) (k : ℕ) (i : Fin (k + 1)) :
    closedGTMap D k i 0 = D.path k i 0 :=
  (closedGTWithBounds D k).property.2 i

theorem closedGTMap_bottom (D : ClosedGTInputs) : closedGTMap D 0 = D.path 0 := by
  unfold closedGTMap
  rw [closedGTWithBounds]

/-- The data for constructing either adjacent pair of rows. -/
def closedGTStep (D : ClosedGTInputs) (k : ℕ) : ClosedUnequalData k :=
  ⟨D.path (k + 1), closedGTMap D k, closedGTMap_ordered D k, by
    simpa only [closedGTMap_initial] using D.initial k⟩

theorem closedGTMap_succ (D : ClosedGTInputs) (k : ℕ) :
    closedGTMap D (k + 1) = closedUnequalReflection (closedGTStep D k) := by
  unfold closedGTStep closedGTMap
  rw [closedGTWithBounds]

theorem closedGTMap_interlaces (D : ClosedGTInputs) (k : ℕ) (t : ℝ≥0) :
    unequalInterlaces (fun i => closedGTMap D (k + 1) i t) (fun i => closedGTMap D k i t) := by
  rw [closedGTMap_succ]
  exact closedUnequalReflection_interlaces (closedGTStep D k) t

/-- Every row uses only the past of the drivers up through that row. -/
theorem adapted_closedGTMap {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (D : Ω → ClosedGTInputs)
    (h : ∀ k i, Adapted F (fun t ω => (D ω).path k i t)) :
    ∀ k i, Adapted F (fun t ω => closedGTMap (D ω) k i t) := by
  intro k
  induction k with
  | zero => simpa only [closedGTMap_bottom] using h 0
  | succ k ih =>
    intro i
    simpa only [closedGTMap_succ] using
      adapted_closedUnequalReflection F (fun ω => closedGTStep (D ω) k) (h (k+1)) ih i

/-- A compact-prefix bound for each physical row when the driving paths are
perturbed by at most a common amount in all rows up to that row. -/
theorem closedGTMap_stability (D E : ClosedGTInputs) {ε : ℝ} (hε : 0 ≤ ε)
    (T : ℝ≥0) (k : ℕ)
    (h : ∀ j ≤ k, ∀ i s, s ≤ T → |D.path j i s - E.path j i s| ≤ ε) :
    ∀ i s, s ≤ T → |closedGTMap D k i s - closedGTMap E k i s| ≤ (2 * (k : ℝ) + 1) * ε := by
  induction k with
  | zero =>
    intro i s hs
    simpa only [closedGTMap_bottom, Nat.cast_zero, mul_zero, zero_add, one_mul] using
      h 0 le_rfl i s hs
  | succ k ih =>
    intro i s hs
    rw [closedGTMap_succ, closedGTMap_succ]
    have hold : 0 ≤ (2 * (k : ℝ) + 1) * ε := by positivity
    have hstep := closedUnequalReflection_stability (closedGTStep D k) (closedGTStep E k)
      hε hold s
      (fun i u hu => h (k+1) le_rfl i u (hu.trans hs))
      (fun i u hu => ih (fun j hj => h j (hj.trans k.le_succ)) i u (hu.trans hs)) i
    convert hstep using 1
    push_cast
    ring

end InterlacingDiffusions.Reflection
