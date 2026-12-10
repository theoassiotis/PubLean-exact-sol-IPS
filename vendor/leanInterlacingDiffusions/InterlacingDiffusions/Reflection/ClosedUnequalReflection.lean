module

public import InterlacingDiffusions.Reflection.InitialContactSkorokhodMap
public import InterlacingDiffusions.Reflection.Interlacing
public import InterlacingDiffusions.Reflection.OneWallAdapted

/-! Coordinate reflection for ordinary adjacent rows with possibly
coincident starting positions. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Reflection

/-- The two adjacent rows of data for ordinary unequal-size reflection. -/
structure ClosedUnequalData (n : ℕ) where
  input : Fin (n + 2) → C(ℝ≥0, ℝ)
  walls : Fin (n + 1) → C(ℝ≥0, ℝ)
  ordered (t : ℝ≥0) : Monotone (fun i => walls i t)
  initial : unequalInterlaces (fun i => input i 0) (fun i => walls i 0)

/-- Data for an interior coordinate, which has two moving walls. -/
def ClosedUnequalData.interior {n : ℕ} (D : ClosedUnequalData n) (i : Fin n) :
    ClosedWallData where
  input := D.input i.castSucc.succ
  lower := D.walls i.castSucc
  upper := D.walls i.succ
  wall_order t := D.ordered t i.castSucc_le_succ
  initial_lower := (D.initial i.castSucc).2
  initial_upper := (D.initial i.succ).1

/-- The actual continuous position of each reflected coordinate.
The outer two coordinates use the ordinary one-wall maps. -/
def closedUnequalReflection {n : ℕ} (D : ClosedUnequalData n) :
    Fin (n + 2) → C(ℝ≥0, ℝ) :=
  Fin.cons ⟨upperPath (D.input 0) (D.walls 0),
    continuous_upperPath (D.input 0) (D.walls 0)⟩
    (Fin.snoc (fun i => closedWallMap (D.interior i))
      ⟨lowerPath (D.input (Fin.last (n + 1))) (D.walls (Fin.last n)),
        continuous_lowerPath (D.input (Fin.last (n + 1))) (D.walls (Fin.last n))⟩)

@[simp] theorem closedUnequalReflection_zeroIndex {n : ℕ} (D : ClosedUnequalData n)
    (t : ℝ≥0) :
    closedUnequalReflection D 0 t = upperPath (D.input 0) (D.walls 0) t := by
  simp [closedUnequalReflection]

@[simp] theorem closedUnequalReflection_interior {n : ℕ} (D : ClosedUnequalData n)
    (i : Fin n) :
    closedUnequalReflection D i.castSucc.succ = closedWallMap (D.interior i) := by
  simp [closedUnequalReflection]

@[simp] theorem closedUnequalReflection_last {n : ℕ} (D : ClosedUnequalData n)
    (t : ℝ≥0) :
    closedUnequalReflection D (Fin.last (n + 1)) t =
      lowerPath (D.input (Fin.last (n + 1))) (D.walls (Fin.last n)) t := by
  change closedUnequalReflection D (Fin.last n).succ t = _
  simp [closedUnequalReflection]

theorem closedUnequalReflection_interlaces {n : ℕ} (D : ClosedUnequalData n) (t : ℝ≥0) :
    unequalInterlaces (fun i => closedUnequalReflection D i t) (fun i => D.walls i t) := by
  intro i
  constructor
  · change closedUnequalReflection D i.castSucc t ≤ D.walls i t
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.castSucc_zero, closedUnequalReflection_zeroIndex] using
        upperPath_le (D.input 0) (D.walls 0) t
    · rw [← Fin.succ_castSucc, closedUnequalReflection_interior]
      exact (closedWallMap_bounds (D.interior j) t).2
  · change D.walls i t ≤ closedUnequalReflection D i.succ t
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.succ_last, closedUnequalReflection_last] using
        le_lowerPath (D.input (Fin.last (n + 1))) (D.walls (Fin.last n)) t
    · rw [closedUnequalReflection_interior]
      exact (closedWallMap_bounds (D.interior j) t).1

theorem closedUnequalReflection_monotone {n : ℕ} (D : ClosedUnequalData n) (t : ℝ≥0) :
    Monotone (fun i => closedUnequalReflection D i t) :=
  Fin.monotone_iff_le_succ.mpr fun i =>
    ((closedUnequalReflection_interlaces D t i).1).trans
      (closedUnequalReflection_interlaces D t i).2

theorem closedUnequalReflection_initial {n : ℕ} (D : ClosedUnequalData n) (i : Fin (n + 2)) :
    closedUnequalReflection D i 0 = D.input i 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : D.input 0 0 ≤ D.walls 0 0 := (D.initial 0).1
    rw [closedUnequalReflection_zeroIndex, upperPath, upperCorrection,
      upperRegulator_zero _ _ h, neg_zero, add_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · have h : D.walls (Fin.last n) 0 ≤ D.input (Fin.last (n + 1)) 0 :=
        (D.initial (Fin.last n)).2
      rw [Fin.succ_last, closedUnequalReflection_last, lowerPath,
        lowerRegulator_zero _ _ h, add_zero]
    · rw [closedUnequalReflection_interior, closedWallMap_zero]
      rfl

/-- A uniform prefix estimate for the complete new row. -/
theorem closedUnequalReflection_stability {n : ℕ} (D E : ClosedUnequalData n)
    {εin εwall : ℝ} (hin : 0 ≤ εin) (hwall : 0 ≤ εwall)
    (t : ℝ≥0) (hz : ∀ i s, s ≤ t → |D.input i s - E.input i s| ≤ εin)
    (hw : ∀ i s, s ≤ t → |D.walls i s - E.walls i s| ≤ εwall) (i : Fin (n + 2)) :
    |closedUnequalReflection D i t - closedUnequalReflection E i t| ≤ 2 * εin + εwall := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [closedUnequalReflection_zeroIndex] using
      upperPath_stability _ _ _ _ t hin hwall (hz 0) (hw 0)
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.succ_last, closedUnequalReflection_last] using
        lowerPath_stability _ _ _ _ t hin hwall
          (hz (Fin.last (n + 1))) (hw (Fin.last n))
    · simpa only [closedUnequalReflection_interior, max_self] using
        closedWallMap_data_stability (D.interior k) (E.interior k) hin hwall hwall t
          (hz k.castSucc.succ) (hw k.castSucc) (hw k.succ)

theorem adapted_closedUnequalReflection {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (F : Filtration ℝ≥0 m) (D : Ω → ClosedUnequalData n)
    (hz : ∀ i, Adapted F (fun t ω => (D ω).input i t))
    (hw : ∀ i, Adapted F (fun t ω => (D ω).walls i t)) (i : Fin (n + 2)) :
    Adapted F (fun t ω => closedUnequalReflection (D ω) i t) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [closedUnequalReflection_zeroIndex] using
      adapted_upperPath F (fun ω => (D ω).input 0) (fun ω => (D ω).walls 0)
        (hz 0) (hw 0)
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.succ_last, closedUnequalReflection_last] using
        adapted_lowerPath F (fun ω => (D ω).input (Fin.last (n + 1)))
          (fun ω => (D ω).walls (Fin.last n)) (hz _) (hw _)
    · simpa only [closedUnequalReflection_interior] using
        adapted_closedWallMap F (fun ω => (D ω).interior k)
          (hz k.castSucc.succ) (hw k.castSucc) (hw k.succ)

/-- Whenever the lower row remains strictly ordered after `a`, all genuine
two-wall solutions on that positive-time restart are available. -/
theorem closedUnequalReflection_restartInterior {n : ℕ} (D : ClosedUnequalData n)
    (a : ℝ≥0) (hstrict : ∀ t ≥ a, StrictMono (fun i => D.walls i t)) (i : Fin n) :
    ∃ S : TwoWallSolution (restartInput (D.input i.castSucc.succ)
          (closedUnequalReflection D i.castSucc.succ a) a)
          (restartContinuous (D.walls i.castSucc) a) (restartContinuous (D.walls i.succ) a),
      S.path = restartContinuous (closedUnequalReflection D i.castSucc.succ) a := by
  rw [closedUnequalReflection_interior]
  exact closedWallMap_restart (D := D.interior i) fun t ht => hstrict t ht (by simp)

end InterlacingDiffusions.Reflection
