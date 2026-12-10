module

public import ExactSolIPS.InterlacingIndicators
public import ExactSolIPS.ContinuousAndreief
public import ExactSolIPS.LeftPrimitives

/-!
Finite adjacent-row collapses for Propositions 4.4 and 4.6 of
arXiv:2210.12450v2. The actual half-open relation is
`y_i < x_i ≤ y_(i+1)`. Endpoint coordinates are pinned by Dirac measures;
the other coordinates retain the scalar reference measure. The identities
are signed determinant identities and make no positivity or stochastic-law
claim. In particular they do not assume an array marginal conclusion.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Independent column integration, allowing different scalar measures and
in particular a Dirac measure at a fixed edge coordinate. -/
theorem integrable_coordinate_columns_det {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    Integrable (fun y : Fin n → ℝ => (Matrix.of (fun i j => f i j (y j))).det)
      (Measure.pi μ) := by
  have h := integrable_coordinate_rows_det μ (fun j i u => f i j u) (fun j i => hf i j)
  have he : (fun y : Fin n → ℝ => (Matrix.of (fun j i => f i j (y j))).det) =
      (fun y : Fin n → ℝ => (Matrix.of (fun i j => f i j (y j))).det) := by
    funext y
    exact Matrix.det_transpose _
  rwa [he] at h

theorem integral_coordinate_columns_det {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f i j (y j))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u, f i j u ∂μ j)).det := by
  have h := integral_coordinate_rows_det μ (fun j i u => f i j u) (fun j i => hf i j)
  have he : (fun y : Fin n → ℝ => (Matrix.of (fun j i => f i j (y j))).det) =
      (fun y : Fin n → ℝ => (Matrix.of (fun i j => f i j (y j))).det) := by
    funext y
    exact Matrix.det_transpose _
  rw [he] at h
  rw [← Matrix.det_transpose (Matrix.of (fun i j => ∫ u, f i j u ∂μ j))]
  exact h

/-- Lower-tail cumulative integrals against the actual scalar reference measure. -/
def lowerTailIntegral (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in Iio x, f u ∂μ

/-- Upper-tail cumulative integrals, without the minus sign in the source's
hatted inverse derivative. -/
def upperTailIntegral (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in Ici x, f u ∂μ

/-- Free-column intervals when the longer row's right edge is fixed. -/
def rightInterlacingGaps {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → Set ℝ :=
  Fin.cases (Iio (x 0)) (fun j : Fin n => Ico (x j.castSucc) (x j.succ))

/-- Free-column intervals when the longer row's left edge is fixed. -/
def leftInterlacingGaps {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → Set ℝ :=
  Fin.lastCases (Ici (x (Fin.last n)))
    (fun j : Fin n => Ico (x j.castSucc) (x j.succ))

theorem measurableSet_rightInterlacingGaps {n : ℕ} (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : MeasurableSet (rightInterlacingGaps x j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact measurableSet_Iio
  · exact measurableSet_Ico

theorem measurableSet_leftInterlacingGaps {n : ℕ} (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : MeasurableSet (leftInterlacingGaps x j) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [leftInterlacingGaps, Fin.lastCases_last] using
      (measurableSet_Ici : MeasurableSet (Ici (x (Fin.last n))))
  · simpa only [leftInterlacingGaps, Fin.lastCases_castSucc] using
      (measurableSet_Ico : MeasurableSet (Ico (x j.castSucc) (x j.succ)))

theorem integral_Ico_eq_lowerTail_sub {a b : ℝ} (hab : a ≤ b)
    (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) :
    (∫ u in Ico a b, f u ∂μ) = lowerTailIntegral μ f b - lowerTailIntegral μ f a := by
  have hset : Iio b \ Iio a = Ico a b := by
    ext u
    simp only [mem_sdiff, mem_Iio, mem_Ico, not_lt]
    tauto
  rw [← hset]
  exact setIntegral_sdiff measurableSet_Iio hf.integrableOn (fun _ hu => hu.trans_le hab)

theorem integral_Ico_eq_upperTail_sub {a b : ℝ} (hab : a ≤ b)
    (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) :
    (∫ u in Ico a b, f u ∂μ) = upperTailIntegral μ f a - upperTailIntegral μ f b := by
  have hset : Ici a \ Ici b = Ico a b := by
    ext u
    simp only [mem_sdiff, mem_Ici, mem_Ico, not_le]
  rw [← hset]
  exact setIntegral_sdiff measurableSet_Ici hf.integrableOn (Ici_subset_Ici.mpr hab)

/-- Consecutive cumulative-column differences leave the last fixed column
unchanged and introduce no determinant sign or factorial. -/
theorem det_right_gap_differences {n : ℕ} (F : Fin (n + 2) → Fin (n + 1) → ℝ)
    (c : Fin (n + 2) → ℝ) :
    (Matrix.of (fun i j : Fin (n + 2) =>
      Fin.lastCases (motive := fun _ => ℝ) (c i) (fun k : Fin (n + 1) =>
        Fin.cases (F i 0) (fun l : Fin n => F i l.succ - F i l.castSucc) k) j)).det =
      (Matrix.of (fun i j : Fin (n + 2) =>
        Fin.lastCases (motive := fun _ => ℝ) (c i) (F i) j)).det := by
  symm
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred
    (fun j : Fin (n + 1) => if j.val < n then (1 : ℝ) else 0)
  · intro i
    change Fin.lastCases (motive := fun _ => ℝ) (c i) (F i) (0 : Fin (n + 2)) =
      Fin.lastCases (motive := fun _ => ℝ) (c i) (fun k : Fin (n + 1) =>
        Fin.cases (F i 0) (fun l : Fin n => F i l.succ - F i l.castSucc) k) 0
    change Fin.lastCases (motive := fun _ => ℝ) (c i) (F i) (0 : Fin (n + 1)).castSucc =
      Fin.lastCases (motive := fun _ => ℝ) (c i) (fun k : Fin (n + 1) =>
        Fin.cases (F i 0) (fun l : Fin n => F i l.succ - F i l.castSucc) k)
        (0 : Fin (n + 1)).castSucc
    simp only [Fin.lastCases_castSucc, Fin.cases_zero]
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · simp [← Fin.castSucc_succ]

/-- Coordinate box for the actual half-open interlacing relation. -/
def rightInterlacingCoordinates {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Fin (n + 2) → Set ℝ :=
  Fin.lastCases (Ici (x (Fin.last n))) (rightInterlacingGaps x)

/-- Interlacing with a fixed shorter row is an actual product of scalar
half-open intervals. This is pointwise, with no discarded boundary sets. -/
theorem twoRowInterlaces_iff_rightCoordinates {n : ℕ} (x : Fin (n + 1) → ℝ)
    (y : Fin (n + 2) → ℝ) :
    TwoRowInterlaces x y ↔ ∀ j, y j ∈ rightInterlacingCoordinates x j := by
  constructor
  · intro h j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [rightInterlacingCoordinates, Fin.lastCases_last, mem_Ici,
        show (Fin.last n).succ = Fin.last (n + 1) from rfl] using! (h (Fin.last n)).2
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [rightInterlacingCoordinates, Fin.lastCases_castSucc,
          rightInterlacingGaps, Fin.cases_zero, mem_Iio] using (h 0).1
      · have hlow := (h k.castSucc).2
        have hupp := (h k.succ).1
        simpa only [rightInterlacingCoordinates, Fin.lastCases_castSucc,
          rightInterlacingGaps, Fin.cases_succ, mem_Ico, ← Fin.castSucc_succ] using! And.intro hlow hupp
  · intro h i
    constructor
    · have hi := h i.castSucc
      simp only [rightInterlacingCoordinates, Fin.lastCases_castSucc] at hi
      revert hi
      refine Fin.cases ?_ (fun k => ?_) i
      · exact fun hi => hi
      · exact fun hi => hi.2
    · revert i
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · have hi := h (Fin.last (n + 1))
        simpa only [rightInterlacingCoordinates, Fin.lastCases_last, mem_Ici,
          show (Fin.last n).succ = Fin.last (n + 1) from rfl] using! hi
      · have hi := h k.succ.castSucc
        simp only [rightInterlacingCoordinates, Fin.lastCases_castSucc,
          rightInterlacingGaps, Fin.cases_succ, mem_Ico] at hi
        simpa only [← Fin.castSucc_succ] using! hi.1

/-- A genuine adjacent-row integral over the source interlacing fibre. Every
column integral is scalar, and its absolute integrability is the only analytic
input. Different column measures allow a physical edge to be pinned. -/
theorem integral_det_interlacing_fibre {n : ℕ} (x : Fin (n + 1) → ℝ)
    (μ : Fin (n + 2) → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j) (μ j)) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y} (Measure.pi μ) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u in rightInterlacingCoordinates x j, f i u ∂μ j)).det := by
  have hset : {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y} =
      Set.univ.pi (rightInterlacingCoordinates x) := by
    ext y
    simpa only [mem_ofPred_eq, mem_univ_pi] using twoRowInterlaces_iff_rightCoordinates x y
  have hmeasure : (Measure.pi μ).restrict {y | TwoRowInterlaces x y} =
      Measure.pi (fun j => (μ j).restrict (rightInterlacingCoordinates x j)) := by
    rw [hset, Measure.restrict_pi_pi]
  constructor
  · change Integrable _ ((Measure.pi μ).restrict _)
    rw [hmeasure]
    exact integrable_coordinate_columns_det _ (fun i _ u => f i u) hf
  · rw [hmeasure]
    exact integral_coordinate_columns_det _ (fun i _ u => f i u) hf

/-- Product reference measure with only the rightmost longer-row coordinate
pinned to `B`; all remaining coordinates carry the same scalar measure. -/
def rightPinnedRowMeasures (n : ℕ) (μ : Measure ℝ) (B : ℝ) : Fin (n + 2) → Measure ℝ :=
  Fin.lastCases (Measure.dirac B) (fun _ => μ)

instance sigmaFinite_rightPinnedRowMeasures (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (B : ℝ) (j : Fin (n + 2)) : SigmaFinite (rightPinnedRowMeasures n μ B j) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [rightPinnedRowMeasures, Fin.lastCases_last] using
      inferInstanceAs (SigmaFinite (Measure.dirac B))
  · simpa only [rightPinnedRowMeasures, Fin.lastCases_castSucc] using
      inferInstanceAs (SigmaFinite μ)

theorem integral_rightInterlacingGap {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) (j : Fin (n + 1)) :
    (∫ u in rightInterlacingGaps x j, f u ∂μ) =
      Fin.cases (lowerTailIntegral μ f (x 0)) (fun k : Fin n =>
        lowerTailIntegral μ f (x k.succ) - lowerTailIntegral μ f (x k.castSucc)) j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · simp only [rightInterlacingGaps, Fin.cases_succ]
    exact integral_Ico_eq_lowerTail_sub (hx Fin.castSucc_lt_succ.le) μ f hf

/-- The exact right-edge row-peeling identity needed in Proposition 4.4.
The fibre is the source's actual strict/weak relation. The last coordinate
is integrated against `dirac B`, so the left side is the marginal density
with that edge fixed. There is no sign or factorial in this local collapse. -/
theorem integral_det_interlacing_rightEdge {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin (n + 2) → ℝ → ℝ) (hf : ∀ i, Integrable (f i) μ) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y} (Measure.pi (rightPinnedRowMeasures n μ B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi (rightPinnedRowMeasures n μ B)) =
      if x (Fin.last n) ≤ B then
        (Matrix.of (fun i j : Fin (n + 2) => Fin.lastCases (motive := fun _ => ℝ)
          (f i B) (fun k : Fin (n + 1) => lowerTailIntegral μ (f i) (x k)) j)).det
      else 0 := by
  have hpair : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j)
      (rightPinnedRowMeasures n μ B j) := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [rightPinnedRowMeasures, Fin.lastCases_last] using
        (integrable_dirac (by simp) : Integrable (f i) (Measure.dirac B)).integrableOn
    · simpa only [rightPinnedRowMeasures, Fin.lastCases_castSucc] using (hf i).integrableOn
  have h := integral_det_interlacing_fibre x (rightPinnedRowMeasures n μ B) f hpair
  refine ⟨h.1, h.2.trans ?_⟩
  have hcol (i : Fin (n + 2)) (j : Fin (n + 2)) :
      (∫ u in rightInterlacingCoordinates x j, f i u ∂rightPinnedRowMeasures n μ B j) =
        Fin.lastCases (motive := fun _ => ℝ)
          (if x (Fin.last n) ≤ B then f i B else 0)
          (fun k : Fin (n + 1) => Fin.cases (lowerTailIntegral μ (f i) (x 0))
            (fun l : Fin n => lowerTailIntegral μ (f i) (x l.succ) -
              lowerTailIntegral μ (f i) (x l.castSucc)) k) j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [rightInterlacingCoordinates, rightPinnedRowMeasures, Fin.lastCases_last]
      simp only [setIntegral_dirac, mem_Ici]
    · simp only [rightInterlacingCoordinates, rightPinnedRowMeasures, Fin.lastCases_castSucc]
      exact integral_rightInterlacingGap x hx μ (f i) (hf i) k
  simp_rw [hcol]
  rw [det_right_gap_differences (fun i k => lowerTailIntegral μ (f i) (x k))
    (fun i => if x (Fin.last n) ≤ B then f i B else 0)]
  by_cases hB : x (Fin.last n) ≤ B
  · simp only [ite_eq_left hB]
  · simp only [ite_eq_right hB]
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last (n + 1))
    intro i
    simp

/-- The next-column counterpart of Mathlib's predecessor-column operation.
Reversing the finite column order proves it without changing the final sign. -/
theorem det_eq_of_forall_col_eq_add_next {m : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (c : Fin m → ℝ)
    (hlast : ∀ i, A i (Fin.last m) = B i (Fin.last m))
    (hnext : ∀ i (j : Fin m), A i j.castSucc = B i j.castSucc + c j * A i j.succ) :
    A.det = B.det := by
  have hr : (A.submatrix id (fun j => j.rev)).det =
      (B.submatrix id (fun j => j.rev)).det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j : Fin m => c j.rev)
    · intro i
      simpa only [Matrix.submatrix_apply, id_eq, Fin.rev_zero] using hlast i
    · intro i j
      simpa only [Matrix.submatrix_apply, id_eq, Fin.rev_succ, Fin.rev_castSucc] using
        hnext i j.rev
  have ha := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin (m + 1))) A
  have hb := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin (m + 1))) B
  have hsign : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))))
  have hσ : (⇑(Fin.revPerm : Equiv.Perm (Fin (m + 1)))) = (fun j => j.rev) := by
    funext j
    exact Fin.revPerm_apply j
  rw [hσ] at ha hb
  have ha' : (A.submatrix id (fun j => j.rev)).det =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) : ℤ) : ℝ) * A.det := by
    exact ha
  have hb' : (B.submatrix id (fun j => j.rev)).det =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) : ℤ) : ℝ) * B.det := by
    exact hb
  rw [ha', hb'] at hr
  exact mul_left_cancel₀ hsign hr

/-- Upper-tail gap differences leave the first fixed column unchanged. -/
theorem det_left_gap_differences {n : ℕ} (F : Fin (n + 2) → Fin (n + 1) → ℝ)
    (c : Fin (n + 2) → ℝ) :
    (Matrix.of (fun i j : Fin (n + 2) => Fin.cases (motive := fun _ => ℝ) (c i)
      (fun k : Fin (n + 1) => Fin.lastCases (motive := fun _ => ℝ) (F i (Fin.last n))
        (fun l : Fin n => F i l.castSucc - F i l.succ) k) j)).det =
      (Matrix.of (fun i j : Fin (n + 2) => Fin.cases (motive := fun _ => ℝ) (c i) (F i) j)).det := by
  symm
  apply det_eq_of_forall_col_eq_add_next _ _
    (fun j : Fin (n + 1) => if j.val = 0 then (0 : ℝ) else 1)
  · intro i
    change Fin.cases (motive := fun _ => ℝ) (c i) (F i) (Fin.last n).succ =
      Fin.cases (motive := fun _ => ℝ) (c i) (fun k : Fin (n + 1) => Fin.lastCases (motive := fun _ => ℝ)
        (F i (Fin.last n)) (fun l : Fin n => F i l.castSucc - F i l.succ) k) (Fin.last n).succ
    simp only [Fin.cases_succ, Fin.lastCases_last]
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [Fin.castSucc_succ]

theorem rightInterlacingCoordinates_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    rightInterlacingCoordinates x 0 = Iio (x 0) := by
  change rightInterlacingCoordinates x (0 : Fin (n + 1)).castSucc = _
  simp only [rightInterlacingCoordinates, Fin.lastCases_castSucc,
    rightInterlacingGaps, Fin.cases_zero]

theorem rightInterlacingCoordinates_succ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    rightInterlacingCoordinates x j.succ = leftInterlacingGaps x j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [show (Fin.last n).succ = Fin.last (n + 1) from rfl,
      rightInterlacingCoordinates, leftInterlacingGaps, Fin.lastCases_last]
  · simp only [← Fin.castSucc_succ, rightInterlacingCoordinates, Fin.lastCases_castSucc,
      rightInterlacingGaps, Fin.cases_succ, leftInterlacingGaps]

def leftPinnedRowMeasures (n : ℕ) (μ : Measure ℝ) (B : ℝ) : Fin (n + 2) → Measure ℝ :=
  Fin.cases (Measure.dirac B) (fun _ => μ)

instance sigmaFinite_leftPinnedRowMeasures (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (B : ℝ) (j : Fin (n + 2)) : SigmaFinite (leftPinnedRowMeasures n μ B j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact inferInstanceAs (SigmaFinite (Measure.dirac B))
  · exact inferInstanceAs (SigmaFinite μ)

theorem integral_leftInterlacingGap {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f μ) (j : Fin (n + 1)) :
    (∫ u in leftInterlacingGaps x j, f u ∂μ) =
      Fin.lastCases (motive := fun _ => ℝ) (upperTailIntegral μ f (x (Fin.last n)))
        (fun k : Fin n => upperTailIntegral μ f (x k.castSucc) -
          upperTailIntegral μ f (x k.succ)) j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [leftInterlacingGaps, Fin.lastCases_last, upperTailIntegral]
  · simp only [leftInterlacingGaps, Fin.lastCases_castSucc]
    exact integral_Ico_eq_upperTail_sub (hx Fin.castSucc_lt_succ.le) μ f hf

/-- The exact left-edge counterpart needed in Proposition 4.6. The boundary
condition is `B < x₀`, as required by the source's half-open interlacing fibre.
The cumulative tails here are unsigned; replacing them by hatted primitives
contributes one minus sign for each of the `n+1` free columns. -/
theorem integral_det_interlacing_leftEdge {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin (n + 2) → ℝ → ℝ) (hf : ∀ i, Integrable (f i) μ) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y} (Measure.pi (leftPinnedRowMeasures n μ B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi (leftPinnedRowMeasures n μ B)) =
      if B < x 0 then
        (Matrix.of (fun i j : Fin (n + 2) => Fin.cases (motive := fun _ => ℝ)
          (f i B) (fun k : Fin (n + 1) => upperTailIntegral μ (f i) (x k)) j)).det
      else 0 := by
  have hpair : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j)
      (leftPinnedRowMeasures n μ B j) := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (integrable_dirac (by simp) : Integrable (f i) (Measure.dirac B)).integrableOn
    · exact (hf i).integrableOn
  have h := integral_det_interlacing_fibre x (leftPinnedRowMeasures n μ B) f hpair
  refine ⟨h.1, h.2.trans ?_⟩
  have hcol (i : Fin (n + 2)) (j : Fin (n + 2)) :
      (∫ u in rightInterlacingCoordinates x j, f i u ∂leftPinnedRowMeasures n μ B j) =
        Fin.cases (motive := fun _ => ℝ) (if B < x 0 then f i B else 0)
          (fun k : Fin (n + 1) => Fin.lastCases (motive := fun _ => ℝ)
            (upperTailIntegral μ (f i) (x (Fin.last n)))
            (fun l : Fin n => upperTailIntegral μ (f i) (x l.castSucc) -
              upperTailIntegral μ (f i) (x l.succ)) k) j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [leftPinnedRowMeasures, Fin.cases_zero, rightInterlacingCoordinates_zero,
        setIntegral_dirac, mem_Iio]
    · simp only [leftPinnedRowMeasures, Fin.cases_succ, rightInterlacingCoordinates_succ]
      exact integral_leftInterlacingGap x hx μ (f i) (hf i) k
  simp_rw [hcol]
  rw [det_left_gap_differences (fun i k => upperTailIntegral μ (f i) (x k))
    (fun i => if B < x 0 then f i B else 0)]
  by_cases hB : B < x 0
  · simp only [ite_eq_left hB]
  · simp only [ite_eq_right hB]
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    simp

/-- The cumulative lower tail is the project's actual one-fold left integral
(12) after specializing the scalar measure to interval Lebesgue measure. -/
theorem lowerTailIntegral_restrict_eq_leftIntegral (I : Interval) (f : ℝ → ℝ) (x : ℝ) :
    lowerTailIntegral (volume.restrict I.carrier) f x = leftIntegral I 1 f x := by
  rw [lowerTailIntegral, ← integral_indicator measurableSet_Iio]
  simp only [Set.indicator_apply, mem_Iio, leftIntegral, Nat.one_ne_zero, ite_false,
    leftIntegralKernel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, ite_mul, one_mul, zero_mul]

/-- The first hatted inverse derivative in (36), with its literal minus sign
and the endpoint convention of Remark 4.8. -/
def hattedPrimitiveOne (I : Interval) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(∫ u in I.carrier, if x ≤ u then f u else 0)

theorem hattedPrimitiveOne_eq_neg_upperTail (I : Interval) (f : ℝ → ℝ) (x : ℝ) :
    hattedPrimitiveOne I f x = -upperTailIntegral (volume.restrict I.carrier) f x := by
  rw [hattedPrimitiveOne, upperTailIntegral, ← integral_indicator measurableSet_Ici]
  simp only [Set.indicator_apply, mem_Ici]

/-- There is one hatted minus sign per non-edge column. -/
theorem det_firstColumn_neg_tail {n : ℕ} (F : Fin (n + 2) → Fin (n + 1) → ℝ)
    (c : Fin (n + 2) → ℝ) :
    (Matrix.of (fun i j : Fin (n + 2) =>
      Fin.cases (motive := fun _ => ℝ) (c i) (fun k => -F i k) j)).det =
      (-1 : ℝ) ^ (n + 1) * (Matrix.of (fun i j : Fin (n + 2) =>
        Fin.cases (motive := fun _ => ℝ) (c i) (F i) j)).det := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    fun i j => Fin.cases (motive := fun _ => ℝ) (c i) (F i) j
  let a : Fin (n + 2) → ℝ := Fin.cases 1 (fun _ => -1)
  have hmat : (Matrix.of (fun i j : Fin (n + 2) =>
      Fin.cases (motive := fun _ => ℝ) (c i) (fun k => -F i k) j)) =
      Matrix.of (fun i j => a j * A i j) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [A, a]
  rw [hmat, Matrix.det_mul_row]
  simp only [a, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  rfl

theorem det_firstColumn_eq_signed_neg_tail {n : ℕ}
    (F : Fin (n + 2) → Fin (n + 1) → ℝ) (c : Fin (n + 2) → ℝ) :
    (Matrix.of (fun i j : Fin (n + 2) =>
      Fin.cases (motive := fun _ => ℝ) (c i) (F i) j)).det =
      (-1 : ℝ) ^ (n + 1) * (Matrix.of (fun i j : Fin (n + 2) =>
        Fin.cases (motive := fun _ => ℝ) (c i) (fun k => -F i k) j)).det := by
  rw [det_firstColumn_neg_tail, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The actual interlacing fibre is Borel, with both endpoint conventions retained. -/
theorem measurableSet_twoRowInterlacing_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    MeasurableSet {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y} := by
  change MeasurableSet {y : Fin (n + 2) → ℝ |
    ∀ i : Fin (n + 1), y i.castSucc < x i ∧ x i ≤ y i.succ}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_lt (measurable_pi_apply i.castSucc)
      (measurable_const : Measurable (fun _ : Fin (n + 2) → ℝ => x i))).inter
    (measurableSet_le (measurable_const : Measurable (fun _ : Fin (n + 2) → ℝ => x i))
      (measurable_pi_apply i.succ)))

/-- The link determinant and the exact fibre indicator agree even as
densities extended by zero outside the weakly ordered row chamber. -/
theorem ordered_link_det_eq_fibre_indicator {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (F : (Fin (n + 2) → ℝ) → ℝ) :
    {y : Fin (n + 2) → ℝ | Monotone y}.indicator
      (fun y => (interlacingIndicatorMatrix x y).det * F y) =
      {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y}.indicator F := by
  funext y
  by_cases hy : Monotone y
  · rw [indicator_of_mem hy, interlacingIndicatorMatrix_det x hx y hy]
    by_cases h : TwoRowInterlaces x y <;> simp [h]
  · have hnot : ¬TwoRowInterlaces x y := fun h => hy h.strictMono_right.monotone
    rw [indicator_of_notMem hy, indicator_of_notMem hnot]

/-- Adjacent-row contraction in the actual indicator-determinant form used
by the common signed law (45)/(51). It holds on weakly ordered rows including
ties, and proves absolute integrability from scalar column bounds. -/
theorem integral_interlacing_link_boundary_det {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (μ : Fin (n + 2) → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j) (μ j)) :
    IntegrableOn (fun y => (interlacingIndicatorMatrix x y).det *
        (Matrix.of (fun i j => f i (y j))).det)
      {y : Fin (n + 2) → ℝ | Monotone y} (Measure.pi μ) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | Monotone y},
      (interlacingIndicatorMatrix x y).det * (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u in rightInterlacingCoordinates x j, f i u ∂μ j)).det := by
  have h := integral_det_interlacing_fibre x μ f hf
  have hOrdered : MeasurableSet {y : Fin (n + 2) → ℝ | Monotone y} :=
    isClosed_monotone.measurableSet
  have hFibre := measurableSet_twoRowInterlacing_fibre x
  constructor
  · rw [← integrable_indicator_iff hOrdered, ordered_link_det_eq_fibre_indicator x hx]
    exact h.1.integrable_indicator hFibre
  · rw [← integral_indicator hOrdered, ordered_link_det_eq_fibre_indicator x hx,
      integral_indicator hFibre]
    exact h.2

/-- The hatted indicator convention of Remark 4.8 gives exactly the same
adjacent signed marginal, before any stochastic law identification. -/
theorem integral_hatted_interlacing_link_boundary_det {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) (μ : Fin (n + 2) → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (f : Fin (n + 2) → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (rightInterlacingCoordinates x j) (μ j)) :
    IntegrableOn (fun y => (hattedInterlacingIndicatorMatrix x y).det *
        (Matrix.of (fun i j => f i (y j))).det)
      {y : Fin (n + 2) → ℝ | Monotone y} (Measure.pi μ) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | Monotone y},
      (hattedInterlacingIndicatorMatrix x y).det * (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u in rightInterlacingCoordinates x j, f i u ∂μ j)).det := by
  simpa only [hattedInterlacingIndicatorMatrix_det_eq] using
    integral_interlacing_link_boundary_det x hx μ f hf

/-- Proposition 4.4's local determinant collapse with the primitive
(12) and the actual interval Lebesgue reference measure. -/
theorem integral_det_interlacing_rightEdge_interval {n : ℕ} (I : Interval)
    (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    (f : Fin (n + 2) → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) I.carrier volume) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y}
      (Measure.pi (rightPinnedRowMeasures n (volume.restrict I.carrier) B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi (rightPinnedRowMeasures n (volume.restrict I.carrier) B)) =
      if x (Fin.last n) ≤ B then
        (Matrix.of (fun i j : Fin (n + 2) => Fin.lastCases (motive := fun _ => ℝ)
          (f i B) (fun k : Fin (n + 1) => leftIntegral I 1 (f i) (x k)) j)).det
      else 0 := by
  simpa only [lowerTailIntegral_restrict_eq_leftIntegral] using
    integral_det_interlacing_rightEdge x hx (volume.restrict I.carrier) f hf B

/-- Proposition 4.6's local collapse, with the literal hatted primitive sign
and the actual interval measure. All `n+1` non-edge columns contribute their
minus signs, giving exactly `(-1)^(n+1)`. -/
theorem integral_det_interlacing_leftEdge_interval {n : ℕ} (I : Interval)
    (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    (f : Fin (n + 2) → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) I.carrier volume) (B : ℝ) :
    IntegrableOn (fun y : Fin (n + 2) → ℝ => (Matrix.of (fun i j => f i (y j))).det)
      {y | TwoRowInterlaces x y}
      (Measure.pi (leftPinnedRowMeasures n (volume.restrict I.carrier) B)) ∧
    (∫ y in {y : Fin (n + 2) → ℝ | TwoRowInterlaces x y},
      (Matrix.of (fun i j => f i (y j))).det
        ∂Measure.pi (leftPinnedRowMeasures n (volume.restrict I.carrier) B)) =
      if B < x 0 then (-1 : ℝ) ^ (n + 1) *
        (Matrix.of (fun i j : Fin (n + 2) => Fin.cases (motive := fun _ => ℝ)
          (f i B) (fun k : Fin (n + 1) => hattedPrimitiveOne I (f i) (x k)) j)).det
      else 0 := by
  have h := integral_det_interlacing_leftEdge x hx (volume.restrict I.carrier) f hf B
  refine ⟨h.1, h.2.trans ?_⟩
  by_cases hB : B < x 0
  · simp only [ite_eq_left hB, hattedPrimitiveOne_eq_neg_upperTail]
    exact det_firstColumn_eq_signed_neg_tail
      (fun i k => upperTailIntegral (volume.restrict I.carrier) (f i) (x k)) (fun i => f i B)
  · simp only [ite_eq_right hB]

end
end ExactSolIPS
