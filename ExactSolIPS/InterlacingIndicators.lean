module

public import ExactSolIPS.Kernels
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Finite indicator determinants for arXiv:2210.12450v2

Lemma 4.7 and Remark 4.8 (printed p.24) use a virtual last row equal to one.
The physical entries are respectively `1(y<x)` and `-1(x≤y)`. The exact
cross-level relation from (46) is `yᵢ < xᵢ ≤ yᵢ₊₁`. The results below hold
pointwise on weakly ordered real rows, including ties. They do not replace
strict cross-level inequalities by weak ones. A Lebesgue-null-set argument
for replacing `D_N` by its closed interlacing analogue remains separate, as
does the passage from ordered rows to a symmetrized signed density.
-/

@[expose] public section

open scoped BigOperators

namespace ExactSolIPS

noncomputable section

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- The exact half-open interlacing relation in the proof of Lemma 4.7:
`y₁ < x₁ ≤ y₂ < ⋯ < xₙ ≤ yₙ₊₁`. -/
def TwoRowInterlaces {n : ℕ} (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, y i.castSucc < x i ∧ x i ≤ y i.succ

/-- The source link has its virtual all-one row last. -/
def interlacingIndicatorMatrix {n : ℕ} (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases 1 (fun k => if y j < x k then 1 else 0) i

/-- Remark 4.8 has the same virtual last row and negative complementary indicators. -/
def hattedInterlacingIndicatorMatrix {n : ℕ} (x : Fin n → ℝ)
    (y : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases 1 (fun k => if x k ≤ y j then -1 else 0) i

/-- A helper with the all-one column first. -/
def virtualFirstIndicatorMatrix {n : ℕ} (x : Fin n → ℝ)
    (y : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases 1 (fun k => if y i < x k then 1 else 0) j

/-- Adjacent-row subtraction removes a constant first column. -/
theorem det_eq_adjacent_row_differences {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hcol : ∀ i, A i 0 = 1) :
    A.det = Matrix.det (fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ) := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i => Fin.cases (A 0) (fun k j => A k.succ j - A k.castSucc j) i
  calc
    A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [B])
    _ = (B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [B, hcol]
    _ = _ := rfl

/-- Difference of cumulative strict indicators, with exact boundary conventions. -/
theorem strict_indicator_difference (a b t : ℝ) (hab : a ≤ b) :
    (if b < t then (1 : ℝ) else 0) - (if a < t then 1 else 0) =
      -(if a < t ∧ t ≤ b then 1 else 0) := by
  by_cases ha : a < t <;> by_cases hb : b < t <;>
    simp [ha, hb]
  all_goals linarith

/-- Disjoint ordered half-open gaps have determinant equal to their matching indicator.
Weak row ordering suffices: ties are handled exactly, rather than discarded. -/
theorem halfOpenGapIndicator_det {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : Monotone y)
    (x : Fin n → ℝ) (hx : Monotone x) :
    Matrix.det (fun i j : Fin n =>
      if y i.castSucc < x j ∧ x j ≤ y i.succ then (1 : ℝ) else 0) =
        if TwoRowInterlaces x y then 1 else 0 := by
  classical
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
      (∏ i, if y (σ i).castSucc < x i ∧ x i ≤ y (σ i).succ then (1 : ℝ) else 0) = 0 := by
    by_contra hprod
    have hgap : ∀ i, y (σ i).castSucc < x i ∧ x i ≤ y (σ i).succ := by
      intro i
      by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne]))
    have hm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hne : (σ i).val ≠ (σ j).val := by
        intro hh
        exact hij.ne (σ.injective (Fin.ext hh))
      have hji : σ j < σ i := by omega
      have hfin : (σ j).succ ≤ (σ i).castSucc := Nat.succ_le_of_lt hji
      have hyy := hy hfin
      have hxx := hx hij.le
      have hi := hgap i
      have hj := hgap j
      linarith
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases h : TwoRowInterlaces x y
    · rw [ite_eq_left h]
      apply Finset.prod_eq_one
      intro i _
      simp [h i]
    · rw [ite_eq_right h]
      change ¬ ∀ i, y i.castSucc < x i ∧ x i ≤ y i.succ at h
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

/-- Moving the virtual column first gives precisely the expected `(-1)^n` sign. -/
theorem virtualFirstIndicatorMatrix_det {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (y : Fin (n + 1) → ℝ) (hy : Monotone y) :
    (virtualFirstIndicatorMatrix x y).det =
      (-1 : ℝ) ^ n * (if TwoRowInterlaces x y then 1 else 0) := by
  classical
  rw [det_eq_adjacent_row_differences _ (fun _ => rfl)]
  have he : (fun i j : Fin n =>
      virtualFirstIndicatorMatrix x y i.succ j.succ -
        virtualFirstIndicatorMatrix x y i.castSucc j.succ) =
      Matrix.of (fun i j : Fin n => (-1 : ℝ) *
        (if y i.castSucc < x j ∧ x j ≤ y i.succ then 1 else 0)) := by
    ext i j
    simp only [virtualFirstIndicatorMatrix, Fin.cases_succ, neg_one_mul]
    exact strict_indicator_difference _ _ _ (hy Fin.castSucc_lt_succ.le)
  rw [he, Matrix.det_mul_column, halfOpenGapIndicator_det y hy x hx]
  simp

/-- Lemma 4.7's exact two-row identity, including weak row ties. -/
theorem interlacingIndicatorMatrix_det {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (y : Fin (n + 1) → ℝ) (hy : Monotone y) :
    (interlacingIndicatorMatrix x y).det = if TwoRowInterlaces x y then 1 else 0 := by
  classical
  have he : interlacingIndicatorMatrix x y =
      (virtualFirstIndicatorMatrix x y).transpose.submatrix (finRotate (n + 1)) id := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i <;>
      simp [interlacingIndicatorMatrix, virtualFirstIndicatorMatrix,
        Matrix.submatrix, Matrix.transpose_apply]
  rw [he, Matrix.det_permute, Matrix.det_transpose, virtualFirstIndicatorMatrix_det x hx y hy]
  have hs : ((Equiv.Perm.sign (finRotate (n + 1)) : ℤˣ) : ℝ) = (-1 : ℝ) ^ n := by
    simp [sign_finRotate]
  rw [hs, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Subtracting the virtual row changes each ordinary strict indicator into
the hatted negative complementary indicator, without changing the determinant. -/
theorem hattedInterlacingIndicatorMatrix_det_eq {n : ℕ} (x : Fin n → ℝ)
    (y : Fin (n + 1) → ℝ) :
    (hattedInterlacingIndicatorMatrix x y).det = (interlacingIndicatorMatrix x y).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => Fin.lastCases (0 : ℝ) (fun _ => -1) i) (Fin.last n) (by simp)
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [hattedInterlacingIndicatorMatrix, interlacingIndicatorMatrix]
  · by_cases h : y j < x k
    · have hh : ¬ x k ≤ y j := not_le.mpr h
      simp [hattedInterlacingIndicatorMatrix, interlacingIndicatorMatrix, h, hh]
    · have hh : x k ≤ y j := le_of_not_gt h
      simp [hattedInterlacingIndicatorMatrix, interlacingIndicatorMatrix, h, hh]

/-- Remark 4.8's exact two-row determinant, with the virtual last row equal to one. -/
theorem hattedInterlacingIndicatorMatrix_det {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (y : Fin (n + 1) → ℝ) (hy : Monotone y) :
    (hattedInterlacingIndicatorMatrix x y).det = if TwoRowInterlaces x y then 1 else 0 := by
  rw [hattedInterlacingIndicatorMatrix_det_eq, interlacingIndicatorMatrix_det x hx y hy]

/-- Interlacing of a finite triangular array through row `N`, with the exact
strict/weak inequalities of the source's `D_N`. -/
def TriangularInterlaces (N : ℕ) (A : (n : ℕ) → Fin n → ℝ) : Prop :=
  ∀ n < N, TwoRowInterlaces (A n) (A (n + 1))

/-- Lemma 4.7's product of virtual-last-row determinants for a triangular array.
Rows may be weakly ordered; ties are accounted for by exact zero determinants. -/
theorem interlacingIndicatorMatrix_product (N : ℕ) (A : (n : ℕ) → Fin n → ℝ)
    (hrow : ∀ n ≤ N, Monotone (A n)) :
    (∏ n ∈ Finset.range N, (interlacingIndicatorMatrix (A n) (A (n + 1))).det) =
      if TriangularInterlaces N A then 1 else 0 := by
  classical
  by_cases h : TriangularInterlaces N A
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [interlacingIndicatorMatrix_det _ (hrow n (by omega)) _ (hrow (n + 1) (by omega)),
      ite_eq_left (h n hn')]
  · rw [ite_eq_right h]
    change ¬ ∀ n < N, TwoRowInterlaces (A n) (A (n + 1)) at h
    push Not at h
    obtain ⟨n, hn, hbad⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
    rw [interlacingIndicatorMatrix_det _ (hrow n (by omega)) _ (hrow (n + 1) (by omega)),
      ite_eq_right hbad]

/-- Remark 4.8's hatted product has the same exact interlacing support. -/
theorem hattedInterlacingIndicatorMatrix_product (N : ℕ) (A : (n : ℕ) → Fin n → ℝ)
    (hrow : ∀ n ≤ N, Monotone (A n)) :
    (∏ n ∈ Finset.range N, (hattedInterlacingIndicatorMatrix (A n) (A (n + 1))).det) =
      if TriangularInterlaces N A then 1 else 0 := by
  simp_rw [hattedInterlacingIndicatorMatrix_det_eq]
  exact interlacingIndicatorMatrix_product N A hrow

/-- Exact interlacing forces strict ordering of the longer row. Thus ties in a
weakly ordered row are correctly assigned zero by the determinant theorem. -/
theorem TwoRowInterlaces.strictMono_right {n : ℕ} {x : Fin n → ℝ}
    {y : Fin (n + 1) → ℝ} (h : TwoRowInterlaces x y) : StrictMono y := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (h i).1.trans_le (h i).2

/-- Exact interlacing also forces strict ordering of the shorter row. -/
theorem TwoRowInterlaces.strictMono_left {n : ℕ} {x : Fin n → ℝ}
    {y : Fin (n + 1) → ℝ} (h : TwoRowInterlaces x y) : StrictMono x := by
  intro i j hij
  have hfin : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
  exact ((h i).2.trans (h.strictMono_right.monotone hfin)).trans_lt (h j).1

end
end ExactSolIPS
