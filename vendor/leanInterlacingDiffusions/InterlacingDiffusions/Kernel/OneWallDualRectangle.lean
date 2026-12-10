module

public import InterlacingDiffusions.Kernel.FlowBlockPositivity
import Mathlib.Tactic

/-! Transposed CDF complements preserve the exact mixed rectangle
determinant when cross-level rank shifts are complementary. This finite
algebra transfers the killed dual rectangle sign to a reflecting primal. -/

@[expose] public section
noncomputable section
open Matrix Set Function
open scoped BigOperators
namespace InterlacingDiffusions

/-- A CDF complemented after exchanging its source and terminal arguments. -/
def transposedCDFComplement (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := 1-F y x

/-- Exchanging both levels and both sets of variables transposes the
rectangle matrix and negates the two off-diagonal blocks. The two sign
factors have square one, so the actual determinants agree. -/
theorem flowCDFRectangle_det_transposedComplement
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Matrix (α ⊕ β) (α ⊕ β) ℝ) (d : Matrix (β ⊕ α) (β ⊕ α) ℝ)
    (hShift : ∀ i j, d (.inl j) (.inr i) = 1-s (.inl i) (.inr j))
    (F : ℝ → ℝ → ℝ) (x lX uX : α → ℝ) (lY uY yp : β → ℝ) :
    (flowCDFRectangleMatrix s F x lX uX lY uY yp).det =
      (flowCDFRectangleMatrix d (transposedCDFComplement F) yp lY uY lX uX x).det := by
  let M := flowCDFRectangleMatrix s F x lX uX lY uY yp
  let N := flowCDFRectangleMatrix d (transposedCDFComplement F) yp lY uY lX uX x
  let e := Equiv.sumComm α β
  let v : α ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hMat : N.submatrix e e = diagonal v * M.transpose * diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [N,M,e,v,flowCDFRectangleMatrix,flowCDFColumnDifferences,
          transposedCDFComplement]
      | inr j => simp [N,M,e,v,flowCDFRectangleMatrix,flowCDFColumnDifferences,
          transposedCDFComplement]; ring
    | inr i =>
      cases j with
      | inl j => simp [N,M,e,v,flowCDFRectangleMatrix,flowCDFColumnDifferences,
          transposedCDFComplement,hShift]
      | inr j => simp [N,M,e,v,flowCDFRectangleMatrix,flowCDFColumnDifferences,
          transposedCDFComplement]
  have hv : (∏ i, v i)*(∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases i <;> norm_num [v]
  have hDet := congrArg Matrix.det hMat
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_diagonal,Matrix.det_transpose] at hDet
  change M.det = N.det
  rw [hDet]
  calc
    M.det = 1*M.det := (one_mul _).symm
    _ = ((∏ i, v i)*(∏ i, v i))*M.det := by rw [hv]
    _ = ((∏ i, v i)*M.det)*(∏ i, v i) := by ring

/-- Complementary cross-level ranks after exchanging the level labels. -/
theorem flowRankShift_sumComm_complement
    {α β : Type*} {m : ℕ} (r : Fin m ≃ α ⊕ β) (i : α) (j : β) :
    flowRankShift (fun k => ((r.trans (Equiv.sumComm α β)).symm k).val) (.inl j) (.inr i) =
      1-flowRankShift (fun k => (r.symm k).val) (.inl i) (.inr j) := by
  have hne : (r.symm (.inl i)).val ≠ (r.symm (.inr j)).val := by
    intro h
    have he := r.symm.injective (Fin.ext h)
    cases he
  change (if (r.symm (.inr j)).val < (r.symm (.inl i)).val then (1 : ℝ) else 0) =
    1-(if (r.symm (.inl i)).val < (r.symm (.inr j)).val then 1 else 0)
  split_ifs <;> norm_num <;> omega

/-- The exact ranked rectangle duality, with all four sign factors fixed. -/
theorem flowCDFRectangle_det_ranked_transposedComplement
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {m : ℕ} (r : Fin m ≃ α ⊕ β) (F : ℝ → ℝ → ℝ)
    (x lX uX : α → ℝ) (lY uY yp : β → ℝ) :
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val)) F x lX uX lY uY yp).det =
      (flowCDFRectangleMatrix
        (flowRankShift (fun k => ((r.trans (Equiv.sumComm α β)).symm k).val))
        (transposedCDFComplement F) yp lY uY lX uX x).det :=
  flowCDFRectangle_det_transposedComplement _ _ (flowRankShift_sumComm_complement r)
    F x lX uX lY uY yp

end InterlacingDiffusions
