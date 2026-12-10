module

public import InterlacingDiffusions.Kernel.StrictInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSourceRankEquivalences
import Mathlib.Tactic

/-! Strict starting-point control for the literal two-level block determinants.
The one-sided CDF step is compared in the actual alternating source rank. -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped BigOperators

namespace InterlacingDiffusions

theorem strictMono_exists_small_separation {m : ℕ} (z : Fin m → ℝ) (hz : StrictMono z) :
    ∃ δ > 0, ∀ i j : Fin m, i < j → 2*δ < z j-z i := by
  classical
  let J := {p : Fin m × Fin m | p.1 < p.2}
  let g (p : Fin m × Fin m) := z p.2-z p.1
  by_cases hJ : J.Nonempty
  · obtain ⟨p,hp,hMin⟩ := Set.exists_min_image J g (Set.toFinite J) hJ
    have hP : 0 < g p := sub_pos.mpr (hz (show p.1 < p.2 from hp))
    refine ⟨g p/4,by positivity,fun i j hij => ?_⟩
    have hLe : g p ≤ z j-z i := hMin (i,j) hij
    linarith only [hP,hLe]
  · refine ⟨1,zero_lt_one,fun i j hij => ?_⟩
    exact (hJ ⟨(i,j),hij⟩).elim

/-- A rank-invariant determinant comparison for the literal A/B/C/D
formulas. The order-dependent B shift is used only on the correct
forbidden-gap side. -/
theorem abs_diffusionBlockDensity_sub_diagonal_le_of_rank
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    {δ H S : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hMon : Monotone (Sum.elim xp yp ∘ r))
    (hGap : ∀ i j : Fin m, i < j →
      2*δ < Sum.elim x y (r j)-Sum.elim x y (r i))
    (hA : ∀ i j, |p (x i) (xp j)| ≤ H)
    (hB : ∀ i j, ∀ d : ℝ, d = 0 ∨ d = 1 →
      |mhat (yp j)*(F (x i) (yp j)-d)| ≤ H)
    (hC : ∀ i j, |BlockFormula.C p mhat y xp i j| ≤ H)
    (hD : ∀ i j, |phat (y i) (yp j)| ≤ H)
    (hA' : ∀ i j, δ ≤ |xp j-x i| → |p (x i) (xp j)| ≤ S)
    (hB' : ∀ i j, δ ≤ |yp j-x i| →
      |mhat (yp j)*(F (x i) (yp j)-(if x i ≤ yp j then 1 else 0))| ≤ S)
    (hC' : ∀ i j, δ ≤ |xp j-y i| → |BlockFormula.C p mhat y xp i j| ≤ S)
    (hD' : ∀ i j, δ ≤ |yp j-y i| → |phat (y i) (yp j)| ≤ S) :
    let b := fun i j => flowRankShift (fun k => (r.symm k).val) (.inl i) (.inr j)
    |diffusionBlockDensity b p F phat mhat x xp y yp -
      (∏ i, p (x i) (xp i))*(∏ j, phat (y j) (yp j))|
      ≤ m.factorial * (H^(m-1)*S) := by
  let rank := fun k => (r.symm k).val
  let b : Matrix (Fin nx) (Fin ny) ℝ :=
    fun i j => flowRankShift rank (.inl i) (.inr j)
  let z := Sum.elim x y ∘ r
  let w := Sum.elim xp yp ∘ r
  let A := diffusionBlockMatrix b p F phat mhat x xp y yp
  let M := A.submatrix r r
  have hEntry (i j : Fin m) : |M i j| ≤ H := by
    rcases hi : r i with i'|i' <;> rcases hj : r j with j'|j' <;>
      simp only [M, A, Matrix.submatrix_apply,hi,hj,diffusionBlockMatrix]
    · exact hA _ _
    · change |mhat (yp j')*(F (x i') (yp j')-b i' j')| ≤ H
      apply hB
      dsimp [b,flowRankShift]
      split <;> simp
    · exact hC _ _
    · exact hD _ _
  have hSeparated (i j : Fin m)
      (h : (i < j ∧ z i + δ < w j) ∨ (j < i ∧ w j < z i - δ)) : |M i j| ≤ S := by
    have hd : δ ≤ |w j-z i| := by
      rcases h with h|h
      · exact (by linarith only [h.2] : δ ≤ w j-z i).trans (le_abs_self _)
      · exact (by linarith only [h.2] : δ ≤ -(w j-z i)).trans (neg_le_abs _)
    rcases hi : r i with i'|i' <;> rcases hj : r j with j'|j' <;>
      simp only [M,A,Matrix.submatrix_apply,hi,hj,diffusionBlockMatrix]
    · exact hA' _ _ (by simpa only [z,w,Function.comp_def,hi,hj,Sum.elim_inl] using hd)
    · have hd' : δ ≤ |yp j'-x i'| := by
        simpa only [z,w,Function.comp_def,hi,hj,Sum.elim_inl,Sum.elim_inr] using hd
      have hStep : b i' j' = (if x i' ≤ yp j' then 1 else 0) := by
        have eI : r.symm (Sum.inl i') = i := (congrArg r.symm hi).symm.trans (r.symm_apply_apply i)
        have eJ : r.symm (Sum.inr j') = j := (congrArg r.symm hj).symm.trans (r.symm_apply_apply j)
        simp only [b,flowRankShift,rank,eI,eJ]
        rcases h with ⟨hij,hh⟩|⟨hji,hh⟩
        · have hxy : x i' ≤ yp j' := by
            simp only [z,w,Function.comp_def,hi,hj,Sum.elim_inl,Sum.elim_inr] at hh
            linarith only [hδ,hh]
          rw [ite_eq_left (show i.val < j.val from hij),ite_eq_left hxy]
        · have hxy : ¬ x i' ≤ yp j' := by
            simp only [z,w,Function.comp_def,hi,hj,Sum.elim_inl,Sum.elim_inr] at hh
            linarith only [hδ,hh]
          rw [ite_eq_right (show ¬ i.val < j.val from not_lt_of_gt hji),ite_eq_right hxy]
      change |mhat (yp j')*(F (x i') (yp j')-b i' j')| ≤ S
      rw [hStep]
      exact hB' _ _ hd'
    · exact hC' _ _ (by simpa only [z,w,Function.comp_def,hi,hj,Sum.elim_inl,Sum.elim_inr] using hd)
    · exact hD' _ _ (by simpa only [z,w,Function.comp_def,hi,hj,Sum.elim_inr] using hd)
  have hDiag : (∏ i, M i i) = (∏ i, p (x i) (xp i))*(∏ j, phat (y j) (yp j)) := by
    calc
      _ = ∏ i : Fin nx ⊕ Fin ny, A i i := Fintype.prod_equiv r _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.prod_sum_type]
        rfl
  have hDet : M.det = diffusionBlockDensity b p F phat mhat x xp y yp :=
    Matrix.det_submatrix_equiv_self r A
  have hBound := abs_det_sub_diagonal_le_forbidden_gap z w hMon δ hGap M hH hS hEntry hSeparated
  rw [hDet,hDiag,Fintype.card_fin] at hBound
  exact hBound

end InterlacingDiffusions
