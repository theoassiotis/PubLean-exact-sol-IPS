module

public import InterlacingDiffusions.Analysis.EdgeGapLyapunov
public import Mathlib.Analysis.Normed.Group.Constructions

/-! The finite vector of adjacent gaps and the base coordinate control the
norm of the edge configuration. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace InterlacingDiffusions.Analysis

/-- The even gap energy controls the supremum norm of the original edge vector. -/
theorem norm_pow_le_edgeGapEnergy {n : ℕ} (m : ℕ) (x : Fin (n+1) → ℝ) :
    ‖x‖^(2*m+2) ≤ (n+1 : ℝ)^(2*m+2) * edgeGapEnergy m x := by
  let p := 2*m+2
  have hp : p ≠ 0 := by dsimp only [p]; omega
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have he : Even p := ⟨m+1,by dsimp only [p]; omega⟩
  let H := edgeGapEnergy m x
  have hH : 0 ≤ H := edgeGapEnergy_nonneg m x
  let R : ℝ := H ^ ((p : ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg hH _
  have hRpow : R^p = H := Real.rpow_inv_natCast_pow hH hp
  have habs (z : ℝ) : ‖z‖^p = z^p := by
    rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (he.pow_nonneg z)]
  have hRoot {z : ℝ} (hz : z^p ≤ H) : ‖z‖ ≤ R := by
    have h := Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) _) (habs z ▸ hz) (inv_nonneg.mpr hp0.le)
    simpa only [Real.pow_rpow_inv_natCast (norm_nonneg z) hp,R] using h
  have h0 : ‖x 0‖ ≤ R := hRoot (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => he.pow_nonneg _))
  have hGap (j : Fin n) : ‖x j.succ-x j.castSucc‖ ≤ R := by
    apply hRoot
    apply (Finset.single_le_sum (fun i _ => he.pow_nonneg (x i.succ-x i.castSucc))
      (Finset.mem_univ j)).trans
    exact le_add_of_nonneg_left (he.pow_nonneg (x 0))
  have hSeq : ∀ i : Fin (n+1), ‖x i‖ ≤ (i.val+1 : ℝ)*R := by
    apply Fin.induction
    · simpa using h0
    · intro i hi
      calc
        ‖x i.succ‖ = ‖(x i.succ-x i.castSucc)+x i.castSucc‖ := by rw [sub_add_cancel]
        _ ≤ ‖x i.succ-x i.castSucc‖+‖x i.castSucc‖ := norm_add_le _ _
        _ ≤ R+(i.castSucc.val+1 : ℝ)*R := add_le_add (hGap i) hi
        _ = (i.succ.val+1 : ℝ)*R := by simp [Fin.val_succ]; ring
  have hNorm : ‖x‖ ≤ (n+1 : ℝ)*R := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (hSeq i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hR)
  have hPow := pow_le_pow_left₀ (norm_nonneg x) hNorm p
  rwa [mul_pow,hRpow] at hPow

end InterlacingDiffusions.Analysis
