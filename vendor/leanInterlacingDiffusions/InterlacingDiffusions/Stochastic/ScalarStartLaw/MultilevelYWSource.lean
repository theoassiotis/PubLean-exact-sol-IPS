module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceCoefficients

/-! Translate the modulus used for the original diffusion coefficient
sqrt(2a) to the paper's normalization sqrt(a). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Analysis

theorem YWModulusData.mul_pos {ρ : ℝ → ℝ} (h : YWModulusData ρ) (A : ℝ) (hA : 0 < A) :
    YWModulusData (fun r => A * ρ r) where
  positive := fun r hr => _root_.mul_pos hA (h.positive r hr)
  monotone := fun x hx y hy hxy => mul_le_mul_of_nonneg_left (h.monotone hx hy hxy) hA.le
  reciprocal_diverges := by
    intro b hb M
    obtain ⟨a,ha,hab,hInt⟩ := h.reciprocal_diverges b hb (M*A)
    refine ⟨a,ha,hab,?_⟩
    have he : (fun r => 1 / (A * ρ r)) = fun r => (1/A) * (1/ρ r) := by
      funext r
      simp [div_eq_mul_inv,mul_comm]
    rw [he,intervalIntegral.integral_const_mul]
    simpa only [one_div_mul_eq_div] using (lt_div_iff₀ hA).mpr hInt

end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.GTSourceRowRegularity

variable {I : Set ℝ} {C : MultilevelUpperCoefficients} (R : GTSourceRowRegularity I C)

theorem exists_normalized_YW_modulus :
    ∃ ρ : ℝ → ℝ, Analysis.YWModulusData ρ ∧
      ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (R.a x)-Real.sqrt (R.a y))^2 ≤ ρ |x-y| := by
  let A : ℝ := (C.K : ℝ) + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos C.K.coe_nonneg zero_lt_one
  refine ⟨fun r => A*C.ρ r,C.modulus.mul_pos A hA,?_⟩
  intro x hx y hy hn
  have h := C.noise_le x (R.interior_subset hx) y (R.interior_subset hy) hn
  simp only [R.diffusion_eq] at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),← mul_sub,mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hρ : 0 ≤ C.ρ |x-y| := (C.modulus.positive _ (abs_pos.mpr (sub_ne_zero.mpr hn))).le
  have hh : 0 ≤ (C.K : ℝ) * C.ρ |x-y| := _root_.mul_nonneg C.K.coe_nonneg hρ
  dsimp only [A]
  rw [add_mul,one_mul]
  linarith only [h,hρ,hh]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.GTSourceRowRegularity
