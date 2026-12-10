module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! The normalized difference of path-independent scalar Brownian drivers. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Two independent scalar Brownian paths have a Brownian difference
after multiplication by the inverse square root of two. -/
theorem isBrownianReal_normalized_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B C : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (hInd : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) :
    IsBrownianReal (fun t ω => (Real.sqrt 2)⁻¹ * (B t ω-C t ω)) P := by
  let D (t : ℝ≥0) (ω : Ω) := B t ω - C t ω
  let ρ : ℝ := (Real.sqrt 2)⁻¹
  have hD : IsGaussianProcess D P := by
    refine ⟨fun J => ?_⟩
    have hJoint : IndepFun (fun ω => J.restrict (B · ω)) (fun ω => J.restrict (C · ω)) P :=
      hInd.comp J.measurable_restrict J.measurable_restrict
    exact iIndepFun.hasGaussianLaw_fun_sub
      (hB.isGaussianProcess.hasGaussianLaw J) (hC.isGaussianProcess.hasGaussianLaw J) hJoint
  have hB₂ (s : ℝ≥0) : MemLp (B s) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hC₂ (s : ℝ≥0) : MemLp (C s) 2 P := (hC.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hD₂ (s : ℝ≥0) : MemLp (D s) 2 P := (hB₂ s).sub (hC₂ s)
  have hBC (s t : ℝ≥0) : cov[B s,C t;P] = 0 :=
    (hInd.comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero (hB₂ s) (hC₂ t)
  have hCB (s t : ℝ≥0) : cov[C s,B t;P] = 0 := by rw [covariance_comm,hBC]
  have hGaussian : IsGaussianProcess (fun t ω => ρ * D t ω) P :=
    hD.smul (fun _ => ρ)
  refine ⟨IsGaussianProcess.isPreBrownianReal_of_covariance hGaussian ?_ ?_,?_⟩
  · intro t
    change (∫ ω, ρ * (B t ω-C t ω) ∂P) = 0
    rw [integral_const_mul,integral_sub (hB.integrable_eval t) (hC.integrable_eval t),
      hB.integral_eval,hC.integral_eval,sub_zero,mul_zero]
  · intro s t hst
    change cov[fun ω => ρ*D s ω,fun ω => ρ*D t ω;P] = (s:ℝ)
    rw [covariance_const_mul_left,covariance_const_mul_right]
    have hCov : cov[D s,D t;P] = (2:ℝ)*s := by
      change cov[fun ω => B s ω-C s ω,fun ω => B t ω-C t ω;P] = _
      rw [covariance_fun_sub_left (hB₂ s) (hC₂ s) (hD₂ t),
        covariance_fun_sub_right (hB₂ s) (hB₂ t) (hC₂ t),
        covariance_fun_sub_right (hC₂ s) (hB₂ t) (hC₂ t),
        hB.covariance_eval,hC.covariance_eval,hBC,hCB,min_eq_left hst]
      ring
    rw [hCov]
    have hρ : ρ^2 * 2 = 1 := by
      dsimp [ρ]
      rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    linear_combination (s:ℝ) * hρ
  · filter_upwards [hB.cont,hC.cont] with ω hBc hCc
    exact continuous_const.mul (hBc.sub hCc)

end InterlacingDiffusions.Stochastic
