module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- A bounded path with an actual derivative has a uniform linear
increment bound on the full positive ray from the time of differentiation. -/
private theorem exists_norm_sub_le_mul_of_bounded_hasDerivAt
    {f : ℝ → V} {t : ℝ} {d : V} (hd : HasDerivAt f d t)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q > 0, ‖f (t+q) - f t‖ ≤ C*q := by
  obtain ⟨δ, hδ, hLocal⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero_right 1 zero_lt_one
  refine ⟨max (‖d‖ + 1) (2*M/δ), le_max_of_le_left (by positivity), ?_⟩
  intro q hq
  by_cases hq' : q < δ
  · have hClose := hLocal (show q ∈ Ioi (0 : ℝ) from hq) (by simpa [Real.dist_eq, abs_of_pos hq] using hq')
    rw [dist_eq_norm] at hClose
    have hD : ‖q⁻¹ • (f (t+q) - f t)‖ ≤ ‖d‖ + 1 := by
      calc
        _ ≤ ‖q⁻¹ • (f (t+q) - f t) - d‖ + ‖d‖ := by
          simpa only [add_comm] using norm_le_insert' (q⁻¹ • (f (t+q) - f t)) d
        _ ≤ ‖d‖ + 1 := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq, ← div_eq_inv_mul] at hD
    exact ((div_le_iff₀ hq).mp hD).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
  · have hM₀ : 0 ≤ M := (norm_nonneg (f t)).trans (hM t)
    calc
      _ ≤ ‖f (t+q)‖ + ‖f t‖ := norm_sub_le _ _
      _ ≤ 2*M := by linarith [hM (t+q), hM t]
      _ = (2*M/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ max (‖d‖ + 1) (2*M/δ) * q :=
        mul_le_mul (le_max_right _ _) (le_of_not_gt hq') hδ.le (by positivity)

/-- The graph difference of a rescaled exponential average converges to
the derivative at its base time. The scaled increment is dominated by
(C s e^{-s}) across the full positive ray. -/
theorem tendsto_rescaledLaplace_increment
    {f : ℝ → V} (hf : Continuous f) {t : ℝ} {d : V} (hd : HasDerivAt f d t)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ),
      Real.exp (-s) • (ε⁻¹ • (f (t + ε*s) - f t))) (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨C, hC, hLinear⟩ := exists_norm_sub_le_mul_of_bounded_hasDerivAt hd hM
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hMom₀ : Integrable (fun s : ℝ => s * Real.exp (-s)) μ := by
    have hi := integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num)
    simpa only [IntegrableOn, μ, Real.rpow_one] using hi
  have hMom : (∫ s : ℝ, (Real.exp (-s) * s) ∂μ) = 1 := by
    have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
      (by norm_num) (by norm_num)
    norm_num [Real.rpow_one, Real.Gamma_two, mul_comm] at hi
    simpa only [μ, mul_comm (Real.exp _) _] using hi
  have hLimit : (∫ s : ℝ, Real.exp (-s) • (s • d) ∂μ) = d := by
    simp_rw [smul_smul]
    rw [integral_smul_const, hMom, one_smul]
  rw [← hLimit]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => C * (s * Real.exp (-s))) (Eventually.of_forall fun ε => ?_) ?_
    (hMom₀.const_mul C) ?_
  · exact ((Real.continuous_exp.comp continuous_neg).smul
      (continuous_const.smul ((hf.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const))).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hε₀ : 0 < ε := hε
    have hs₀ : 0 < s := hs
    have hi : ε⁻¹ * (C * (ε*s)) = C*s := by
      rw [show C * (ε*s) = ε * (C*s) by ring, ← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hε₀.le)]
    calc
      _ ≤ Real.exp (-s) * (ε⁻¹ * (C * (ε*s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLinear _ (mul_pos hε₀ hs₀))
          (inv_nonneg.mpr hε₀.le)) (Real.exp_pos _).le
      _ = _ := by rw [hi]; ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    have hArg : Tendsto (fun ε : ℝ => ε*s) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hCont : Continuous (fun ε : ℝ => ε*s) := by fun_prop
        simpa only [zero_mul] using (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · exact eventually_mem_nhdsWithin.mono fun ε hε => mul_pos hε hs₀
    have hDiff := hd.tendsto_slope_zero_right.comp hArg
    have hScaled := (hDiff.const_smul s).const_smul (Real.exp (-s))
    apply hScaled.congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    change Real.exp (-s) • (s • ((ε*s)⁻¹ • (f (t+ε*s) - f t))) =
      Real.exp (-s) • (ε⁻¹ • (f (t+ε*s) - f t))
    simp only [smul_smul]
    congr 1
    field_simp

/-- The normalized discounted time average in inverse-rate coordinates. -/
private def normalizedDiscountedAverage (f : ℝ → V) (t ε : ℝ) : V :=
  ε⁻¹ • ∫ r in Ioi (0 : ℝ), Real.exp (-(ε⁻¹*r)) • f (t+r)

/-- Normalized discounted averages converge pointwise at every time
where the bounded evolution is continuous. -/
theorem tendsto_normalizedDiscountedAverage
    {f : ℝ → V} (hf : Continuous f) (t : ℝ) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    Tendsto (fun ε : ℝ => ε⁻¹ • ∫ r in Ioi (0 : ℝ),
      Real.exp (-(ε⁻¹*r)) • f (t+r)) (𝓝[>] 0) (𝓝 (f t)) := by
  have hLimit : (∫ s in Ioi (0 : ℝ), Real.exp (-s) • f t) = f t := by
    rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul]
  rw [← hLimit]
  have h : Tendsto (fun ε : ℝ => ∫ s in Ioi (0 : ℝ), Real.exp (-s) • f (t + ε*s))
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s) • f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => Real.exp (-s)*M)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun s => ?_)
      ((integrableOn_exp_neg_Ioi 0).mul_const M) (ae_of_all _ fun s => ?_)
    · exact ((Real.continuous_exp.comp continuous_neg).smul
        (hf.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
    · have hCont : Continuous (fun ε : ℝ => Real.exp (-s) • f (t + ε*s)) := by fun_prop
      simpa only [zero_mul, add_zero] using
        (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  have hChange := integral_comp_mul_left_Ioi
    (fun r => Real.exp (-(ε⁻¹*r)) • f (t+r)) 0 hε₀
  rw [mul_zero] at hChange
  simpa only [← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul] using hChange

/-- The normalized discounted action and its scaled increment converge
together to the evolution and its derivative at the base time. -/
theorem tendsto_normalizedDiscountedAverage_graph
    {f : ℝ → V} (hf : Continuous f) {t : ℝ} {d : V} (hd : HasDerivAt f d t)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    Tendsto (fun ε : ℝ =>
      (ε⁻¹ • ∫ r in Ioi (0 : ℝ), Real.exp (-(ε⁻¹*r)) • f (t+r),
        ε⁻¹ • ((ε⁻¹ • ∫ r in Ioi (0 : ℝ), Real.exp (-(ε⁻¹*r)) • f (t+r)) - f t)))
      (𝓝[>] 0) (𝓝 (f t, d)) := by
  let U := normalizedDiscountedAverage f t
  change Tendsto (fun ε : ℝ => (U ε, ε⁻¹ • (U ε - f t))) (𝓝[>] 0) (𝓝 (f t,d))
  have hRescale {ε : ℝ} (hε : 0 < ε) :
      U ε = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • f (t + ε*s) := by
    have hChange := integral_comp_mul_left_Ioi
      (fun r => Real.exp (-(ε⁻¹*r)) • f (t+r)) 0 hε
    rw [mul_zero] at hChange
    simpa only [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, U, normalizedDiscountedAverage]
      using hChange.symm
  have hSecond : Tendsto (fun ε : ℝ => ε⁻¹ • (U ε - f t)) (𝓝[>] 0) (𝓝 d) := by
    apply (tendsto_rescaledLaplace_increment hf hd hM).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    have hi (g : ℝ → V) (hg : Continuous g) (hgM : ∀ r, ‖g r‖ ≤ M) :
        IntegrableOn (fun s : ℝ => Real.exp (-s) • g s) (Ioi 0) := by
      exact (integrableOn_exp_neg_Ioi 0).smul_bdd M
        hg.aestronglyMeasurable (ae_of_all _ hgM)
    have hA := hi (fun s => f (t+ε*s)) (hf.comp (by fun_prop)) (fun _ => hM _)
    have hConst := hi (fun _ => f t) continuous_const (fun _ => hM t)
    have hL : (∫ s in Ioi (0 : ℝ), Real.exp (-s) • f t) = f t := by
      rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul]
    have hRewrite (s : ℝ) :
        Real.exp (-s) • (ε⁻¹ • (f (t+ε*s) - f t)) =
          ε⁻¹ • (Real.exp (-s) • f (t+ε*s) - Real.exp (-s) • f t) := by
      simp only [smul_sub, smul_smul, mul_comm (Real.exp _) _]
    simp_rw [hRewrite]
    rw [integral_smul, integral_sub hA hConst, hL, hRescale hε₀]
  have hFirst : Tendsto U (𝓝[>] 0) (𝓝 (f t)) := by
    have hEps : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hS := (hEps.smul hSecond).add_const (f t)
    rw [zero_smul, zero_add] at hS
    apply hS.congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    change ε • (ε⁻¹ • (U ε - f t)) + f t = U ε
    rw [smul_smul, mul_inv_cancel₀ hε₀.ne', one_smul, sub_add_cancel]
  exact hFirst.prodMk_nhds hSecond

end InterlacingDiffusions.Analysis
