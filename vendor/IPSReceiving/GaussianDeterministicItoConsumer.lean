import InterlacingDiffusions.Stochastic.GaussianLimitLaw
import InfiniteDyson.FiniteGaussianIncrements
import LaguerreEvolution.Internal.UniformTimeWeightSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The integration-by-parts readout for a deterministic C¹ integrand is
the almost-sure limit of independent, right-weighted Gaussian increments.
The variance is calculated by the same grid and is independent of a
choice of Brownian basis. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open scoped Topology ENNReal NNReal BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def rightWeightedIncrementSum (f w : ℝ → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f (uniformItoTime T n (i + 1)) *
    (w (uniformItoTime T n (i + 1)) - w (uniformItoTime T n i))

private theorem rightWeightedIncrementSum_eq (f : ℝ → ℝ) (w : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    rightWeightedIncrementSum f (fun r => w r.toNNReal) T n = f T * w T - f 0 * w 0 -
      ∑ i ∈ Finset.range (n + 1), w (uniformItoTime T n i) *
        (f (uniformItoTime T n (i + 1)) - f (uniformItoTime T n i)) := by
  let g (i : ℕ) := f (uniformItoTime T n i) * w (uniformItoTime T n i)
  have hs : (∑ i ∈ Finset.range (n + 1), (g (i+1) - g i)) = f T * w T - f 0 * w 0 := by
    rw [Finset.sum_range_sub]
    simp only [g, uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero]
  rw [← hs, ← Finset.sum_sub_distrib]
  unfold rightWeightedIncrementSum
  apply Finset.sum_congr rfl
  intro i _
  simp only [g, Real.toNNReal_coe]
  ring

private theorem predictableStepFunction_mul_deriv_integral (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (w : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    (∫ r : ℝ, predictableStepFunction (fun t (_ : Unit) => w t) T n (r, ()) * deriv f r) =
      ∑ i ∈ Finset.range (n + 1), w (uniformItoTime T n i) *
        (f (uniformItoTime T n (i + 1)) - f (uniformItoTime T n i)) := by
  let q := uniformItoTime T n
  have hcD : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hCell (i : ℕ) : Integrable
      ((Ioc (q i : ℝ) (q (i+1) : ℝ)).indicator (fun r => w (q i) * deriv f r)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((continuous_const.mul hcD).intervalIntegrable (q i : ℝ) (q (i+1) : ℝ)).1
  have hFn : (fun r : ℝ => predictableStepFunction (fun t (_ : Unit) => w t) T n (r, ()) * deriv f r) =
      fun r => ∑ i ∈ Finset.range (n+1),
        (Ioc (q i : ℝ) (q (i+1) : ℝ)).indicator (fun u => w (q i) * deriv f u) r := by
    funext r
    rw [predictableStepFunction, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact (indicator_mul_left _ _ _).symm
  rw [hFn, integral_finsetSum _ (fun i _ => hCell i)]
  apply Finset.sum_congr rfl
  intro i _
  have hq : (q i : ℝ) ≤ (q (i+1) : ℝ) := uniformItoTime_mono T n i.le_succ
  have hi : (∫ r in (q i : ℝ)..(q (i+1) : ℝ), deriv f r) = f (q (i+1)) - f (q i) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun r _ => (hf.differentiable one_ne_zero).differentiableAt) (hcD.intervalIntegrable _ _)
  rw [integral_indicator measurableSet_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le hq, hi]

private theorem tendsto_step_deriv_integral (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0) :
    Tendsto (fun n => ∫ r : ℝ, predictableStepFunction (fun t (_ : Unit) => w t) T n (r, ()) * deriv f r)
      atTop (𝓝 (∫ r in (0 : ℝ)..(T : ℝ), w r.toNNReal * deriv f r)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hw.continuousOn
  let w₀ (t : ℝ≥0) (_ : Unit) := w (min t T)
  have hC₀ : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0 ⟨le_rfl, bot_le⟩)
  let C₀ : ℝ≥0 := ⟨C,hC₀⟩
  have hwb : ∀ t, ‖w₀ t ()‖ ≤ (C₀ : ℝ) :=
    fun t => hC (min t T) ⟨bot_le, min_le_right t T⟩
  have hwc : Continuous (fun t => w₀ t ()) := hw.comp (continuous_id.min continuous_const)
  have hcD : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hS : ∀ n r, predictableStepFunction (fun t (_ : Unit) => w t) T n (r, ()) =
      predictableStepFunction w₀ T n (r, ()) := by
    intro n r
    unfold predictableStepFunction
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := uniformItoTime_le T n i (Finset.mem_range.mp hi).le
    simp only [w₀,min_eq_left hi']
  simp_rw [hS]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  let majorant := (Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => C * ‖deriv f r‖)
  have hm : Integrable majorant := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((continuous_const.mul hcD.norm).intervalIntegrable _ _).1
  have hMeas (n : ℕ) : AEStronglyMeasurable
      (fun r : ℝ => predictableStepFunction w₀ T n (r, ()) * deriv f r) volume := by
    have hs : Measurable (fun r : ℝ => predictableStepFunction w₀ T n (r, ())) := by
      unfold predictableStepFunction
      exact Finset.measurable_fun_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ioc)
    exact (hs.mul hcD.measurable).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ r ∂(volume : Measure ℝ),
      ‖predictableStepFunction w₀ T n (r, ()) * deriv f r‖ ≤ majorant r := by
    apply ae_of_all
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · rw [norm_mul]
      simp only [majorant, indicator_of_mem hr]
      have ha := predictableStepFunction_bound w₀ T C₀ n (r, ()) hwb
      rw [indicator_of_mem (show (r, ()) ∈ itoTimeWindow T from hr)] at ha
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    · simp only [majorant, indicator_of_notMem hr, predictableStepFunction_outside w₀ T n (r, ()) hr,
        zero_mul, norm_zero, le_refl]
  have hPoint : ∀ᵐ r ∂(volume : Measure ℝ), Tendsto
      (fun n => predictableStepFunction w₀ T n (r, ()) * deriv f r) atTop
      (𝓝 ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun s => w s.toNNReal * deriv f s) r)) := by
    apply ae_of_all
    intro r
    have hLim := (predictableStepFunction_tendsto w₀ T (r, ()) hwc).mul_const (deriv f r)
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · have hr' := Real.toNNReal_le_iff_le_coe.mpr hr.2
      simpa only [horizonIntegrand, indicator_of_mem hr,
        indicator_of_mem (show (r, ()) ∈ itoTimeWindow T from hr), w₀, min_eq_left hr'] using hLim
    · simpa only [horizonIntegrand, indicator_of_notMem hr,
        indicator_of_notMem (show (r, ()) ∉ itoTimeWindow T from hr), zero_mul] using hLim
  simpa only [integral_indicator measurableSet_Ioc] using
    tendsto_integral_of_dominated_convergence majorant hMeas hm hBound hPoint

private theorem tendsto_rightWeightedIncrementSum (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0) :
    Tendsto (fun n => rightWeightedIncrementSum f (fun r => w r.toNNReal) T n) atTop
      (𝓝 (f T * w T - f 0 * w 0 - ∫ r in (0 : ℝ)..(T : ℝ), w r.toNNReal * deriv f r)) := by
  simpa only [rightWeightedIncrementSum_eq, ← predictableStepFunction_mul_deriv_integral f hf] using
    (tendsto_step_deriv_integral f hf w hw T).const_sub (f T * w T - f 0 * w 0)

private def rightWeightVariance (f : ℝ → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ i : Fin (n+1), (f (uniformItoTime T n (i.val+1)) ^ 2).toNNReal *
    (uniformItoTime T n (i.val+1) - uniformItoTime T n i.val)

private theorem rightWeightedIncrementSum_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t)) (f : ℝ → ℝ)
    (T : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω => rightWeightedIncrementSum f (fun r => B r.toNNReal ω) T n)
      (gaussianReal 0 (rightWeightVariance f T n)) μ := by
  let q : Fin ((n+1)+1) → ℝ≥0 := fun i => uniformItoTime T n i.val
  let c : Fin (n+1) → ℝ := fun i => f (q i.succ)
  let X (i : Fin (n+1)) (ω : Ω) := B (q i.succ) ω - B (q i.castSucc) ω
  let v (i : Fin (n+1)) : ℝ≥0 := (c i ^ 2).toNNReal * (q i.succ - q i.castSucc)
  have hq : Monotone q := fun i j hij => uniformItoTime_mono T n hij
  have hInd : iIndepFun X μ := hB.hasIndepIncrements (n+1) q hq
  have hIndC : iIndepFun (fun i ω => c i * X i ω) μ :=
    hInd.comp (fun i x => c i * x) (fun _ => by fun_prop)
  have hLaw (i : Fin (n+1)) : HasLaw (fun ω => c i * X i ω) (gaussianReal 0 (v i)) μ := by
    have hq' := hq (Fin.castSucc_le_succ i)
    have hi : HasLaw (X i) (gaussianReal 0 (q i.succ - q i.castSucc)) μ := by
      have hh := (hB.shift (q i.castSucc)).hasLaw_eval (q i.succ - q i.castSucc)
      simpa only [add_tsub_cancel_of_le hq'] using hh
    have hh := gaussianReal_const_mul hi (c i)
    simpa only [v,mul_zero,Real.toNNReal_of_nonneg (sq_nonneg (c i))] using hh
  have hM (i : Fin (n+1)) : Measurable (fun ω => c i * X i ω) :=
    measurable_const.mul ((hm _).sub (hm _))
  have h := InfiniteDyson.hasLaw_sum_gaussianReal hIndC hM (fun _ => 0) v hLaw
  have hSum (ω : Ω) : (∑ i : Fin (n+1), c i * X i ω) =
      rightWeightedIncrementSum f (fun r => B r.toNNReal ω) T n := by
    let F (i : ℕ) := f (uniformItoTime T n (i+1)) *
      (B (uniformItoTime T n (i+1)) ω - B (uniformItoTime T n i) ω)
    change (∑ i : Fin (n+1), F i.val) = _
    rw [Fin.sum_univ_eq_sum_range F]
    simp only [F, rightWeightedIncrementSum, Real.toNNReal_coe]
  rw [show (fun ω => ∑ i : Fin (n+1), c i * X i ω) =
    (fun ω => rightWeightedIncrementSum f (fun r => B r.toNNReal ω) T n) from funext hSum] at h
  simpa only [Finset.sum_const_zero,v,c,q,rightWeightVariance,Fin.val_succ,Fin.val_castSucc] using h

private theorem tendsto_rightWeightVariance (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ≥0) :
    Tendsto (rightWeightVariance f T) atTop (𝓝 ((∫ s in (0 : ℝ)..(T : ℝ), f s ^ 2).toNNReal)) := by
  let W (t : ℝ≥0) (_ : Unit) := f t ^ 2
  let right (n : ℕ) := (∑ i ∈ Finset.range (n+1), f (uniformItoTime T n (i+1)) ^ 2 *
    ((uniformItoTime T n (i+1) : ℝ) - uniformItoTime T n i))
  have hW : Continuous (W · ()) := (hf.comp NNReal.continuous_coe).pow 2
  have hLeft := uniformTimeWeightSum_tendsto W T () hW
  rw [← intervalIntegral.integral_of_le T.coe_nonneg] at hLeft
  have hInt : (∫ s in (0 : ℝ)..(T : ℝ), W s.toNNReal ()) =
      ∫ s in (0 : ℝ)..(T : ℝ), f s ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le T.coe_nonneg] at hs
    simp only [W,Real.coe_toNNReal s hs.1]
  rw [hInt] at hLeft
  have hStep (n : ℕ) : right n = uniformTimeWeightSum W T n () +
      (f T ^ 2 - f 0 ^ 2) * ((T : ℝ) / ((n : ℝ)+1)) := by
    have he (i : ℕ) : (uniformItoTime T n (i+1) : ℝ) - uniformItoTime T n i =
        (T : ℝ) / ((n : ℝ)+1) := by rw [uniformItoTime_next]; ring
    unfold right uniformTimeWeightSum
    simp only [W, he, ← Finset.sum_mul]
    have hTel := Finset.sum_range_sub (fun i => f (uniformItoTime T n i) ^ 2) (n+1)
    simp only [Finset.sum_sub_distrib,uniformItoTime_last,uniformItoTime_zero, NNReal.coe_zero] at hTel
    linear_combination ((T : ℝ) / ((n : ℝ)+1)) * hTel
  have hSmall : Tendsto (fun n : ℕ => (T : ℝ) / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hRight := hLeft.add (hSmall.const_mul (f T ^ 2 - f 0 ^ 2))
  simp only [mul_zero, add_zero, ← hStep] at hRight
  have he (n : ℕ) : (rightWeightVariance f T n : ℝ) = right n := by
    unfold rightWeightVariance
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
      NNReal.coe_sub (uniformItoTime_mono T n (Nat.le_succ _))]
    let F (i : ℕ) := f (uniformItoTime T n (i+1)) ^ 2 *
      ((uniformItoTime T n (i+1) : ℝ) - uniformItoTime T n i)
    change (∑ i : Fin (n+1), F i.val) = ∑ i ∈ Finset.range (n+1), F i
    exact Fin.sum_univ_eq_sum_range _ _
  have hFinal := continuous_real_toNNReal.continuousAt.tendsto.comp hRight
  simpa only [Function.comp_def, ← he, Real.toNNReal_coe] using hFinal

/-- The standard deterministic Brownian integral readout has Gaussian law
with variance the elapsed-time integral of the square of the multiplier. -/
theorem hasLaw_brownian_deterministicIntegrationByParts {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (T : ℝ≥0) :
    HasLaw (fun ω => f T * B T ω - ∫ r in (0 : ℝ)..(T : ℝ), B r.toNNReal ω * deriv f r)
      (gaussianReal 0 ((∫ s in (0 : ℝ)..(T : ℝ), f s ^ 2).toNNReal)) μ := by
  let X (n : ℕ) (ω : Ω) := rightWeightedIncrementSum f (fun r => B r.toNNReal ω) T n
  let Y (ω : Ω) := f T * B T ω - ∫ r in (0 : ℝ)..(T : ℝ), B r.toNNReal ω * deriv f r
  have hLaw n : HasLaw (X n) (gaussianReal 0 (rightWeightVariance f T n)) μ :=
    rightWeightedIncrementSum_hasLaw hB.toIsPreBrownianReal hm f T n
  have hConv : TendstoInMeasure μ X atTop Y := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hLaw n).aemeasurable.aestronglyMeasurable)
    filter_upwards [hB.cont,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hbc hb0
    have h := tendsto_rightWeightedIncrementSum f hf (B · ω) hbc T
    simpa only [X,Y,hb0,mul_zero,sub_zero] using h
  exact hasLaw_gaussianReal_of_tendstoInMeasure μ X Y (fun _ => 0) (rightWeightVariance f T)
    0 _ hLaw hConv tendsto_const_nhds (tendsto_rightWeightVariance f hf.continuous T)

#print axioms hasLaw_brownian_deterministicIntegrationByParts

end
end ExactSolIPS
