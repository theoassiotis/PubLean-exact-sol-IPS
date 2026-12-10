import ExactSolIPS.IntrinsicMartingaleVariation
import LaguerreEvolution.Internal.DriftPrimitiveMesh

                                                                       
                                                     

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A globally bounded rate bounds the variation of its primitive on a
finite chronological mesh. -/
theorem boundedRate_meshVariation_le (r : ℝ → ℝ)
    (hi : ∀ u v, IntervalIntegrable r volume u v) (C : ℝ≥0)
    (hb : ∀ u, ‖r u‖ ≤ (C : ℝ)) (T : ℝ≥0) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), |timeIntegralPrimitive r (uniformItoTime T n (j+1)) -
      timeIntegralPrimitive r (uniformItoTime T n j)|) ≤ (C : ℝ) * (T : ℝ) := by
  have h := timeIntegralPrimitive_mesh_variation_le r hi (uniformItoTime T n)
    (uniformItoTime_mono T n) (n+1)
  simp only [uniformItoTime_zero, uniformItoTime_last, NNReal.coe_zero] at h
  apply h.trans
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => |r u|) (a := 0) (b := (T : ℝ)) (C := (C : ℝ)) (fun u _ => by
      simpa only [Real.norm_eq_abs, abs_abs] using hb u)
  have hPos : 0 ≤ (∫ u in (0 : ℝ)..(T : ℝ), |r u|) :=
    intervalIntegral.integral_nonneg T.coe_nonneg (fun u _ => abs_nonneg (r u))
  simpa only [Real.norm_of_nonneg hPos, sub_zero, abs_of_nonneg T.coe_nonneg, mul_comm] using hI

/-- Pathwise weighted primitive sums converge in first mean on each
restriction of the original probability measure. -/
theorem setIntegral_uniformWeightedPrimitive_tendsto
    (rate : Ω → ℝ → ℝ) (V W : ℝ≥0 → Ω → ℝ)
    (hV : ∀ᵐ ω ∂μ, ∀ t, V t ω = timeIntegralPrimitive (rate ω) t)
    (hRateI : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C D : ℝ≥0) (hRateB : ∀ᵐ ω ∂μ, ∀ u, ‖rate ω u‖ ≤ (C : ℝ))
    (hWc : ∀ᵐ ω ∂μ, Continuous (fun t => W t ω))
    (hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (D : ℝ))
    (hVm : ∀ t, AEStronglyMeasurable (V t) μ) (hWm : ∀ t, AEStronglyMeasurable (W t) μ)
    (T : ℝ≥0) (U : Set Ω) :
    Tendsto (fun n => ∫ ω in U, (∑ j ∈ Finset.range (n+1),
      W (uniformItoTime T n j) ω * (V (uniformItoTime T n (j+1)) ω -
        V (uniformItoTime T n j) ω)) ∂μ) atTop
      (𝓝 (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω * rate ω r) ∂μ)) := by
  let R (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω * (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω)
  let L (ω : Ω) := ∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω * rate ω r
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    unfold R
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (hWm _).mul ((hVm _).sub (hVm _))
  have hRb (n : ℕ) : ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ (D : ℝ)*((C : ℝ)*(T : ℝ)) := by
    filter_upwards [hV, hRateI, hRateB, hWb] with ω hVω hi hb hw
    have hVar := boundedRate_meshVariation_le (rate ω) hi C hb T n
    unfold R
    simp only [hVω]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), ‖W (uniformItoTime T n j) ω *
          (timeIntegralPrimitive (rate ω) (uniformItoTime T n (j+1)) -
            timeIntegralPrimitive (rate ω) (uniformItoTime T n j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), (D : ℝ) *
          |timeIntegralPrimitive (rate ω) (uniformItoTime T n (j+1)) -
            timeIntegralPrimitive (rate ω) (uniformItoTime T n j)| := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, Real.norm_eq_abs (timeIntegralPrimitive _ _ - timeIntegralPrimitive _ _)]
        exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hVar D.coe_nonneg
  have hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hV,hRateI,hWc] with ω hVω hi hc
    simpa only [R,L,hVω] using timeIntegralPrimitive_weightedSum_tendsto (rate ω) hi
      (fun t => W t ω) hc T
  exact tendsto_integral_of_dominated_convergence (μ := μ.restrict U)
    (fun _ => (D : ℝ)*((C : ℝ)*(T : ℝ))) (fun n => (hRm n).restrict)
    (integrable_const _) (fun n => ae_restrict_of_ae (hRb n)) (ae_restrict_of_ae hLim)

private theorem secondOrderRemainder_norm_le_of_secondDeriv_bound
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) {D : ℝ≥0}
    (hD : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (D : ℝ)) (x y : ℝ) :
    ‖secondOrderTaylorRemainder f x y‖ ≤ (D : ℝ)*(y-x)^2 := by
  by_cases hxy : x = y
  · subst y
    simp [secondOrderTaylorRemainder_self]
  obtain ⟨z, _, he⟩ := taylor_second_order_mean f hf x y hxy
  have hEq : secondOrderTaylorRemainder f x y =
      ((iteratedDeriv 2 f z - iteratedDeriv 2 f x) / 2) * (y-x)^2 := by
    unfold secondOrderTaylorRemainder
    rw [he]
    ring
  rw [hEq, norm_mul, Real.norm_of_nonneg (sq_nonneg _), norm_div, Real.norm_ofNat]
  have h := (norm_sub_le (iteratedDeriv 2 f z) (iteratedDeriv 2 f x)).trans
    (add_le_add (hD z) (hD x))
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Under a uniform square-mean bound on quadratic mesh sums, the
second-order Taylor remainder has vanishing first mean. -/
theorem setIntegral_uniformTaylorRemainder_tendsto_zero
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B K : ℝ≥0)
    (hB : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (B : ℝ)) (T : ℝ≥0)
    (hQ₂ : ∀ n, MemLp (brownianQuadraticSum X (uniformItoTime T n) (n+1)) 2 μ)
    (hQb : ∀ n, (∫ ω, (brownianQuadraticSum X (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤ (K : ℝ))
    (U : Set Ω) :
    Tendsto (fun n => ∫ ω in U,
      secondOrderTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n+1) ∂μ) atTop
      (𝓝 0) := by
  let R (n : ℕ) (ω : Ω) := secondOrderTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n+1)
  let Q (n : ℕ) := brownianQuadraticSum X (uniformItoTime T n) (n+1)
  have hd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hdd : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    unfold R secondOrderTaylorSum
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    unfold secondOrderTaylorRemainder
    exact (((hf.continuous.comp_aestronglyMeasurable (hXm _)).sub
      (hf.continuous.comp_aestronglyMeasurable (hXm _))).sub
      ((hd.comp_aestronglyMeasurable (hXm _)).mul ((hXm _).sub (hXm _)))).sub
      (((hdd.div_const 2).comp_aestronglyMeasurable (hXm _)).mul (((hXm _).sub (hXm _)).pow 2))
  have hQB (n : ℕ) : ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ (B : ℝ)*Q n ω := by
    exact ae_of_all _ fun ω => by
      unfold R Q secondOrderTaylorSum brownianQuadraticSum
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => secondOrderRemainder_norm_le_of_secondDeriv_bound f hf hB _ _)
  have hQ0 (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ Q n ω := ae_of_all _ fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAbs := integral_norm_tendsto_zero_of_mesh_remainder hRm hQ₂ hQ0 B K hQB hQb
    (hXc.mono (fun ω hc ε hε => taylor_uniform_mesh_eventually_bound f hf X T ω hc ε hε))
  have hRi (n : ℕ) : Integrable (R n) μ := by
    exact Integrable.mono' (((hQ₂ n).integrable (by norm_num)).const_mul (B : ℝ)) (hRm n) (hQB n)
  refine squeeze_zero_norm ?_ hAbs
  intro n
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) (hRi n).norm)

#print axioms setIntegral_uniformWeightedPrimitive_tendsto
#print axioms setIntegral_uniformTaylorRemainder_tendsto_zero

end ExactSolIPS
