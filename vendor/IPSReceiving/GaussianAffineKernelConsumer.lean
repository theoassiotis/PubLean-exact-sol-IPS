import ExactSolIPS.GaussianDensityExtension
import IntrinsicLevyVectorConsumer
import GaussianDeterministicItoConsumer

/-! A constant positive diffusion coefficient permits direct use of the
checked intrinsic Lévy test. The resulting affine equation is solved by a
deterministic integrating factor, so only an ordinary integral of the
Brownian path enters the terminal law. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal Topology

namespace ExactSolIPS

noncomputable section

private theorem continuous_additive_affine_solve {X M : ℝ≥0 → ℝ} (hX : Continuous X)
    (hM : Continuous M) (driftRate κ x : ℝ)
    (hEquation : ∀ t : ℝ≥0,
      X t = x + M t + ∫ r in (0 : ℝ)..(t : ℝ), driftRate * X r.toNNReal + κ) (t : ℝ≥0) :
    X t = affineGaussianSlope driftRate t * x + affineGaussianIntercept driftRate κ t + M t +
      driftRate * Real.exp (driftRate * t) * ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-(driftRate * r)) * M r.toNNReal := by
  let drift : ℝ → ℝ := fun r => driftRate * X r.toNNReal + κ
  let G : ℝ → ℝ := fun r => x + ∫ s in (0 : ℝ)..r, drift s
  let factor : ℝ → ℝ := fun r => Real.exp (-(driftRate * r))
  have hd : Continuous drift :=
    (continuous_const.mul (hX.comp continuous_real_toNNReal)).add continuous_const
  have hf : Continuous factor := Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hMed : Continuous (fun s : ℝ => M s.toNNReal) := hM.comp continuous_real_toNNReal
  have hG (r : ℝ) : HasDerivAt G (drift r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).const_add x
  have hFac (r : ℝ) : HasDerivAt factor ((-driftRate) * factor r) r := by
    dsimp only [factor]
    simpa only [Pi.neg_apply, id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id r).const_mul driftRate).neg).exp
  have hG_eq (r : ℝ) (hr : 0 ≤ r) : G r = X r.toNNReal - M r.toNNReal := by
    have he := hEquation r.toNNReal
    rw [Real.coe_toNNReal r hr] at he
    change X r.toNNReal = x + M r.toNNReal + ∫ s in (0 : ℝ)..r, drift s at he
    dsimp only [G]
    linarith only [he]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => factor r * G r)
    (f' := fun r => factor r * (driftRate * M r.toNNReal + κ)) (a := (0 : ℝ)) (b := (t : ℝ))
    (fun r hr => by
      have hr0 : 0 ≤ r := (uIcc_of_le t.coe_nonneg ▸ hr).1
      convert (hFac r).mul (hG r) using 1
      dsimp only [drift]
      rw [hG_eq r hr0]
      ring)
    ((hf.mul ((continuous_const.mul hMed).add continuous_const)).intervalIntegrable _ _)
  simp only [G, factor, mul_zero, neg_zero, Real.exp_zero, intervalIntegral.integral_same,
    add_zero, one_mul] at hFTC
  have hStart : G (t : ℝ) = X t - M t := by
    simpa only [Real.toNNReal_coe] using hG_eq (t : ℝ) t.coe_nonneg
  change (∫ r in (0 : ℝ)..(t : ℝ), factor r * (driftRate * M r.toNNReal + κ)) =
    factor (t : ℝ) * G (t : ℝ) - x at hFTC
  rw [hStart] at hFTC
  have hInt :
      (∫ r in (0 : ℝ)..(t : ℝ), factor r * (driftRate * M r.toNNReal + κ)) =
        driftRate * (∫ r in (0 : ℝ)..(t : ℝ), factor r * M r.toNNReal) +
          κ * (∫ r in (0 : ℝ)..(t : ℝ), factor r) := by
    have he : (fun r : ℝ => factor r * (driftRate * M r.toNNReal + κ)) =
        fun r => driftRate * (factor r * M r.toNNReal) + κ * factor r := by
      funext r
      ring
    have h1 : IntervalIntegrable (fun r => driftRate * (factor r * M r.toNNReal)) volume 0 (t : ℝ) :=
      (continuous_const.mul (hf.mul hMed)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun r => κ * factor r) volume 0 (t : ℝ) :=
      (continuous_const.mul hf).intervalIntegrable _ _
    rw [he, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hInt] at hFTC
  have hProduct : Real.exp (driftRate * t) * factor (t : ℝ) = 1 := by
    simp [factor, ← Real.exp_add]
  have hWeighted := congrArg (fun r : ℝ => Real.exp (driftRate * t) * r) hFTC
  rw [mul_sub, ← mul_assoc, hProduct, one_mul] at hWeighted
  unfold affineGaussianSlope affineGaussianIntercept
  dsimp only [factor] at hWeighted
  linarith only [hWeighted]

private theorem affineScalar_brownian_path {Ω : Type*} [MeasurableSpace Ω] {I : Interval}
    {C₀ : Coefficients} {a : ℝ} (ha : 0 < a) (hConst : ∀ x, C₀.a x = a)
    {x : ℝ} (P : Process Ω 1) (hP : IsScalarDiffusion I C₀ x P) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P.law ∧ (∀ t, Measurable (B t)) ∧
      ∀ᵐ ω ∂P.law, ∀ t,
         P.path t ω 0 = x + Real.sqrt (2*a) * B t ω +
           ∫ r in (0 : ℝ)..(t : ℝ), C₀.b (P.path r.toNNReal ω 0) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  obtain ⟨M,hM,hGood,hC⟩ := hP.1
  let σ := Real.sqrt (2*a)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσsq : σ * σ = 2*a := Real.mul_self_sqrt (by positivity)
  let B (t : ℝ≥0) (ω : Ω) := σ⁻¹ * M 0 t ω
  have hScale {X : ℝ≥0 → Ω → ℝ} (k : ℝ) (h : IsLocalMartingale P.law P.filtration X) :
      IsLocalMartingale P.law P.filtration (fun t ω => k * X t ω) := by
    obtain ⟨τ,hτ,hτco,hτM⟩ := h
    exact ⟨τ,hτ,hτco,fun n => (hτM n).smul k⟩
  have hBa : StronglyAdapted P.filtration B := fun t => ((hM 0).1 t).const_mul _
  have hBc : ∀ᵐ ω ∂P.law, Continuous (B · ω) := by
    filter_upwards [hGood] with ω hω
    exact continuous_const.mul (hω 0).2.1
  have hB0 : B 0 =ᵐ[P.law] 0 := by
    filter_upwards [hGood] with ω hω
    simp [B,(hω 0).1]
  have hd := hC 0 0
  have hComp : IsLocalMartingale P.law P.filtration (fun t ω => M 0 t ω * M 0 t ω -
      (t : ℝ) * (2*a)) := by
    simpa only [hConst, ite_true, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hd
  have he : (fun t ω => (σ⁻¹ * σ⁻¹) * (M 0 t ω * M 0 t ω - (t : ℝ) * (2*a))) =
      fun t ω => B t ω * B t ω - (t : ℝ) := by
    funext t ω
    rw [← hσsq]
    dsimp only [B]
    field_simp [hσ.ne']
  have hBal := hScale (σ⁻¹ * σ⁻¹) hComp
  rw [he] at hBal
  obtain ⟨hBrown,_⟩ := intrinsicScalar_brownian_of_constantBracket
    (hScale σ⁻¹ (hM 0).2) hBa hBc hB0 hBal
  refine ⟨B,hBrown,(fun t => ((hBa t).mono (P.filtration.le t)).measurable),?_⟩
  filter_upwards [hGood,hP.2] with ω hω hxω t
  have h : σ * B t ω = M 0 t ω := by simp [B,hσ.ne']
  change P.path t ω 0 = x + σ * B t ω + _
  rw [h]
  simpa only [add_zero,hxω.1] using ((hω 0).2.2 t).2

/-- The coordinate row of a supplied affine diffusion with constant positive
second-order coefficient is its Gaussian law with the exact mean and variance. -/
theorem scalarCoordinateKernel_eq_affineGaussian_of_constantDiffusion {I : Interval}
    {C₀ : Coefficients} {a : ℝ} (ha : 0 < a) (hConst : ∀ x, C₀.a x = a)
    (p : ScalarTransitions I C₀) (t : ℝ≥0) (x : ℝ) (hx : x ∈ I.carrier) :
    p.coordinateKernel t x = gaussianReal
      (affineGaussianSlope C₀.b₁ t * x + affineGaussianIntercept C₀.b₁ C₀.b₀ t)
      (affineGaussianVariance a C₀.b₁ t) := by
  let driftRate := C₀.b₁
  let σ := Real.sqrt (2*a)
  let P := p.law x
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hDyn : IsScalarDiffusion I C₀ x P := p.dynamics x hx
  obtain ⟨B,hB,hBm,hEq⟩ := affineScalar_brownian_path ha hConst P hDyn
  let weight (r : ℝ) := σ * Real.exp (driftRate * ((t : ℝ) - r))
  have hWeight : ContDiff ℝ 1 weight := by
    dsimp only [weight]
    fun_prop
  have hs : σ ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hVariance : (∫ s in (0 : ℝ)..(t : ℝ), weight s ^ 2).toNNReal =
      affineGaussianVariance a driftRate t := by
    unfold affineGaussianVariance
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [weight]
    rw [mul_pow,hs,pow_two, ← Real.exp_add]
    congr 2
    ring
  have hNoise := hasLaw_brownian_deterministicIntegrationByParts hB hBm weight hWeight t
  rw [hVariance] at hNoise
  let mean := affineGaussianSlope C₀.b₁ t * x + affineGaussianIntercept C₀.b₁ C₀.b₀ t
  have hTerminal : HasLaw (fun ω => P.path t ω 0)
      (gaussianReal mean (affineGaussianVariance a driftRate t)) P.law := by
    have hPlus := gaussianReal_add_const hNoise mean
    rw [zero_add] at hPlus
    apply hPlus.congr
    filter_upwards [hEq,P.continuous,hB.cont] with ω hω hX hBb
    have hM : Continuous (fun s : ℝ≥0 => σ * B s ω) := continuous_const.mul hBb
    have he (s : ℝ≥0) : P.path s ω 0 = x + σ * B s ω +
        ∫ r in (0 : ℝ)..(s : ℝ), driftRate * (P.path r.toNNReal ω 0) + C₀.b₀ := by
      simpa only [Coefficients.b, driftRate, σ] using hω s
    have hPath := continuous_additive_affine_solve ((continuous_apply 0).comp hX)
      hM driftRate C₀.b₀ x he t
    simp only [Function.comp_apply] at hPath
    have hDeriv (r : ℝ) : deriv weight r =
        -(σ * driftRate * Real.exp (driftRate * t)) * Real.exp (-(driftRate * r)) := by
      have hh : HasDerivAt (fun r : ℝ => driftRate * ((t : ℝ)-r)) (-driftRate) r := by
        simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
          ((hasDerivAt_const r (t : ℝ)).sub (hasDerivAt_id r)).const_mul driftRate
      unfold weight
      rw [(hh.exp.const_mul σ).deriv, show driftRate * ((t : ℝ)-r) =
        driftRate*t + -(driftRate*r) by ring, Real.exp_add]
      ring
    have hWeightT : weight (t : ℝ) = σ := by simp [weight]
    change P.path t ω 0 = (weight (t : ℝ) * B t ω -
      (∫ r in (0 : ℝ)..(t : ℝ), B r.toNNReal ω * deriv weight r)) + mean
    rw [hWeightT, hPath]
    dsimp only [mean]
    simp_rw [hDeriv, show ∀ r : ℝ, B r.toNNReal ω *
        (-(σ * driftRate * Real.exp (driftRate * t)) * Real.exp (-(driftRate * r))) =
      -(σ * driftRate * Real.exp (driftRate * t)) *
        (Real.exp (-(driftRate * r)) * B r.toNNReal ω) from fun _ => by ring,
      show ∀ r : ℝ, Real.exp (-(driftRate * r)) * (σ * B r.toNNReal ω) =
        σ * (Real.exp (-(driftRate * r)) * B r.toNNReal ω) from fun _ => by ring,
      intervalIntegral.integral_const_mul]
    ring
  have hStart := hDyn.2.mono fun _ h => h.1
  rw [p.coordinateKernel_apply t x hx, ← HasTransitions.scalar_marginal p (p.markov x hx) hx hStart t,
    Measure.map_map (measurable_pi_apply (0 : Fin 1)) ((P.adapted t).mono (P.filtration.le t)).measurable]
  exact hTerminal.map_eq

/-- At positive times the selected smooth density is pointwise the Gaussian
with the exact affine mean and the deterministic variance integral. -/
theorem scalarDensity_eq_affineGaussian_of_constantDiffusion {I : Interval}
    {C₀ : Coefficients} {a : ℝ} (ha : 0 < a) (hConst : ∀ x, C₀.a x = a)
    (p : ScalarTransitions I C₀) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ I.carrier) :
    affineGaussianVariance a C₀.b₁ t ≠ 0 ∧ EqOn (p.density t x)
      (gaussianPDFReal (affineGaussianSlope C₀.b₁ t * x + affineGaussianIntercept C₀.b₁ C₀.b₀ t)
        (affineGaussianVariance a C₀.b₁ t)) I.carrier :=
  p.density_eq_gaussianPDFReal_of_coordinateKernel ht hx
    (scalarCoordinateKernel_eq_affineGaussian_of_constantDiffusion ha hConst p t x hx)

/-- The actual affine-drift, constant-diffusion scalar kernel is entire in
its starting coordinate. The witness uses the same real version as `p`. -/
def densityExtension_of_affineDrift_constantDiffusion {I : Interval} {C₀ : Coefficients} {a : ℝ}
    (ha : 0 < a) (hConst : ∀ x, C₀.a x = a) (p : ScalarTransitions I C₀) : DensityExtension p :=
  affineGaussianDensityExtension p (affineGaussianSlope C₀.b₁)
    (affineGaussianIntercept C₀.b₁ C₀.b₀) (affineGaussianVariance a C₀.b₁)
    (fun t _ x hx => scalarCoordinateKernel_eq_affineGaussian_of_constantDiffusion ha hConst p t x hx)

#print axioms scalarCoordinateKernel_eq_affineGaussian_of_constantDiffusion
#print axioms scalarDensity_eq_affineGaussian_of_constantDiffusion
#print axioms densityExtension_of_affineDrift_constantDiffusion

end
end ExactSolIPS
