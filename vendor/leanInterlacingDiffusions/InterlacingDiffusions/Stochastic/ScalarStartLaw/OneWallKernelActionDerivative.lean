module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KernelL2Slope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RealKernelGraphBounds

/-! Positive-time identification of the pointwise derivative of a real
one-wall kernel action with the actual speed-L² operator derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
set_option quotPrecheck false
local notation "T" => (fun t : ℝ => S t.toNNReal)

include hc hk in
theorem l2Operator_real_test_ae (f : H) (g : ℝ → ℝ) (hg : Measurable g)
    (hfg : (fun x => f x) =ᵐ[ν] fun x => (g x : ℂ)) (t : ℝ≥0) :
    (fun x => S t f x) =ᵐ[ν] fun x => ((∫ y, g y ∂κ t x : ℝ) : ℂ) := by
  have hK := F.l2Operator_apply_ae hNull R D L hb hρ hNoise hc hk t f
  have h := ae_kernel_action_congr ν (κ t)
    (F.speedPairMeasure_swap hNull R D L hb hρ hNoise hc hk t)
    (Lp.stronglyMeasurable f).measurable (Complex.continuous_ofReal.measurable.comp hg) hfg
  exact hK.trans (h.trans (ae_of_all _ fun x => integral_complex_ofReal))

include hc hk in
private theorem l2Operator_slope_real_test_ae (f : H) (g : ℝ → ℝ) (hg : Measurable g)
    (hfg : (fun x => f x) =ᵐ[ν] fun x => (g x : ℂ)) (t h : ℝ) :
    let A (r x : ℝ) := ∫ y, g y ∂κ r.toNNReal x
    let V := (h⁻¹ : ℂ) • (T (t+h) f - T t f)
    (fun x => V x) =ᵐ[ν] fun x => (((A (t+h) x - A t x) / h : ℝ) : ℂ) := by
  let V := T (t+h) f - T t f
  have h1 := F.l2Operator_real_test_ae R D hNull hc hk L hb hρ hNoise f g hg hfg (t+h).toNNReal
  have h0 := F.l2Operator_real_test_ae R D hNull hc hk L hb hρ hNoise f g hg hfg t.toNNReal
  filter_upwards [Lp.coeFn_smul (h⁻¹ : ℂ) V,Lp.coeFn_sub (T (t+h) f) (T t f),h1,h0] with x hs hd h₁ h₀
  rw [hs]
  change (h : ℂ)⁻¹ * (T (t+h) f - T t f) x = _
  rw [hd]
  change (h : ℂ)⁻¹ * (T (t+h) f x - T t f x) = _
  rw [h₁,h₀,Complex.ofReal_div,Complex.ofReal_sub,div_eq_inv_mul]

include hc hk in
theorem l2Operator_deriv_real_test_ae (f : H) (g : ℝ → ℝ) (hg : Measurable g)
    (hfg : (fun x => f x) =ᵐ[ν] fun x => (g x : ℂ)) {t : ℝ} (ht : 0 < t)
    (v : ℝ → ℝ)
    (hD : ∀ x ∈ I, HasDerivAt (fun r : ℝ => ∫ y, g y ∂κ r.toNNReal x) (v x) t) :
    (fun x => (deriv T t) f x) =ᵐ[ν] fun x => (v x : ℂ) := by
  let V (h : ℝ) := (h⁻¹ : ℂ) • (T (t+h) f - T t f)
  have hT : HasDerivAt T (deriv T t) t :=
    F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc hk ht
  have h := (((ContinuousLinearMap.apply ℂ _ f).restrictScalars ℝ).hasFDerivAt
    (x := T t)).comp_hasDerivAt t hT
  have hVR : Tendsto (fun h : ℝ => h⁻¹ • (T (t+h) f - T t f))
      (𝓝[>] 0) (𝓝 ((deriv T t) f)) := h.tendsto_slope_zero_right
  have hV : Tendsto V (𝓝[>] 0) (𝓝 ((deriv T t) f)) := by
    convert hVR using 1
    funext h
    change (h⁻¹ : ℂ) • (T (t+h) f - T t f) = h⁻¹ • (T (t+h) f - T t f)
    rw [← Complex.ofReal_inv]
    rfl
  obtain ⟨hs,hs0,hsA⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae'
  have hAe : ∀ᵐ x ∂ν, ∀ n : ℕ,
      V (hs n) x = (((∫ y, g y ∂κ (t+hs n).toNNReal x) -
        (∫ y, g y ∂κ t.toNNReal x))/hs n : ℝ) := by
    rw [ae_all_iff]
    intro n
    exact F.l2Operator_slope_real_test_ae R D hNull hc hk L hb hρ hNoise f g hg hfg t (hs n)
  have hI : ∀ᵐ x ∂ν, x ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  filter_upwards [hsA,hAe,hI] with x hx hEq hxI
  have hReal : Tendsto (fun u : ℝ => ((∫ y, g y ∂κ (t+u).toNNReal x) -
      (∫ y, g y ∂κ t.toNNReal x))/u) (𝓝[>] 0) (𝓝 (v x)) := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using (hD x hxI).tendsto_slope_zero_right
  have hLim := (Complex.continuous_ofReal.continuousAt.tendsto.comp hReal).comp hs0
  apply tendsto_nhds_unique hx
  exact hLim.congr (fun n => (hEq n).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
