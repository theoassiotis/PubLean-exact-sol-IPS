module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KernelL2Average
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! The actual scalar difference quotients, written as pointwise real
rows and then embedded in complex speed L², have the operator slope limit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include hnull hc hk in
theorem actual_scalar_timeSlope_coeFn_ae
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℝ) (hg : Measurable g)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (g x : ℂ))
    (t h : ℝ) :
    let S := fun r : ℝ => actualLifetimeL2Operator F R hnull hc hk r.toNNReal
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let V := (h⁻¹ : ℂ) • (S (t+h) f - S t f)
    (fun x => V x) =ᵐ[scalarSpeedMeasure a b I c k]
      fun x => (((A (t+h) x - A t x) / h : ℝ) : ℂ) := by
  let S := fun r : ℝ => actualLifetimeL2Operator F R hnull hc hk r.toNNReal
  have hA₁ := actualLifetimeL2Operator_real_test_ae F R hnull hc hk f g hg hfg (t+h).toNNReal
  have hA₀ := actualLifetimeL2Operator_real_test_ae F R hnull hc hk f g hg hfg t.toNNReal
  filter_upwards [Lp.coeFn_smul (h⁻¹ : ℂ) (S (t+h) f - S t f),
    Lp.coeFn_sub (S (t+h) f) (S t f), hA₁, hA₀] with x hs hd h₁ h₀
  rw [hs]
  change (h : ℂ)⁻¹ * (S (t+h) f - S t f) x = _
  rw [hd]
  change (h : ℂ)⁻¹ * (S (t+h) f x - S t f x) = _
  rw [h₁, h₀, Complex.ofReal_div, Complex.ofReal_sub, div_eq_inv_mul]

include hnull hc hk in
theorem actual_scalar_timeSlope_tendsto_L2
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) {t : ℝ} (ht : 0 < t) :
    let S := fun r : ℝ => actualLifetimeL2Operator F R hnull hc hk r.toNNReal
    Tendsto (fun h : ℝ => (h⁻¹ : ℂ) • (S (t+h) f - S t f))
      (𝓝[>] 0) (𝓝 ((deriv S t) f)) := by
  let S := fun r : ℝ => actualLifetimeL2Operator F R hnull hc hk r.toNNReal
  have hS : HasDerivAt S (deriv S t) t :=
    actualLifetimeL2Operator_hasDerivAt F R hnull hc hk ht
  have ha := (((ContinuousLinearMap.apply ℂ _ f).restrictScalars ℝ).hasFDerivAt
    (x := S t)).comp_hasDerivAt t hS
  have hh := ha.tendsto_slope_zero_right
  change Tendsto (fun h : ℝ => h⁻¹ • (S (t+h) f - S t f))
    (𝓝[>] 0) (𝓝 ((deriv S t) f)) at hh
  change Tendsto (fun h : ℝ => (h⁻¹ : ℂ) • (S (t+h) f - S t f))
    (𝓝[>] 0) (𝓝 ((deriv S t) f))
  have he : (fun h : ℝ => h⁻¹ • (S (t+h) f - S t f)) =
      (fun h : ℝ => (h⁻¹ : ℂ) • (S (t+h) f - S t f)) := by
    funext h
    rw [← Complex.ofReal_inv]
    rfl
  rwa [he] at hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
