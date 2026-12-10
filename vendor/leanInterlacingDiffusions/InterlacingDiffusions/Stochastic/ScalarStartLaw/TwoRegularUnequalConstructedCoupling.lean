module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalFamilies
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobWallOccupation

/-! The source coupling of Theorem 2.19 for two regular reflecting walls,
with the actual random-start SDER on an independent Brownian product. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ)
  (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n h
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n h
local notation "η" => fellerDoobEigenvalue rate
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "K" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "hpair" => (h ∘ (liveYProjection : Live → Y))
local notation "μf" => twoRegularInitialFibreMeasure a b c x h

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hB hBm hBi Dₗ Dᵤ hρ hNoise in
/-- The unequal-size coupling with two finite regular reflecting primal
walls. The joint law has original coefficients, both individual pushes
and the original independent upper Brownian drivers. Both coordinate
rows have their actual Doob semigroups. -/
theorem actualTwoRegularUnequalContinuousCoupling
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞) :
    ActualTwoRegularUnequalContinuousCoupling F₀ hlu hNull₀ Lb hb R G hc x rate h := by
  let _ : IsProbabilityMeasure μf := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
  let C := (exists_twoRegularUnequalProductCouplingBasis F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    P B hB hBm hBi x μf hρ hNoise Ly hyb).some
  exact actualTwoRegularUnequalContinuousCoupling_of_reference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    P B hB hBm hBi x rate h hh hPosFin hEigen hH C

/-- Under the continuous canonical law, both physical reflecting contacts
have zero time occupation. This follows from its deterministic-time
interior observations and applies to each coordinate. -/
theorem ae_twoRegularCanonical_upperWalls_zeroOccupation {n : ℕ} {l u : ℝ}
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) [IsFiniteMeasure ν]
    (hInterior : ∀ t : ℝ≥0, ∀ᵐ f ∂ν, (f t).1.1 ∈ interiorStrictChamber (Ioo l u) (n+2)) :
    ∀ᵐ f ∂ν, ∀ i : Fin (n+2),
      volume {t : ℝ | 0 ≤ t ∧ (f t.toNNReal).1.1 i = l} = 0 ∧
      volume {t : ℝ | 0 ≤ t ∧ (f t.toNNReal).1.1 i = u} = 0 := by
  have hLower : l ∉ Ioo l u := fun h => (lt_irrefl l) h.1
  have hUpper : u ∉ Ioo l u := fun h => (lt_irrefl u) h.2
  filter_upwards
    [OneWallRegularTwoLevelStage.ae_regularCanonical_upperWall_zeroOccupation ν hLower hInterior,
      OneWallRegularTwoLevelStage.ae_regularCanonical_upperWall_zeroOccupation ν hUpper hInterior]
    with f hL hU i
  exact ⟨hL i,hU i⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

attribute [local instance] constructedScalarMeasure_probability constructedBrownianDriverMeasure_probability

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
  (hc : c ∈ Ioo l u) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "C" => canonicalTwoRegularFamilies R hlu Dₗ Dᵤ hc
local notation "F" => TwoRegularCanonicalFamilies.primal C
local notation "G" => TwoRegularCanonicalFamilies.dual C
local notation "J" => (Fin (n+2) ⊕ Fin (n+1))
local notation "hNull" => constructedScalarFiltration_null_initial

include hρ hNoise Ly hyb in
/-- Theorem 2.19 with both regular reflecting walls and independent
Brownian drivers constructed internally. The actual all-time lower
eigenrelation and the positive finite upper fibre integral remain explicit
in the resulting source statement. -/
theorem actualTwoRegularUnequalConstructedBrownianCoupling
    (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) :
    type_of% (TwoRegularJointRandomStage.actualTwoRegularUnequalContinuousCoupling
      F hlu hNull Lb hb R Dₗ Dᵤ G hc (constructedBrownianDriverMeasure J)
      (constructedBrownianDriver J) (constructedBrownianDrivers_contract J).1
      (constructedCouplingDriver_measurable J) (constructedBrownianDrivers_iIndepFun_paths J)
      x rate h hρ hNoise Ly hyb) :=
  TwoRegularJointRandomStage.actualTwoRegularUnequalContinuousCoupling
    F hlu hNull Lb hb R Dₗ Dᵤ G hc (constructedBrownianDriverMeasure J)
    (constructedBrownianDriver J) (constructedBrownianDrivers_contract J).1
    (constructedCouplingDriver_measurable J) (constructedBrownianDrivers_iIndepFun_paths J)
    x rate h hρ hNoise Ly hyb

end InterlacingDiffusions.Stochastic.ScalarStartLaw
