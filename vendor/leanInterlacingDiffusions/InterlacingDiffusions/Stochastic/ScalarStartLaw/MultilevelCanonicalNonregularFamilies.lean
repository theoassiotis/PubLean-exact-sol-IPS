module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalUnequalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.TwoLevelSourceSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! Actual lower, upper and joint elapsed Doob transition families for the
nonregular ordinary unequal source, with all semigroup obligations discharged. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

open ContinuousPathHorizon

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xset) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- Actual nonregular Chapman--Kolmogorov from an explicitly constructed
independent Brownian basis. The analytic scalar kernels remain unchanged. -/
theorem actualNonregularUnequalBlock_add
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (s t : ℝ≥0) : pKilled (s+t) = pKilled t ∘ₖ pKilled s := by
  let Idx := Fin (n+2) ⊕ Fin (n+1)
  letI : IsProbabilityMeasure (constructedBrownianDriverMeasure Idx) :=
    constructedBrownianDriverMeasure_probability Idx
  obtain ⟨hB,hBa,hInd,hCross,hJoint,hNullB⟩ := constructedBrownianDrivers_contract Idx
  have hPaths := constructedBrownianDrivers_iIndepFun_paths Idx
  exact TwoLevelCompactStage.actualUnequalFellerBlockKernel_add_of_nonregular_BC
    F₀ G₀ R hNull hc hk (constructedBrownianDriver Idx) hB
    (constructedBrownianDriverFiltration Idx) hBa hInd hv hLower hUpper hNullB
    (fun i j => hPaths.indepFun (show (Sum.inl i : Idx) ≠ Sum.inr j from Sum.inl_ne_inr))
    hCross hJoint Lb K hb hρ hNoise s t

/-- The actual elapsed lower killed-dual Doob family. -/
def actualNonregularLowerDoobTransitionFamily
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t*h y) : MarkovTransitionFamily Yset :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily yDoob
    (actualFellerKMDoobKernel_semigroup G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) η h hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen)

/-- The actual elapsed joint nonregular block Doob family. -/
def actualNonregularJointDoobTransitionFamily
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t*h y) : MarkovTransitionFamily S :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily
    (fun t => actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper t (η t) h)
    (actualUnequalFellerYDoobKernel_semigroup F₀ G₀ R hNull hc hk hv hLower hUpper η h hh hPos
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen
      (actualNonregularUnequalBlock_add F₀ G₀ R hNull hc hk hv hLower hUpper Lb K hb hρ hNoise))

/-- The actual upper Doob family normalized by its genuine source fibre integral. -/
def actualNonregularUpperDoobTransitionFamily
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hh : Measurable h) (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t*h y)
    (hNorm : ∀ x : Xset, 0 < H x ∧ H x < ∞) : MarkovTransitionFamily Xset :=
  OneWallRegularTwoLevelStage.elapsedTransitionFamily
    (fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H)
    (actualFellerUnequalUpperNormalizer_semigroup F₀ G₀ R hNull hc hk
      hv hLower hUpper rate h hh hEigen hNorm).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
