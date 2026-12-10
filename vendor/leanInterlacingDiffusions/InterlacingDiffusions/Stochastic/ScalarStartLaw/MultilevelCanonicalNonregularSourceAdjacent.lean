module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularOnBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelIdentifiedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentCanonicalInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalNonregular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinkSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! The actual nonregular ordinary unequal pair for arbitrary upper starts,
using genuine elapsed transition families and actual Gibbs lower-path input. -/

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
local notation "Fibre" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

open ContinuousPathHorizon

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "weightPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer Fibre weightPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xset) S _ _ Fibre
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) weightPair
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xset) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : S) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1


local notation "Ph" => fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ j i, IsBrownianReal (B j i) μ}
  {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
  {hind : ∀ j i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}

theorem gtSourceAdjacentIdentification_nonregular
    {v : ℝ} (hv : v ∈ I)
    (hLowerSigma : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpperSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly Kn : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kn : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (z : ∀ j, GTInteriorRow (I) j)
    (ξ : ∀ j, Ω → GTInteriorRow (I) j)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (I) j))
    (link : ∀ j, Kernel (GTInteriorRow (I) (j+1)) (GTInteriorRow (I) j))
    [∀ j, IsMarkovKernel (link j)]
    (C : ℕ → MultilevelUpperCoefficients)
    (hσ : (C n).σ = fun r => Real.sqrt (2*a r)) (hbC : (C n).b=b)
    (hEL : (C n).eL=none) (hEU : (C n).eU=none) (hDomain : (C n).domain ⊆ I)
    (hLowerK : ∀ s t, s≤t → (K n).kernel s t=yDoob (t-s))
    (hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=Ph (t-s))
    (hLink : link n=(Λ).map (liveYProjection : S → Yset)) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z R.isOpen K link ξ C n := by
  refine ⟨?_,?_⟩
  · intro x
    rw [hLink]
    exact ae_gtLowerLink_weakInterlaces R hc hh x
  · intro noise L U hLower Hinput hDriverRead hDrivers
    exact gtIdentifiedUpper_nonregular_of_original F₀ G₀ R hNull hc hk rate h hv hLowerSigma hUpperSigma
      Lb Ly Kn hb hyb hρ hNoise hh hPos hEigen hNorm z ξ K link noise L Hinput (C n) U
      hσ hbC hEL hEU hDomain hLower hDrivers
      (hDriverRead.mono fun ω he t => funext (he t)) hLowerK hUpperK hLink

end InterlacingDiffusions.Stochastic.ScalarStartLaw
