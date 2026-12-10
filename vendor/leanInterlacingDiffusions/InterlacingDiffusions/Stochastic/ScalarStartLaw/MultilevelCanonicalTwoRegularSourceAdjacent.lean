module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinkSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularOnBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentCanonicalInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalTwoRegular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFromGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularTransitions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFixedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The literal two-regular source fields discharge the adjacent
identification interface used in Proposition 3.1. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily InterlacingDiffusions.Multilevel

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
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

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Pair" => (XA × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η rate t) (H h))
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xi) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : Live) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "MActual" => actualTwoRegularLowerDoobTransition (hNull₀ := hNull₀) (G := G) (hc := hc)
local notation "JActual" => actualTwoRegularJointDoobTransition (F₀ := F₀) (hlu := hlu)
  (hNull₀ := hNull₀) (Lb := Lb) (hb := hb) (R := R) (G := G) (hc := hc) Dₗ Dᵤ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ j i, IsBrownianReal (B j i) μ}
  {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
  {hind : ∀ j i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}

include Dₗ Dᵤ in
/-- The two-regular source-specific constructor requires no joint law
or canonical SDER premise: these follow from the actual constructed row. -/
theorem gtSourceAdjacentIdentification_twoRegular
    (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (z : ∀ j, GTInteriorRow (Ioo l u) j)
    (ξ : ∀ j, Ω → GTInteriorRow (Ioo l u) j)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (Ioo l u) j))
    (link : ∀ j, Kernel (GTInteriorRow (Ioo l u) (j+1)) (GTInteriorRow (Ioo l u) j))
    [∀ j, IsMarkovKernel (link j)]
    (C : ℕ → MultilevelUpperCoefficients)
    (hσ : (C n).σ = fun r => Real.sqrt (2*a r)) (hbC : (C n).b=b)
    (hEL : (C n).eL=some l) (hEU : (C n).eU=some u) (hDomain : (C n).domain ⊆ Icc l u)
    (hLowerK : ∀ s t, s≤t → (K n).kernel s t=Pd (t-s) (η rate (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=Ph (t-s) rate h)
    (hLink : link n=(Λ h).map (liveYProjection : Live → Y)) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z R.isOpen K link ξ C n := by
  refine ⟨?_,?_⟩
  · intro x
    rw [hLink]
    exact ae_actualTwoRegularUnequalNormalizedLowerLink_weakInterlaces R hc hh x
  · intro noise L U hLower Hinput hDriverRead hDrivers
    exact gtIdentifiedUpper_twoRegular_of_original F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      rate h hρ hNoise Ly hyb hh hPosFin hEigen hH z ξ K link noise L Hinput (C n) U
      hσ hbC hEL hEU hDomain hLower hDrivers
      (hDriverRead.mono fun ω he t => funext (he t)) hLowerK hUpperK hLink

end InterlacingDiffusions.Stochastic.ScalarStartLaw
