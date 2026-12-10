module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularOnBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelIdentifiedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentCanonicalInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalOneWall
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFromGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinkSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFixedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw

/-! Produce the actual arbitrary-upper one-regular pair FDD directly from
the lower Markov law and actual forward/reverse initial Gibbs readouts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallRegularTwoLevelStage ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  Lb hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  Lb hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xi) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : Live) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ j i, IsBrownianReal (B j i) μ}
  {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
  {hind : ∀ j i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}

theorem gtSourceAdjacentIdentification_oneRegular
    (rate : ℝ) (h : Y → ℝ≥0∞)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (I))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t*h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (z : ∀ j, GTInteriorRow (I) j)
    (ξ : ∀ j, Ω → GTInteriorRow (I) j)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (I) j))
    (link : ∀ j, Kernel (GTInteriorRow (I) (j+1)) (GTInteriorRow (I) j))
    [∀ j, IsMarkovKernel (link j)]
    (C : ℕ → MultilevelUpperCoefficients)
    (hσ : (C n).σ = fun r => Real.sqrt (2*a r)) (hbC : (C n).b=b)
    (hEL : (C n).eL=if isLower then some wall else none)
    (hEU : (C n).eU=if isLower then none else some wall) (hDomain : (C n).domain ⊆ insert wall I)
    (hLowerK : ∀ s t, s≤t → (K n).kernel s t=Pd (t-s) (eff rate (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=Ph (t-s) rate h)
    (hLink : link n=(Λ h).map (liveYProjection : Live → Y)) :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z R.isOpen K link ξ C n := by
  refine ⟨?_,?_⟩
  · intro x
    rw [hLink]
    exact ae_actualOneWallUnequalNormalizedLowerLink_weakInterlaces R hc hh x
  · intro noise L U hLower Hinput hDriverRead hDrivers
    exact gtIdentifiedUpper_oneRegular_of_original X₀ Y₀ R D hNull₀ hc hk Lb hb hρ hNoise
      q₀ u v huv hSigma rate h Ly hyb hh hPosFin hEigen hH z ξ K link noise L Hinput (C n) U
      hσ hbC hEL hEU hDomain hLower hDrivers
      (hDriverRead.mono fun ω he t => funext (he t)) hLowerK hUpperK hLink

end InterlacingDiffusions.Stochastic.ScalarStartLaw
