module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularSourceAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCompatibleBarrierEndpoints

/-! Literal scalar and endpoint data for either one-regular adjacent branch.
The original-basis identification and continuous lower compatibility are
proved consequences of these source fields. -/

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
open OneWallRegularTwoLevelStage ContinuousPathHorizon

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}

/-- Actual source data for one reflecting regular endpoint and one
nonregular opposite endpoint; no pair law or survival premise is stored. -/
structure GTOneRegularSourceData (I : Set ℝ) (n : ℕ)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    (C : ℕ → MultilevelUpperCoefficients) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ
  k : ℝ
  wall : ℝ
  isLower : Bool
  W : ScalarOneWallExhaustion I isLower wall
  E : ScalarInteriorExhaustion I c
  X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hBa₀ hind₀
  Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E hB₀ ℱ₀ hBa₀ hind₀
  R : ScalarDiffusionRegularOn a b I
  D : ScalarRegularEndpointLimits a b I wall
  hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N
  hc : c ∈ I
  hk : 0 < k
  Lb : ℝ≥0
  hb : LipschitzOnWith Lb b I
  ρ : ℝ → ℝ
  hρ : YWModulusData ρ
  hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|
  q₀ : I
  u : I
  v : I
  huv : u.val<v.val
  hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val=⊤
    else scalarFellerLowerSigma a b I c k q₀.val=⊤
  rate : ℝ
  h : GTInteriorRow I n → ℝ≥0∞
  Ly : ℝ≥0
  hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I
  hh : Measurable h
  hPos : ∀ y, 0<h y ∧ h y<∞
  hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) Y₀ R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t*h y
  hNorm : ∀ x : GTInteriorRow I (n+1),
    0<actualOneWallUnequalNormalizer (wall := wall) (a := a) (b := b) (c := c) (k := k) R.isOpen h x ∧
    actualOneWallUnequalNormalizer (wall := wall) (a := a) (b := b) (c := c) (k := k) R.isOpen h x<∞
  hσ : (C n).σ=fun r => Real.sqrt (2*a r)
  hbC : (C n).b=b
  hEL : (C n).eL=if isLower then some wall else none
  hEU : (C n).eU=if isLower then none else some wall
  hDomain : (C n).domain ⊆ insert wall I
  hLowerK : ∀ s t, s≤t → (K n).kernel s t=actualFellerKMDoobKernel (n := n+1) Y₀ R.dual
    hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (t-s) (fellerDoobEigenvalue rate (t-s)) h
  hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=X₀.actualOneWallUnequalUpperDoobKernel (n := n)
    Y₀ R D hNull hc hk Lb hb hρ hNoise q₀ u v huv hSigma (t-s) rate h
  hLink : link n=(actualOneWallUnequalNormalizedLink (wall := wall) (a := a) (b := b)
    (c := c) (k := k) (n := n) R.isOpen h).map liveYProjection

variable {I : Set ℝ} {n : ℕ}
  {K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j)}
  {link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j)}
  {C : ℕ → MultilevelUpperCoefficients}
  (D₀ : GTOneRegularSourceData (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀) I n K link C)

/-- The source fields themselves supply the actual adjacent identification
for arbitrary initial upper distributions on the original Brownian basis. -/
theorem GTOneRegularSourceData.identification
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ j i, IsBrownianReal (B j i) μ}
    {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
    {hind : ∀ j i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}
    (z : ∀ j, GTInteriorRow I j) (ξ : ∀ j, Ω → GTInteriorRow I j)
    [∀ j, IsMarkovKernel (link j)] :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z D₀.R.isOpen K link ξ C n := by
  exact gtSourceAdjacentIdentification_oneRegular D₀.X₀ D₀.Y₀ D₀.R D₀.D D₀.hNull D₀.hc D₀.hk
    D₀.Lb D₀.hb D₀.hρ D₀.hNoise D₀.q₀ D₀.u D₀.v D₀.huv D₀.hSigma
    D₀.rate D₀.h D₀.Ly D₀.hyb D₀.hh D₀.hPos D₀.hEigen D₀.hNorm z ξ K link C
    D₀.hσ D₀.hbC D₀.hEL D₀.hEU D₀.hDomain D₀.hLowerK D₀.hUpperK D₀.hLink

include D₀ in
/-- The actual killed lower reference supplies compatibility for every
upper initial probability, including arbitrary initial mixtures. -/
theorem GTOneRegularSourceData.compatible
    (z : ∀ j, GTInteriorRow I j) (ν : Measure (GTInteriorRow I (n+1)))
    [IsProbabilityMeasure ν] :
    Nonempty (GTCompatibleBarrierLaw (z n) (K n) (link n ∘ₘ ν)) := by
  let z₀ := regularStrictFibrePair (wall := D₀.wall) (z (n+1)) D₀.R.ordConnected
    (StrictUnequalInitialFibre.midpoint (z (n+1)))
  exact nonempty_gtCompatibleBarrierLaw_oneRegular D₀.X₀ D₀.Y₀ D₀.R D₀.D D₀.hNull D₀.hc D₀.hk
    D₀.Lb D₀.hb D₀.hρ D₀.hNoise D₀.q₀ D₀.u D₀.v D₀.huv D₀.hSigma z₀ (z n) D₀.rate D₀.h
    D₀.hh D₀.hPos D₀.hEigen D₀.hNorm ν (K n) D₀.hLowerK (link n) D₀.hLink

alias GTOneRegularSourceData.adjacentIdentification := GTOneRegularSourceData.identification
alias GTOneRegularSourceData.compatibleBarrier := GTOneRegularSourceData.compatible

/-- Both endpoint-specific obligations of the source induction are
consequences of the literal scalar data. -/
theorem GTOneRegularSourceData.dispatch
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}
    {B : ∀ j, Fin (j+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ j i, IsBrownianReal (B j i) μ}
    {hBa : ∀ j i, StronglyAdapted ℱ (B j i)}
    {hind : ∀ j i s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω => B j i t ω-B j i s ω) inferInstance) (ℱ s) μ}
    (z : ∀ j, GTInteriorRow I j) (ξ : ∀ j, Ω → GTInteriorRow I j)
    [∀ j, IsMarkovKernel (link j)] :
    GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z D₀.R.isOpen K link ξ C n ∧
      ∀ (ν : Measure (GTInteriorRow I (n+1))), IsProbabilityMeasure ν →
        Nonempty (GTCompatibleBarrierLaw (z n) (K n) (link n ∘ₘ ν)) := by
  refine ⟨D₀.identification z ξ,?_⟩
  intro ν hν
  letI := hν
  exact D₀.compatible z ν

end InterlacingDiffusions.Stochastic.ScalarStartLaw
