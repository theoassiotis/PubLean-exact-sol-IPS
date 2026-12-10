module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedTransformedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem

/-! Fixed-start supplied two-regular unequal SDERs give the actual joint
finite-dimensional laws on each initial-disintegration fibre. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "Z0" => twoRegularDoobPositionFallback
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

include Dₗ Dᵤ in
/-- Apply the checked supplied two-wall Theorem 2.19 to a genuine original
SDER fibre. The full lower initial link and all-time killed eigenrelation
are retained, and the final fallback may be fixed independently of x. -/
theorem suppliedTwoRegularUnequalDoob_fibre_markovFDD
    (x : Xi) (z₀ : Live) (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (U : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x.val)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (η rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hLowerFDD : HasMarkovFiniteDimensionalLaws P U.lower ((Λ h x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws P (fun t ω => observationIn z₀ id (U.observation t ω)) (Λ h x) J ∧
      (∀ᵐ ω ∂P, ∀ t, U.observation t ω ∈ Live ∧ StrictMono (U.upper t ω)) := by
  letI : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  have hYm (t : ℝ≥0) : StronglyMeasurable (U.lower t) := (U.lower_adapted t).mono (ℱ.le t)
  have hLowerMarkov := hasNaturalMarkovProperty_of_markovFDD P _ M U.lower hYm hLowerFDD
  obtain ⟨hPhysical,_,_,hInitial,⟨MJ,hObs,hKJ,hJ⟩,_⟩ :=
    suppliedTwoRegularUnequalDoob_markov F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      x rate h hρ hNoise Ly hyb hh hPosFin hEigen hH U M hYm hLowerMarkov hLowerK hLowerFDD.initial
  let Obs (t : ℝ≥0) (ω : Ω) := observationIn (Z0 x) id (U.observation t ω)
  have hJ' : HasNaturalMarkovProperty P Obs hObs J := by
    intro s t hst f hf N hN
    have he := hJ s t hst f hf N hN
    rw [hKJ s t,← hJointK s t] at he
    exact he
  have hFDD : HasMarkovFiniteDimensionalLaws P Obs (Λ h x) J :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event P _ J
      (Filtration.natural Obs hObs) Obs
      (fun t => (Filtration.stronglyAdapted_natural hObs t).measurable)
      hInitial (fun s t hst A hA => natural_markov_future_law P J Obs hObs hJ' s t hst A hA)
  refine ⟨hFDD.congr_observations (fun t => ?_),hPhysical.mono fun ω hω t => ⟨(hω t).1,(hω t).2.1⟩⟩
  filter_upwards [hPhysical] with ω hω
  apply Subtype.ext
  exact (hω t).2.2.trans (observationIn_coe_of_mem z₀ id _ (hω t).1).symm

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
