module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedUnequalDoobLaw

/-! Read the established nonregular fixed-upper-start two-level law on
the raw conditional path-space fibre. -/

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
set_option maxHeartbeats 1600000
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

/-- Given the original fixed-start upper prefixes and the matching lower
finite-dimensional laws on any raw probability space, the supplied physical
pair has the literal joint Doob finite-dimensional laws. The fallback
readout can be fixed independently of the initial upper row. -/
theorem suppliedUnequalDoob_fibre_markovFDD_of_nonregular_BC
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (x : Xset) (z₀ : S)
    (U : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Yset) (J : MarkovTransitionFamily S)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s))
    (hJointK : ∀ s t,
      letI : IsFiniteKernel (pKilled (t-s)) :=
        actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper (t-s)
      J.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair)
    (hLowerFDD : HasMarkovFiniteDimensionalLaws P U.lower ((Λ x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws P (fun t ω => observationIn z₀ id (U.observation t ω)) (Λ x) J ∧
      (∀ᵐ ω ∂P, ∀ t, U.upper t ω ∈ Xset ∧
        U.observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I) := by
  let V := U.complete
  let _ : IsProbabilityMeasure P.completion := completion_probability P
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  have hFDDc : HasMarkovFiniteDimensionalLaws P.completion V.lower ((Λ x).map liveYProjection) M :=
    (hasMarkovFiniteDimensionalLaws_completion_iff P U.lower
      (fun t => ((U.lower_adapted t).mono (ℱ.le t)).measurable) _ _).mpr hLowerFDD
  have hYm (t : ℝ≥0) : StronglyMeasurable (V.lower t) :=
    (V.lower_adapted t).mono ((completedPrefixFiltration ℱ P).le t)
  let _ : IsProbabilityMeasure ((Λ x).map liveYProjection) := by
    rw [← hFDDc.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hYm 0).measurable.aemeasurable).2 inferInstance
  have hLowerMarkov := hasNaturalMarkovProperty_of_markovFDD P.completion _ M V.lower hYm hFDDc
  have hLowerInit : P.completion.map (V.lower 0) =
      Measure.map liveYProjection (normalizedLink L hPair ∘ₘ Measure.dirac x) := by
    rw [Measure.dirac_bind (normalizedLink L hPair).measurable]
    exact hFDDc.initial
  let hBC (i : Fin (n+2)) := completedPrefixDriver_isBrownian (hB i) (hBa i)
  let hBaC (i : Fin (n+2)) := completedPrefixFiltration_adapted (P := P) (hBa i)
  let hindC (i : Fin (n+2)) := completedPrefixDriver_increment_indep (hind i)
  obtain ⟨hPhysical,_,hInitial,_,⟨MJ,hObs,hKJ,hJ⟩⟩ :=
    suppliedUnequalDoob_markov_of_nonregular_BC F₀ G₀ R hNull hc hk x rate h
      (Ω' := NullMeasurableSpace Ω P) (Q := P.completion) hBC hBaC hindC
      hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
      V M hYm hLowerMarkov hLowerK hLowerInit
  let fallback := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
  let Obs (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) := observationIn fallback id (V.observation t ω)
  have hJ' : HasNaturalMarkovProperty P.completion Obs hObs J := by
    intro s t hst f hf N hN
    have he := hJ s t hst f hf N hN
    rw [hKJ s t,← hJointK s t] at he
    exact he
  have hFDD : HasMarkovFiniteDimensionalLaws P.completion Obs (Λ x) J :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event P.completion _ J
      (Filtration.natural Obs hObs) Obs
      (fun t => (Filtration.stronglyAdapted_natural hObs t).measurable)
      (hInitial.trans (Measure.dirac_bind (normalizedLink L hPair).measurable x))
      (fun s t hst A hA => natural_markov_future_law P.completion J Obs hObs hJ' s t hst A hA)
  have he (t : ℝ≥0) : Obs t =ᵐ[P.completion]
      (fun ω : NullMeasurableSpace Ω P => observationIn z₀ id (U.observation t ω)) := by
    filter_upwards [hPhysical] with ω hW
    have hx : (Obs t ω).val = U.observation t ω := (hW t).2.2
    have hMem : U.observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I :=
      hx ▸ (Obs t ω).property
    exact Subtype.ext (hx.trans (observationIn_coe_of_mem z₀ id _ hMem).symm)
  have hLive := interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  refine ⟨(hasMarkovFiniteDimensionalLaws_completion_iff P
    (fun t ω => observationIn z₀ id (U.observation t ω))
    (fun t => (measurable_observationIn hLive z₀ measurable_id).comp (U.observation_measurable t))
    (Λ x) J).mp (hFDD.congr_observations he),?_⟩
  exact hPhysical.mono fun ω hW t => ⟨(hW t).1,(hW t).2.2 ▸ (Obs t ω).property⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
