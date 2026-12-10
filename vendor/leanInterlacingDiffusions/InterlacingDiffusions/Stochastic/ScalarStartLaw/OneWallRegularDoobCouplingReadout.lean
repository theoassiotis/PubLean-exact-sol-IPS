module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobAmbient
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedUpperPaths
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! Upper and lower observations of the actual regular-wall joint Doob
finite-dimensional laws on the original sample space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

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
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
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
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue

def elapsedTransitionFamily {E : Type*} [MeasurableSpace E]
    (U : ℝ≥0 → Kernel E E)
    (hU : U 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (U t)) ∧
      ∀ s t, U (s+t) = U t ∘ₖ U s) : MarkovTransitionFamily E where
  kernel s t := U (t-s)
  markov s t := hU.2.1 _
  identity s := by rw [tsub_self,hU.1]
  composition s t r hst htr := by
    rw [← hU.2.2,add_comm,tsub_add_tsub_cancel htr hst]

include hSigma huv q₀ in
/-- Read the literal upper path and the lower observation from any joint
law with the actual normalised transition and initial fibre. The ambient
upper filtration accommodates reflecting-wall visits, and comparison
with the independent killed reference gives strict ranks at all times. -/
theorem actualOneWallUnequalDoobCoupling_readout
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (raw : ℝ≥0 → Ω → A) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = Qh (t-s) (eff rate (t-s)) h)
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h x) M)
    (hPhysical : ∀ᵐ ω ∂ν, ∀ t, raw t ω ∈ Live)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[ν] raw t)
    (hCont : ∀ᵐ ω ∂ν, Continuous (fun t => (raw t ω).1)) :
    let X (t : ℝ≥0) (ω : Ω) := (raw t ω).1
    let Yobs (t : ℝ≥0) (ω : Ω) := liveYProjection (Z t ω)
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hRaw t)).stronglyMeasurable
    (∀ᵐ ω ∂ν, ∀ t, raw t ω ∈ Live ∧ StrictMono (X t ω)) ∧
      (∀ t, ∀ᵐ ω ∂ν, (Yobs t ω).val = (raw t ω).2) ∧
      (∀ t, ∀ᵐ ω ∂ν, X t ω ∈ (Xi : Set XA)) ∧
      ν.map (X 0) = Measure.dirac x.val ∧
      ν.map (Yobs 0) = (Λ h x).map (liveYProjection : Live → Y) ∧
      (∃ (P : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, P.kernel s t = Pd (t-s) (eff rate (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY P) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ h (observationIn x id (X t ω))).map (liveYProjection : Live → Y)) := by
  intro X Yobs hX
  let μ : Measure Live := Λ h x
  let _ : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Λ h x))
  let ι : Xi → XA := Subtype.val
  let r : XA → Xi := observationIn x id
  let φ : Live → Xi := regularInteriorUpperObservation (wall := wall) x
  have hXi : MeasurableSet (Xi : Set XA) := (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
  have hY (t : ℝ≥0) : StronglyMeasurable (Yobs t) :=
    (measurable_liveYProjection.comp (hZ t).measurable).stronglyMeasurable
  have hr : Measurable r := measurable_observationIn hXi x measurable_id
  have hι : Measurable ι := measurable_subtype_coe
  have hLeft : Function.LeftInverse r ι := fun a =>
    Subtype.ext (observationIn_coe_of_mem x id a.val a.property)
  have hφ : Measurable φ := measurable_regularInteriorUpperObservation R.isOpen x
  have hSupport (x' : Xi) : ∀ᵐ z ∂Λ h x', φ z = x' :=
    ae_actualOneWallUnequalNormalizedLink_projection R.isOpen
      (measurable_actualPhysicalDualSpeed R hc k) h hh x x'
  have hMK' (s t : ℝ≥0) : M.kernel s t = Qh (t-s) (eff rate (t-s)) h := hMK s t
  have hLawAt (t : ℝ≥0) : ν.map (Z t) = Qh t (eff rate t) h ∘ₘ μ := by
    have h := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
    simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
      observedChain,hMK'] using h
  have hXiAt (t : ℝ≥0) : ∀ᵐ f ∂ν, (Z t f).val.1 ∈ (Xi : Set XA) := by
    have hEvent : MeasurableSet {z : Live | z.val.1 ∈ (Xi : Set XA)} :=
      (measurable_fst.comp measurable_subtype_coe) hXi
    rw [← ae_map_iff (hZ t).measurable.aemeasurable hEvent]
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hFDD.initial]
      filter_upwards [ae_actualOneWallUnequalNormalizedLink_upper R.isOpen
        (measurable_actualPhysicalDualSpeed R hc k) h hh x] with z hz
      exact hz ▸ x.property
    · rw [hLawAt,ae_iff]
      change (μ.bind (Qh t (eff rate t) h)) {z : Live | z.val.1 ∈ (Xi : Set XA)}ᶜ = 0
      rw [Measure.bind_apply hEvent.compl (Qh t (eff rate t) h).aemeasurable]
      exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z => ae_iff.mp
        (X₀.actualOneWallUnequalYDoobKernel_ae_upper_strictInterior Y₀ R D hNull₀ hc hk
          L hb hρ hNoise q₀ u v huv hSigma ht rate h hh z))
  have hEq (t : ℝ≥0) : ι ∘ φ ∘ Z t =ᵐ[ν] X t := by
    filter_upwards [hXiAt t,hPair t] with ω hxt hft
    exact (regularInteriorUpperObservation_eq_of_mem x (Z t ω) hxt).trans
      (congrArg Prod.fst hft)
  have hXiLiteral (t : ℝ≥0) : ∀ᵐ f ∂ν, X t f ∈ (Xi : Set XA) := by
    filter_upwards [hEq t] with f hf
    exact hf ▸ (φ (Z t f)).property
  let P := elapsedTransitionFamily (fun t => Ph t rate h)
    (X₀.actualOneWallUnequalUpperDoobKernel_semigroup Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma rate h hh hEigen hH)
  let U := elapsedTransitionFamily (fun t => Pd t (eff rate t) h)
    (actualFellerKMDoobKernel_semigroup Y₀ R.dual hNull₀ hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (eff rate) h hh hPosFin
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen)
  have hInter (s t : ℝ≥0) (_ : s ≤ t) : Λ h ∘ₖ P.kernel s t = M.kernel s t ∘ₖ Λ h := by
    change Λ h ∘ₖ Ph (t-s) rate h = M.kernel s t ∘ₖ Λ h
    rw [hMK']
    exact (X₀.actualOneWallUnequalUpperWeightedDoob_intertwining Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hSigma rate h hh hPosFin hEigen hH (t-s)).2.2.2
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind (Λ h).measurable]
    exact hFDD
  have hUpperMeas (t : ℝ≥0) : StronglyMeasurable (φ ∘ Z t) :=
    (hφ.comp (hZ t).measurable).stronglyMeasurable
  have ⟨hUpperInit,hUpperMarkov⟩ := markovFunctions_process ν (Measure.dirac x) P M (Λ h) φ
    hφ hSupport hInter Z (fun t => (hZ t).measurable) hUpperMeas hInitialFDD
  have hJoint := hasNaturalMarkovProperty_of_markovFDD ν μ M Z hZ hFDD
  have hLower := hJoint.project ν Z hZ M liveYProjection measurable_liveYProjection hY U
    (fun s t _ => by
      rw [hMK']
      exact (X₀.actualOneWallUnequalYDoobKernel_projection Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hSigma (t-s) rate h hh hPosFin (hEigen (t-s))).2.2)
  have hStrict : ∀ᵐ ω ∂ν, ∀ t, StrictMono (X t ω) :=
    X₀.ae_strictMono_of_actualOneWallUnequalUpperDoob Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma ν x rate h hh hEigen hH (fun t => φ ∘ Z t) hUpperMeas P hUpperMarkov
      (fun _ _ => rfl) hUpperInit X (fun t => (hX t).measurable) (fun t => (hEq t).symm) hCont
  have hFull : ∀ᵐ ω ∂ν, ∀ t, raw t ω ∈ Live ∧ StrictMono (X t ω) :=
    (hPhysical.and hStrict).mono fun _ hω t => ⟨hω.1 t,hω.2 t⟩
  have hLowerLiteral (t : ℝ≥0) : ∀ᵐ ω ∂ν, (Yobs t ω).val = (raw t ω).2 :=
    (hPair t).mono fun _ hω => congrArg Prod.snd hω
  refine ⟨hFull,hLowerLiteral,hXiLiteral,?_,?_,⟨U,hY,fun _ _ => rfl,hLower⟩,?_,?_⟩
  · change ν.map (φ ∘ Z 0) = Measure.dirac x at hUpperInit
    rw [← Measure.map_congr (hEq 0),← Measure.map_map hι (hUpperMeas 0).measurable,
      hUpperInit]
    exact Measure.map_dirac x
  · change ν.map (liveYProjection ∘ Z 0) = μ.map liveYProjection
    rw [← Measure.map_map measurable_liveYProjection (hZ 0).measurable,hFDD.initial]
  · intro s t hst f hf C hC
    exact ambient_markov_condExp_of_ae_observation ν X hX
      (fun t => φ ∘ Z t) hUpperMeas ι hι r hr hLeft hEq P hUpperMarkov s t hst f hf C hC
  · intro t f hf C hC
    have hp := ambient_fibre_posterior_of_ae_observation ν (Measure.dirac x) X
      hX Z (fun t => (hZ t).measurable)
      φ hφ ι hι r hr hLeft hEq P M (Λ h) hSupport hInter hInitialFDD
      t (f ∘ liveYProjection) (hf.comp measurable_liveYProjection) C
      (fun z => hC (liveYProjection z))
    change ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
      fun ω => ∫ y, f y ∂(Λ h (r (X t ω))).map (liveYProjection : Live → Y)
    simp only [integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable]
    dsimp only [Yobs,Function.comp_apply] at hp ⊢
    exact hp

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
