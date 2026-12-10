import ActualVandermondeZeroPathConsumer
import StrictDoobOccupationDynkinConsumer

/-! On the actual mixed weak-start entrance law, every positive restart
has the real repulsive generator (25), stopped on the original physical
and gap charts and on the original shifted natural filtration. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open MatrixBougerol.CanonicalItoTimeShift
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace ExactSolIPS

/-- Two transition descriptions with the same ordered rows give the same
chronological finite-dimensional law, regardless of backward row choices. -/
private theorem HasMarkovFiniteDimensionalLaws.congr_forwardKernel
    {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [SecondCountableTopology J]
    [MeasurableSpace J] [BorelSpace J] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {η : Measure J} [IsProbabilityMeasure η] {Z : ℝ≥0 → Ω → J}
    (hZ : ∀ t, StronglyMeasurable (Z t))
    {M M' : MarkovTransitionFamily J}
    (hK : ∀ s t, s ≤ t → M.kernel s t = M'.kernel s t)
    (h : HasMarkovFiniteDimensionalLaws ν Z η M) : HasMarkovFiniteDimensionalLaws ν Z η M' := by
  have hM := hasNaturalMarkovProperty_of_markovFDD ν η M Z hZ h
  have hM' : HasNaturalMarkovProperty ν Z hZ M' := by
    intro s t hs f hf B hb
    rw [← hK s t hs]
    exact hM s t hs f hf B hb
  exact hasMarkovFiniteDimensionalLaws_of_earlier_event ν η M'
    (Filtration.natural Z hZ) Z (fun t => (Filtration.stronglyAdapted_natural hZ t).measurable)
    h.initial (fun a b hab A hA => natural_markov_future_law ν M' Z hZ hM' a b hab A hA)

/-- A continuous entrance with the positive-time Markov finite-dimensional laws
specified by `HasEntranceFiniteDimensionalLaws` has the shifted, stopped repulsive
Dynkin martingale. The strict-start reference in the mixture uses
the independent coordinate construction. -/
theorem actualVandermonde_entrance_stoppedDynkin
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
    (hStanding : Standing I C L) (j : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a
      (C.atLevel L (j.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {N : ℕ}
    (p : ScalarTransitions I (C.atLevel L (j.val+1)))
    (Q : NoncollidingSemigroup I (C.atLevel L (j.val+1)) (N+1) p)
    (hp : ∀ (s : ℝ), 0 < s → ∀ u ∈ I.carrier,
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel L (j.val+1)) hStanding.1) hNull hc hk s.toNNReal u)
    (x : Fin (N+1) → ℝ) (hx : Direction.up.chamber I x)
    (ν : Measure C(ℝ≥0,Fin (N+1) → ℝ)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, strictChamber I (p t))
    (z₀ : interiorStrictChamber I.carrier (N+1))
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier (N+1)))
    (hMapped : ∀ s t (y : interiorStrictChamber I.carrier (N+1)),
      (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val)
    (hFDD : HasEntranceFiniteDimensionalLaws (ν.map puncture) (observe (observationIn z₀ id) z₀)
      (fun t => (Q.transition t x).map (observationIn z₀ id)) M)
    {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I.carrier)
    (T s : ℝ≥0) (hs : 0 < s) (m : ℕ)
    {f : (Fin (N+1) → ℝ) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    let read := fun t (p : C(ℝ≥0,Fin (N+1) → ℝ)) => p t
    let τ := vandermondeChartClock read l u T
    let ρ := vandermondeStrictOccupationClock read τ T s m
    Martingale (fun t p => f (p (min (s+t) (ρ p))) - f (p (min s (ρ p))) -
      ∫ r in Ioc (s : ℝ) ((min (s+t) (ρ p) : ℝ≥0) : ℝ),
        realRepulsiveGenerator (C.atLevel L (j.val+1)) f (p r.toNNReal))
      (shiftedFiltration (continuousPositionFiltration (Fin (N+1) → ℝ)) s) ν := by
  let D := C.atLevel L (j.val+1)
  let R := scalarRegularOfPositive I D hStanding.1
  let J := interiorStrictChamber I.carrier (N+1)
  let W (z : J) := ENNReal.ofReal (vandermonde z.val)
  let ξ := fellerDoobEigenvalue (vandermondeEigenvalue D (N+1))
  have hW : Measurable W := (CanonicalCommonEntrance.measurable_vandermonde_typed I (N+1)).ennreal_ofReal
  have hWpos (z : J) : 0 < W z ∧ W z < ⊤ :=
    ⟨ENNReal.ofReal_pos.mpr (vandermonde_pos_of_strictMono z.property.1),ENNReal.ofReal_lt_top⟩
  obtain ⟨κ,hκ,M',hM',hRows⟩ := exists_actualLifetimeDoob_positionKernel H R hNull hc hk z₀ W hW hWpos
    ξ (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
    (CanonicalCommonEntrance.actualVandermonde_eigenfunction hStanding j H hNull hc hk)
  let : IsMarkovKernel κ := hκ
  let Path := C(ℝ≥0,Fin (N+1) → ℝ)
  let Pos := C(PositiveTime,Fin (N+1) → ℝ)
  let η (t : ℝ≥0) := (Q.transition t x).map (observationIn z₀ id)
  let O := observe (observationIn z₀ id) z₀
  let Z (t : ℝ≥0) (p : Path) := observationIn z₀ id (p t)
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).measurableSet
  have hObs : Measurable (observationIn z₀ id) := measurable_observationIn hJ z₀ measurable_id
  have hO (t : ℝ≥0) : Measurable (O t) := measurable_observe _ hObs z₀ t
  have hZ (t : ℝ≥0) : Measurable (Z t) := hObs.comp (ContinuousMap.measurable_eval t)
  have hη (t : ℝ≥0) (_ : 0 < t) : IsProbabilityMeasure (η t) := by
    let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
    exact (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance
  have hForward (a b : ℝ≥0) (hab : a ≤ b) : M.kernel a b = M'.kernel a b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [M.identity,M'.identity]
    apply Kernel.ext
    intro z
    apply (MeasurableEmbedding.subtype_coe hJ).map_injective
    have h := hMapped a (b-a) z
    rw [add_tsub_cancel_of_le hab] at h
    rw [h,hM']
    exact (CanonicalCommonEntrance.actualVandermondeDoob_map_eq_transition
      hStanding j H hNull hc hk p Q hp (tsub_pos_of_lt hlt) z).symm
  have hZFDD : HasEntranceFiniteDimensionalLaws ν Z η M' := by
    intro e he
    have hE (t : ℝ≥0) : Z (e+t) = O (e+t) ∘ puncture := by
      funext p
      change observationIn z₀ id (p (e+t)) =
        observe (observationIn z₀ id) z₀ (e+t) (puncture p)
      exact (observe_pos (observationIn z₀ id) z₀
        (⟨e+t,he.trans_le le_self_add⟩ : PositiveTime) (puncture p)).symm
    have hOm : Measurable (fun ω : Pos => fun t => O (e+t) ω) := Measurable.of_eval (fun t => hO (e+t))
    have hm (f : Path) : (fun t => Z (e+t) f) = fun t => O (e+t) (puncture f) :=
      funext fun t => congrFun (hE t) f
    have hID : IdentDistrib (fun f : Path => fun t => Z (e+t) f)
        (fun p : Pos => fun t => O (e+t) p) ν (ν.map puncture) := by
      refine ⟨(Measurable.of_eval fun t => hZ (e+t)).aemeasurable,hOm.aemeasurable,?_⟩
      rw [Measure.map_map hOm measurable_puncture]
      exact Measure.map_congr (ae_of_all _ hm)
    have hLaw := hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => hZ (e+t))
      (fun t => hO (e+t)) hID (hFDD e he)
    let : IsProbabilityMeasure (η e) := hη e he
    exact HasMarkovFiniteDimensionalLaws.congr_forwardKernel (fun t => (hZ (e+t)).stronglyMeasurable)
      (fun a b hab => hForward (e+a) (e+b) (add_le_add le_rfl hab)) hLaw
  have hShift (s : ℝ≥0) : entranceShiftTransitions M' s = M' :=
    entranceShiftTransitions_eq_of_elapsed_family M'
      (fun d => actualFellerKMDoobKernel H R hNull hc hk d (ξ d) W) hM' s
  have hTyped : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, p t ∈ J :=
    hLive.mono fun p hp => ⟨hp.1,fun t ht => ⟨(hp.2 t ht).2,(hp.2 t ht).1⟩⟩
  have hRestart := vandermondePositionRestarts_of_entranceFDD z₀ x ν hTyped κ M'
    hShift hRows η hη hZFDD
  apply vandermondeShiftedChartDynkin_martingale ν κ Z hRestart D (hf.of_le (by decide)) hlu T s hs m
  intro z d
  exact actualVandermonde_stoppedDynkin_of_continuousMarkovFDD hStanding j H hNull hc hk z₀ z
    (κ z) (hRows z).1 M' hM' (hRows z).2 (vandermondeStrictChartSensor l u m) d
    (vandermondeStrictChartSensor_isCompact hlu m) (vandermondeStrictChartSensor_injective l u m)
    (fun q hq i => hseg (vandermondeStrictChartSensor_in_Icc hlu m q hq i)) hf

#print axioms actualVandermonde_entrance_stoppedDynkin

end ExactSolIPS
