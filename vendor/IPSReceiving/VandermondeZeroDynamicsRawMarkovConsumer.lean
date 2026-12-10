import ActualVandermondeZeroPathConsumer
import StrictDoobHorizonTransportConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport
import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! The raw continuous path validates the same transition identity as the
interior typed observations. The time-zero coordinate is deterministic
almost surely, which suffices for the full original natural past. -/

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ExactSolIPS

/-- Raw evaluation on the continuous positional sample law. -/
def vandermonde_actualEntranceCanonicalProcess {N : ℕ}
    (ν : Measure C(ℝ≥0,Fin N → ℝ)) [hν : IsProbabilityMeasure ν] :
    Process C(ℝ≥0,Fin N → ℝ) N where
  law := ν
  probabilityLaw := hν
  filtration := continuousPositionFiltration (Fin N → ℝ)
  path t ω := ω t
  adapted := continuousPositionFiltration_adapted
  continuous := Eventually.of_forall fun ω => ω.continuous

private theorem vandermondeRawHistory_ae_event_representation
    {I : Interval} {N : ℕ} (z₀ : interiorStrictChamber I.carrier N)
    (x : Fin N → ℝ) (ν : Measure C(ℝ≥0,Fin N → ℝ))
    (hLive : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, strictChamber I (p t)) (s : ℝ≥0)
    {A : Set C(ℝ≥0,Fin N → ℝ)}
    (hA : MeasurableSet[continuousPositionFiltration (Fin N → ℝ) s] A) :
    ∃ B, MeasurableSet[entranceHistorySpace (fun t (p : C(ℝ≥0,Fin N → ℝ)) =>
      observationIn z₀ id (p t)) s] B ∧ B =ᵐ[ν] A := by
  let Path := C(ℝ≥0,Fin N → ℝ)
  let Z (t : ℝ≥0) (p : Path) := observationIn z₀ id (p t)
  rw [continuousPositionFiltration,Filtration.natural_eq_comap] at hA
  obtain ⟨V,hV,hAV⟩ := hA
  let past (p : Path) (r : Iic s) := if 0 < r.val then (Z r.val p).val else x
  have hPast : Measurable[entranceHistorySpace Z s] past := by
    apply @Measurable.of_eval Path (Iic s) (fun _ => Fin N → ℝ)
      (entranceHistorySpace Z s) (fun _ => inferInstance)
    intro r
    by_cases hr : 0 < r.val
    · simp only [past,ite_eq_left hr]
      exact measurable_subtype_coe.comp
        (measurable_observationSpace (fun r : Ioc (0:ℝ≥0) s => Z r.val) ⟨r.val,hr,r.property⟩)
    · simp only [past,ite_eq_right hr]
      exact measurable_const
  refine ⟨past ⁻¹' V,hPast hV,?_⟩
  filter_upwards [hLive] with p hp
  have he (r : Iic s) : past p r = p r.val := by
    by_cases hr : 0 < r.val
    · simp only [past,ite_eq_left hr,Z]
      exact observationIn_coe_of_mem z₀ id _ ⟨(hp.2 r.val hr).2,(hp.2 r.val hr).1⟩
    · have hz : r.val = 0 := le_antisymm (not_lt.mp hr) bot_le
      simpa only [past,ite_eq_right hr,hz] using hp.1.symm
  rw [← hAV]
  change (past p ∈ V) = ((fun r : Iic s => p r.val) ∈ V)
  rw [funext he]

/-- The continuous positional evaluation has the exact Markov transitions
of the weak entrance, on its original natural history including time zero. -/
theorem vandermondeRawCanonical_hasTransitions_of_entranceFDD
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) (hx : Direction.up.chamber I x)
    (ν : Measure C(ℝ≥0,Fin N → ℝ)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, strictChamber I (p t))
    (hMarg : ∀ t, ν.map (fun ω => ω t) = Q.transition t x)
    (z₀ : interiorStrictChamber I.carrier N)
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier N))
    (hMapped : ∀ s t (y : interiorStrictChamber I.carrier N),
      (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val)
    (hFDD : HasEntranceFiniteDimensionalLaws (ν.map puncture) (observe (observationIn z₀ id) z₀)
      (fun t => (Q.transition t x).map (observationIn z₀ id)) M) :
    HasTransitions (vandermonde_actualEntranceCanonicalProcess ν) Q.transition := by
  let Path := C(ℝ≥0,Fin N → ℝ)
  let Pos := C(PositiveTime,Fin N → ℝ)
  let J := interiorStrictChamber I.carrier N
  let G := continuousPositionFiltration (Fin N → ℝ)
  let O := observe (observationIn z₀ id) z₀
  let Z (t : ℝ≥0) (p : Path) := observationIn z₀ id (p t)
  let X (t : ℝ≥0) : Path → J := O t ∘ puncture
  let η (t : ℝ≥0) := (Q.transition t x).map (observationIn z₀ id)
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet
  have hObs : Measurable (observationIn z₀ id) := measurable_observationIn hJ z₀ measurable_id
  have hZm (t : ℝ≥0) : Measurable (Z t) := hObs.comp (ContinuousMap.measurable_eval t)
  have hOm (t : ℝ≥0) : Measurable (O t) := measurable_observe _ hObs z₀ t
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) := ((hOm t).comp measurable_puncture).stronglyMeasurable
  have hXZ (t : ℝ≥0) (ht : 0 < t) : X t = Z t := by
    funext ω
    exact observe_pos _ _ (⟨t,ht⟩ : PositiveTime) (puncture ω)
  have hZFDD : HasEntranceFiniteDimensionalLaws ν Z η M := by
    intro e he
    have hOall : Measurable (fun p : Pos => fun t => O (e+t) p) :=
      Measurable.of_eval (fun t => hOm (e+t))
    have hID : IdentDistrib (fun p : Path => fun t => X (e+t) p)
        (fun p : Pos => fun t => O (e+t) p) ν (ν.map puncture) :=
      ⟨(hOall.comp measurable_puncture).aemeasurable,hOall.aemeasurable,
        (Measure.map_map hOall measurable_puncture).symm⟩
    have hXFDD := hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hXm (e+t)).measurable)
      (fun t => hOm (e+t)) hID (hFDD e he)
    have heq : (fun t => X (e+t)) = fun t => Z (e+t) := by
      funext t
      exact hXZ _ (he.trans_le (le_add_of_nonneg_right bot_le))
    rwa [heq] at hXFDD
  have hPast : HasEntranceHistoryMarkovProperty ν Z M := by
    apply entranceHistoryMarkov_of_shifted_natural_markov ν Z (fun t => (hZm t).stronglyMeasurable) M
    intro e he
    let : IsProbabilityMeasure (Q.transition e x) := Q.probability e x hx
    let : IsProbabilityMeasure (η e) := (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
    exact hasNaturalMarkovProperty_of_markovFDD ν (η e) (entranceShiftTransitions M e)
      (fun u => Z (e+u)) (fun u => (hZm (e+u)).stronglyMeasurable) (hZFDD e he)
  intro s t A hA
  let f (p : Path) := A.indicator (fun _ => (1:ℝ)) (p (s+t))
  let g (p : Path) := (Q.transition t (p s) A).toReal
  have hfa : Measurable f := (measurable_const.indicator hA).comp (ContinuousMap.measurable_eval (s+t))
  have hfi : Integrable f ν := Integrable.of_bound hfa.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by by_cases hp : p (s+t) ∈ A <;> simp [f,hp])
  have hga : StronglyMeasurable[G s] g := by
    have hObs := (continuousPositionFiltration_adapted (E := Fin N → ℝ) s).measurable
    exact ((Q.measurable t A hA).ennreal_toReal.comp hObs).stronglyMeasurable
  have hgi : Integrable g ν :=
    Integrable.of_bound (hga.mono (G.le s)).aestronglyMeasurable 1 (hLive.mono fun p hp => by
      have hp' : Direction.up.chamber I (p s) := by
        rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h0 | hs
        · rw [← h0, hp.1]
          exact hx
        · exact ⟨(hp.2 s hs).1, (hp.2 s hs).2.monotone⟩
      let : IsProbabilityMeasure (Q.transition t (p s)) := Q.probability t _ hp'
      simpa only [g,Measure.real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using
        (measureReal_le_one (μ := Q.transition t (p s)) (s := A)))
  change condExp (G s) ν f =ᵐ[ν] g
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (G.le s) hfi
    (fun _ _ _ => hgi.integrableOn) ?_ hga.aestronglyMeasurable
  intro B hB _
  obtain ⟨B',hB',hBB'⟩ := vandermondeRawHistory_ae_event_representation z₀ x ν hLive s hB
  rw [setIntegral_congr_set hBB'.symm,setIntegral_congr_set hBB'.symm]
  have hHistLe : entranceHistorySpace Z s ≤ (inferInstance : MeasurableSpace Path) :=
    entranceHistorySpace_le Z hZm s
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h0 | hs
  · subst s
    have hBot : entranceHistorySpace Z 0 = ⊥ := by
      apply le_antisymm _ bot_le
      change (⨆ r : Ioc (0:ℝ≥0) 0, _) ≤ ⊥
      exact iSup_le fun r => (not_lt_of_ge r.property.2 r.property.1).elim
    rw [hBot] at hB'
    rcases MeasurableSpace.measurableSet_bot_iff.mp hB' with he | he
    · rw [he,setIntegral_empty,setIntegral_empty]
    · rw [he,setIntegral_univ,setIntegral_univ]
      have hg : g =ᵐ[ν] fun _ => (Q.transition t x A).toReal := hLive.mono fun p hp => by
        simp only [g,hp.1]
      have hConst : (∫ _ : Path, (Q.transition t x A).toReal ∂ν) = (Q.transition t x A).toReal := by
        rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      rw [integral_congr_ae hg,hConst]
      change (Q.transition t x A).toReal =
        ∫ p, A.indicator (fun _ => (1:ℝ)) (p (0+t)) ∂ν
      rw [zero_add,← integral_map (ContinuousMap.measurable_eval t).aemeasurable
        (measurable_const.indicator hA : Measurable (A.indicator (fun _ => (1:ℝ)))).aestronglyMeasurable,
        hMarg t,integral_indicator_const (1:ℝ) hA,smul_eq_mul,mul_one]
      rfl
  let E : Set J := Subtype.val ⁻¹' A
  let v : J → ℝ := E.indicator (fun _ => 1)
  let f' (p : Path) := v (Z (s+t) p)
  let g' (p : Path) := ∫ a, v a ∂M.kernel s (s+t) (Z s p)
  have hE : MeasurableSet E := measurable_subtype_coe hA
  have hv : Measurable v := measurable_const.indicator hE
  have hvB (z : J) : ‖v z‖ ≤ (1:ℝ) := by
    by_cases hz : z ∈ E <;> simp [v,hz]
  have hfi' : Integrable f' ν := Integrable.of_bound
    (hv.comp (hZm (s+t))).aestronglyMeasurable 1 (Eventually.of_forall fun p => hvB (Z (s+t) p))
  have hF : f =ᵐ[ν] f' := hLive.mono fun p hp => by
    have hMem := hp.2 (s+t) (hs.trans_le (le_add_of_nonneg_right bot_le))
    have hZraw : (Z (s+t) p).val = p (s+t) :=
      observationIn_coe_of_mem z₀ id _ ⟨hMem.2,hMem.1⟩
    by_cases h : p (s+t) ∈ A <;> simp [f,f',v,E,hZraw,h]
  have hK : g =ᵐ[ν] g' := hLive.mono fun p hp => by
    have hZraw : (Z s p).val = p s := observationIn_coe_of_mem z₀ id _ ⟨(hp.2 s hs).2,(hp.2 s hs).1⟩
    change (Q.transition t (p s) A).toReal = ∫ a, E.indicator (fun _ => (1:ℝ)) a ∂M.kernel s (s+t) (Z s p)
    rw [integral_indicator_const (1:ℝ) hE,smul_eq_mul,mul_one,← hZraw,← hMapped s t (Z s p),
      Measure.map_apply measurable_subtype_coe hA]
    rfl
  have hC : condExp (entranceHistorySpace Z s) ν f' =ᵐ[ν] g' :=
    hPast s (s+t) hs (le_add_of_nonneg_right bot_le) v hv 1 hvB
  calc
    _ = ∫ p in B', g' p ∂ν := integral_congr_ae (ae_restrict_of_ae hK)
    _ = ∫ p in B', condExp (entranceHistorySpace Z s) ν f' p ∂ν :=
      integral_congr_ae (ae_restrict_of_ae hC.symm)
    _ = ∫ p in B', f' p ∂ν := setIntegral_condExp hHistLe hfi' hB'
    _ = _ := integral_congr_ae (ae_restrict_of_ae hF.symm)

#print axioms vandermondeRawCanonical_hasTransitions_of_entranceFDD

end ExactSolIPS
