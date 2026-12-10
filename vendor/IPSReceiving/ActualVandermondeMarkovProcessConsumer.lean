import ActualVandermondeZeroPathConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport
import InterlacingDiffusions.Kernel.ProcessDoobFuture

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace ExactSolIPS

/-- A continuous entrance with the exact finite-dimensional laws realizes the
receiving deterministic-time Markov property, including at the weak start. -/
theorem HasContinuousVandermondeEntranceAtZero.exists_markovProcess
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ}
    (hPaths : HasContinuousVandermondeEntranceAtZero Q x) (hx : Direction.up.chamber I x) :
    ∃ P : Process C(ℝ≥0,Fin N → ℝ) N,
      (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω)) ∧
      HasTransitions P Q.transition := by
  let Full := C(ℝ≥0,Fin N → ℝ)
  let Pos := C(PositiveTime,Fin N → ℝ)
  let J := interiorStrictChamber I.carrier N
  obtain ⟨μ,hμ,hPath,hMarg,z₀,M,hMapped,hFDD⟩ := hPaths
  let : IsProbabilityMeasure μ := hμ
  let O := observe (observationIn z₀ id) z₀
  let X (t : ℝ≥0) : Full → J := O t ∘ puncture
  let Y (t : ℝ≥0) : Full → (Fin N → ℝ) :=
    if 0 < t then Subtype.val ∘ X t else fun _ => x
  have hY0 : Y 0 = fun _ => x := by simp [Y]
  have hYpos (t : ℝ≥0) (ht : 0 < t) : Y t = Subtype.val ∘ X t := ite_eq_left ht
  have hObs : Measurable (observationIn z₀ id) :=
    measurable_observationIn (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet z₀ measurable_id
  have hOm (t : ℝ≥0) : Measurable (O t) := measurable_observe _ hObs z₀ t
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) := ((hOm t).comp measurable_puncture).stronglyMeasurable
  have hYm (t : ℝ≥0) : StronglyMeasurable (Y t) := by
    by_cases ht : 0 < t
    · rw [hYpos t ht]
      exact (measurable_subtype_coe.comp (hXm t).measurable).stronglyMeasurable
    · simp only [Y,ite_eq_right ht]
      exact stronglyMeasurable_const
  let F := Filtration.natural Y hYm
  have hYEval : ∀ᵐ ω ∂μ, ∀ t, Y t ω = ω t := by
    filter_upwards [hPath] with ω hω t
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with he | ht
    · subst t
      exact congrFun hY0 ω |>.trans hω.1.symm
    · have hO : X t ω = observationIn z₀ id (ω t) :=
        observe_pos _ _ (⟨t,ht⟩ : PositiveTime) (puncture ω)
      rw [hYpos t ht, Function.comp_apply,hO]
      exact observationIn_coe_of_mem z₀ id (ω t) ⟨(hω.2 t ht).2,(hω.2 t ht).1⟩
  have hYMarg (t : ℝ≥0) : μ.map (Y t) = Q.transition t x :=
    (Measure.map_congr (hYEval.mono fun _ h => h t)).trans (hMarg t)
  let P : Process Full N :=
    { law := μ
      probabilityLaw := hμ
      filtration := F
      path := Y
      adapted := Filtration.stronglyAdapted_natural hYm
      continuous := hYEval.mono fun ω h => by
        rw [show (fun t => Y t ω) = (ω : ℝ≥0 → Fin N → ℝ) from funext h]
        exact ω.continuous }
  refine ⟨P,?_,?_⟩
  · filter_upwards [hPath,hYEval] with ω hω hYω
    refine ⟨(hYω 0).trans hω.1,fun t ht => ?_⟩
    rw [show P.path t ω = ω t from hYω t]
    exact hω.2 t ht
  have hFzero : F 0 = ⊥ := by
    apply le_antisymm _ bot_le
    change (⨆ j ≤ (0 : ℝ≥0), MeasurableSpace.comap (Y j) inferInstance) ≤ ⊥
    apply iSup₂_le
    intro j hj
    have he : j = 0 := le_antisymm hj bot_le
    subst j
    rw [hY0,MeasurableSpace.comap_const]
  have hFEq (s : ℝ≥0) : F s = entranceHistorySpace X s := by
    have hComap (t : ℝ≥0) (ht : 0 < t) :
        MeasurableSpace.comap (Y t) (inferInstance : MeasurableSpace (Fin N → ℝ)) =
        MeasurableSpace.comap (X t) (inferInstance : MeasurableSpace J) := by
      rw [hYpos t ht, ← MeasurableSpace.comap_comp]
      rfl
    change (⨆ j ≤ s, MeasurableSpace.comap (Y j) inferInstance) = _
    unfold entranceHistorySpace observationSpace
    apply le_antisymm
    · apply iSup₂_le
      intro t ht
      rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with he | htp
      · subst t
        simp only [hY0,MeasurableSpace.comap_const,bot_le]
      · rw [hComap t htp]
        exact le_iSup (fun r : Ioc (0:ℝ≥0) s => MeasurableSpace.comap (X r.val) inferInstance) ⟨t,htp,ht⟩
    · apply iSup_le
      intro r
      rw [← hComap r.val r.property.1]
      exact le_iSup₂ (f := fun (j : ℝ≥0) (_ : j ≤ s) =>
        MeasurableSpace.comap (Y j) inferInstance) r.val r.property.2
  let η (t : ℝ≥0) := (Q.transition t x).map (observationIn z₀ id)
  have hXfdd : HasEntranceFiniteDimensionalLaws μ X η M := by
    intro e he
    have hOmAll : Measurable (fun ω : Pos => fun t => O (e+t) ω) :=
      Measurable.of_eval (fun t => hOm (e+t))
    have hID : IdentDistrib (fun ω : Full => fun t => X (e+t) ω)
        (fun ω : Pos => fun t => O (e+t) ω) μ (μ.map puncture) :=
      ⟨(hOmAll.comp measurable_puncture).aemeasurable,hOmAll.aemeasurable,
        (Measure.map_map hOmAll measurable_puncture).symm⟩
    exact hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hXm _).measurable)
      (fun t => hOm _) hID (hFDD e he)
  have hPast : HasEntranceHistoryMarkovProperty μ X M := by
    apply entranceHistoryMarkov_of_shifted_natural_markov μ X hXm M
    intro e he
    let : IsProbabilityMeasure (Q.transition e x) := Q.probability e x hx
    let : IsProbabilityMeasure (η e) :=
      (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
    exact hasNaturalMarkovProperty_of_markovFDD μ (η e) (entranceShiftTransitions M e)
      (fun u => X (e+u)) (fun u => hXm (e+u)) (hXfdd e he)
  intro s t D hD
  change (condExp (F s) μ (fun ω => D.indicator (fun _ => (1:ℝ)) (Y (s+t) ω))) =ᵐ[μ]
    (fun ω => (Q.transition t (Y s ω) D).toReal)
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with he | hs
  · subst s
    rw [hFzero,hY0,zero_add,condExp_bot]
    apply Eventually.of_forall
    intro ω
    change (∫ ω, D.indicator (fun _ => (1:ℝ)) (Y t ω) ∂μ) = (Q.transition t x D).toReal
    rw [← integral_map (hYm t).aemeasurable
      (measurable_const.indicator hD : Measurable (D.indicator (fun _ => (1:ℝ)))).aestronglyMeasurable,
      hYMarg t, integral_indicator_const (1:ℝ) hD, smul_eq_mul, mul_one]
    rfl
  let E : Set J := Subtype.val ⁻¹' D
  have hE : MeasurableSet E := measurable_subtype_coe hD
  let f : J → ℝ := E.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hE
  have hBound (z : J) : ‖f z‖ ≤ (1:ℝ) := by
    by_cases hz : z ∈ E <;> simp [f,hz]
  have hFuture : (fun ω => D.indicator (fun _ => (1:ℝ)) (Y (s+t) ω)) =
      fun ω => f (X (s+t) ω) := by
    rw [hYpos (s+t) (hs.trans_le (le_add_of_nonneg_right bot_le))]
    funext ω
    by_cases hm : (X (s+t) ω).val ∈ D <;> simp [f,E,hm]
  rw [hFEq s,hFuture]
  refine (hPast s (s+t) hs (le_add_of_nonneg_right bot_le) f hf 1 hBound).trans ?_
  apply Eventually.of_forall
  intro ω
  change (∫ j, E.indicator (fun _ => (1:ℝ)) j ∂M.kernel s (s+t) (X s ω)) =
    (Q.transition t (Y s ω) D).toReal
  rw [integral_indicator_const (1:ℝ) hE, smul_eq_mul, mul_one,hYpos s hs,Function.comp_apply,
    ← hMapped s t (X s ω), Measure.map_apply measurable_subtype_coe hD]
  rfl

#print axioms HasContinuousVandermondeEntranceAtZero.exists_markovProcess

end ExactSolIPS
