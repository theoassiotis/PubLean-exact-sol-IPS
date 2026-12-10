module

public import InterlacingDiffusions.Stochastic.PositiveTimeMarkovPathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! Mix actual strict-start position laws by a consistent entrance family
and put all their positive-time restarts on one continuous probability space. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon ScalarStartLaw

section Observe
variable {E A : Type*} [TopologicalSpace E]

/-- A typed observation on positive times, with a specified fallback
at time zero solely to index the positive-time finite-law statement. -/
def observe (obs : E → A) (z₀ : A) (t : ℝ≥0) (p : C(PositiveTime,E)) : A :=
  if ht : 0 < t then obs (p ⟨t,ht⟩) else z₀

@[simp] theorem observe_pos (obs : E → A) (z₀ : A) (t : PositiveTime) (p : C(PositiveTime,E)) :
    observe obs z₀ t.val p = obs (p t) := dite_eq_left t.property

end Observe

variable {E A : Type*}
  [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace A]

omit [SecondCountableTopology E] in
@[fun_prop] theorem measurable_observe (obs : E → A) (hm : Measurable obs) (z₀ : A) (t : ℝ≥0) :
    Measurable (observe obs z₀ t) := by
  by_cases ht : 0 < t
  · rw [show observe obs z₀ t = obs ∘ (fun p => p (⟨t,ht⟩ : PositiveTime)) from
      funext fun _ => dite_eq_left ht]
    exact hm.comp (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
  · rw [show observe obs z₀ t = fun _ => z₀ from funext fun _ => dite_eq_right ht]
    exact measurable_const

/-- The finite laws of all normalized elapsed tails are the entrance
finite laws on the original continuous open-time sample space. -/
theorem hasEntranceFiniteDimensionalLaws_of_restrict
    (ν : Measure C(PositiveTime,E)) (η : ℝ≥0 → Measure A) (M : MarkovTransitionFamily A)
    (obs : E → A) (hm : Measurable obs) (z₀ : A)
    (hFDD : ∀ t : PositiveTime, HasMarkovFiniteDimensionalLaws (ν.map (restrict t))
      (fun r p => obs (p r)) (η t.val) (entranceShiftTransitions M t.val)) :
    HasEntranceFiniteDimensionalLaws ν (observe obs z₀) η M := by
  intro t ht
  let T := restrict (E := E) ⟨t,ht⟩
  let W (q : C(ℝ≥0,E)) (r : ℝ≥0) := obs (q r)
  have hW (r : ℝ≥0) : Measurable (fun q => W q r) := hm.comp (ContinuousMap.measurable_eval r)
  have hW' : Measurable W := Measurable.of_eval hW
  have hT : Measurable T := measurable_restrict _
  have hObs : (fun p r => observe obs z₀ (t+r) p) = W ∘ T := by
    funext p r
    have hp : 0 < t+r := ht.trans_le (show t ≤ t+r from le_self_add)
    simp only [observe,dite_eq_left hp,Function.comp_apply,W,T,restrict_apply]
  apply hasMarkovFiniteDimensionalLaws_of_identDistrib
      (fun r => measurable_observe obs hm z₀ (t+r)) hW
  · rw [hObs]
    exact ⟨(hW'.comp hT).aemeasurable,hW'.aemeasurable,(Measure.map_map hW' hT).symm⟩
  · exact hFDD ⟨t,ht⟩

variable [CompleteSpace E]

set_option maxHeartbeats 1700000 in
/-- Continuous position restart laws with consistent Markov finite laws
assemble into a single probability on continuous positive-time paths. -/
theorem exists_entrance_of_continuous_positionRestarts
    {S : Set E} (hS : MeasurableSet S) (z₀ : S) (M : MarkovTransitionFamily S)
    (η : ℝ≥0 → Measure S) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ η s = η t)
    (μ : ℝ≥0 → Measure C(ℝ≥0,E))
    (hProb : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hPhysical : ∀ t > 0, ∀ᵐ p ∂μ t, ∀ r : ℝ≥0, p r ∈ S)
    (hShiftFDD : ∀ t > 0, HasMarkovFiniteDimensionalLaws (μ t)
      (fun r p => observationIn z₀ id (p r)) (η t) (entranceShiftTransitions M t))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S) ∧
      (∀ t : PositiveTime, ν.map (restrict t) = μ t.val) ∧
      HasEntranceFiniteDimensionalLaws ν (observe (observationIn z₀ id) z₀) η M := by
  let : Nonempty E := ⟨z₀.val⟩
  let obs := observationIn z₀ id
  have hObs : Measurable obs := measurable_observationIn hS z₀ measurable_id
  let (n : ℕ) : IsProbabilityMeasure (μ (a n)) := hProb _ (hPos n)
  have hReadout (n : ℕ) (t : ℝ≥0) :
      (fun p : C(ℝ≥0,E) => (obs (p t)).val) =ᵐ[μ (a n)] fun p => p t :=
    (hPhysical (a n) (hPos n)).mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t)
  obtain ⟨ν,hν,hTail,hLaw⟩ := exists_continuous_positive_time_entrance obs hObs M η hη hCons
    a hAnti hPos (fun n => μ (a n)) (fun n => hShiftFDD _ (hPos n)) hLim
    Subtype.val measurable_subtype_coe hReadout
  have hPhys : ∀ᵐ p ∂ν, ∀ n, ∀ r, restrict ⟨a n,hPos n⟩ p r ∈ S := by
    apply ae_all_iff.mpr
    intro n
    exact ae_of_ae_map (measurable_restrict _).aemeasurable (hTail n ▸ hPhysical (a n) (hPos n))
  have hPhysFull : ∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S := hPhys.mono fun p hp t => by
    obtain ⟨n,hn⟩ := exists_restart_lt a hLim t
    have he : restrict ⟨a n,hPos n⟩ p (t.val-a n) = p t := by
      apply congrArg p
      exact Subtype.ext (add_tsub_cancel_of_le hn.le)
    exact he ▸ hp n (t.val-a n)
  refine ⟨ν,hν,hPhysFull,?_,hasEntranceFiniteDimensionalLaws_of_restrict ν η M obs hObs z₀ hLaw⟩
  · intro t
    let : IsProbabilityMeasure ν := hν
    let : IsProbabilityMeasure (ν.map (restrict t)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrict _).aemeasurable).2 hν
    let : IsProbabilityMeasure (μ t.val) := hProb _ t.property
    have hz (r : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => obs (p r)) :=
      hObs.comp (ContinuousMap.measurable_eval r)
    have h1 (r : ℝ≥0) : (fun p : C(ℝ≥0,E) => (obs (p r)).val) =ᵐ[ν.map (restrict t)] fun p => p r := by
      apply (ae_map_iff (measurable_restrict _).aemeasurable
        (measurableSet_eq_fun (measurable_subtype_coe.comp (hz r)) (ContinuousMap.measurable_eval r))).2
      filter_upwards [hPhysFull] with p hp
      let v : PositiveTime := ⟨t.val+r,t.property.trans_le (show t.val ≤ t.val+r from le_self_add)⟩
      exact observationIn_coe_of_mem z₀ id _ (hp v)
    exact ContinuousPathHorizon.measure_eq_of_common_markovFDD_readout
      (ν.map (restrict t)) (μ t.val) (fun r p => obs (p r)) (fun r p => obs (p r)) hz hz
      Subtype.val measurable_subtype_coe h1
      (fun r => (hPhysical t.val t.property).mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp r))
      (η t.val) (entranceShiftTransitions M t.val) (hLaw t) (hShiftFDD t.val t.property)

set_option maxHeartbeats 1700000 in
/-- Mix the continuous position laws by their actual initial-state kernel.
The path kernel may be indexed by just one of the initial marginals. -/
theorem exists_entrance_of_mixed_continuous_positionKernel
    {Xi : Type*} [MeasurableSpace Xi]
    {S : Set E} (hS : IsLocallyClosed S) (z₀ : S)
    (P : Kernel Xi C(ℝ≥0,E)) [IsMarkovKernel P]
    (Λ : Kernel Xi S) [IsSFiniteKernel Λ] (M : MarkovTransitionFamily S)
    (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hP : ∀ x : Xi, (∀ᵐ f ∂P x, ∀ t : ℝ≥0, f t ∈ S) ∧
      HasMarkovFiniteDimensionalLaws (P x) (fun r p => observationIn z₀ id (p r)) (Λ x) M)
    (ξ : ℝ≥0 → Measure Xi) (hξ : ∀ t > 0, IsProbabilityMeasure (ξ t))
    (hη : ∀ t > 0, IsProbabilityMeasure (Λ ∘ₘ ξ t))
    (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ (Λ ∘ₘ ξ s) = Λ ∘ₘ ξ t)
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S) ∧
      (∀ t : PositiveTime, ν.map (restrict t) = P ∘ₘ ξ t.val) ∧
      HasEntranceFiniteDimensionalLaws ν (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ξ t) M := by
  have hSm : MeasurableSet S := by
    obtain ⟨U,V,hU,hV,rfl⟩ := hS
    exact hU.measurableSet.inter hV.measurableSet
  let μ (t : ℝ≥0) := P ∘ₘ ξ t
  have hProb (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (μ t) := by
    let : IsProbabilityMeasure (ξ t) := hξ t ht
    exact inferInstanceAs (IsProbabilityMeasure (P ∘ₘ ξ t))
  have hPhysical (t : ℝ≥0) : ∀ᵐ p ∂μ t, ∀ r : ℝ≥0, p r ∈ S := by
    rw [ae_iff]
    change ((ξ t).bind P) {p : C(ℝ≥0,E) | ∀ r : ℝ≥0, p r ∈ S}ᶜ = 0
    rw [Measure.bind_apply (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS).compl
      P.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ae_iff.mp (hP z).1)
  have hShiftFDD (t : ℝ≥0) (_ : 0 < t) :
      HasMarkovFiniteDimensionalLaws (μ t) (fun r p => observationIn z₀ id (p r)) (Λ ∘ₘ ξ t)
        (entranceShiftTransitions M t) := by
    rw [hShift]
    exact hasMarkovFiniteDimensionalLaws_initialMixture (ξ t) P Λ _
      (fun r => (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval r)) M
      (Eventually.of_forall fun x => (hP x).2)
  exact exists_entrance_of_continuous_positionRestarts hSm z₀ M (fun t => Λ ∘ₘ ξ t) hη hCons
    μ hProb (fun t _ => hPhysical t) hShiftFDD a hAnti hPos hLim

set_option maxHeartbeats 1700000 in
/-- A Borel continuous position kernel with its actual start laws gives a
positive-time entrance process. Its literal geometric carrier is preserved
simultaneously at every positive time. -/
theorem exists_entrance_of_continuous_positionKernel
    {S : Set E} (hS : IsLocallyClosed S) (z₀ : S)
    (P : Kernel S C(ℝ≥0,E)) [IsMarkovKernel P]
    (M : MarkovTransitionFamily S)
    (hShift : ∀ t, entranceShiftTransitions M t = M)
    (hP : ∀ z : S, (∀ᵐ f ∂P z, ∀ t : ℝ≥0, f t ∈ S) ∧
      HasMarkovFiniteDimensionalLaws (P z) (fun r p => observationIn z₀ id (p r))
        (Measure.dirac z) M)
    (η : ℝ≥0 → Measure S) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ η s = η t)
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S) ∧
      (∀ t : PositiveTime, ν.map (restrict t) = P ∘ₘ η t.val) ∧
      HasEntranceFiniteDimensionalLaws ν (observe (observationIn z₀ id) z₀) η M := by
  let : Nonempty E := ⟨z₀.val⟩
  have hSm : MeasurableSet S := by
    obtain ⟨U,V,hU,hV,rfl⟩ := hS
    exact hU.measurableSet.inter hV.measurableSet
  let obs := observationIn z₀ id
  have hObs : Measurable obs := measurable_observationIn hSm z₀ measurable_id
  let μ (t : ℝ≥0) := P ∘ₘ η t
  have hProb (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (μ t) := by
    let : IsProbabilityMeasure (η t) := hη t ht
    exact inferInstanceAs (IsProbabilityMeasure (P ∘ₘ η t))
  have hPhysical (t : ℝ≥0) : ∀ᵐ p ∂μ t, ∀ r : ℝ≥0, p r ∈ S := by
    rw [ae_iff]
    change ((η t).bind P) {p : C(ℝ≥0,E) | ∀ r : ℝ≥0, p r ∈ S}ᶜ = 0
    rw [Measure.bind_apply (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS).compl
      P.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ae_iff.mp (hP z).1)
  have hFDD (t : ℝ≥0) : HasMarkovFiniteDimensionalLaws (μ t) (fun r p => obs (p r)) (η t) M := by
    have h := continuousPath_mixture_markovFDD hSm z₀ P id measurable_id M
      P.measurable (fun z => (hP z).2) (η t)
    rwa [Measure.map_id] at h
  have hShiftFDD (t : ℝ≥0) :
      HasMarkovFiniteDimensionalLaws (μ t) (fun r p => obs (p r)) (η t)
        (entranceShiftTransitions M t) := by
    rw [hShift]
    exact hFDD t
  exact exists_entrance_of_continuous_positionRestarts hSm z₀ M η hη hCons μ hProb
    (fun t _ => hPhysical t) (fun t _ => hShiftFDD t) a hAnti hPos hLim

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
