module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
import Mathlib.Tactic

/-! Physical lower readouts and genuine initial mixtures of continuous
reference laws. The Markov identities prove measurability of the selected
position measures, so no measurable SDE selection is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

/-- A genuine physical typed readout of an actual continuous reference gives
its lower continuous path law. Endpoint constructors supply that reference. -/
theorem exists_lowerContinuousReference_of_readout
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {I : Set ℝ} {n : ℕ}
    (hI : IsOpen I) (y₀ : interiorStrictChamber I n)
    (read : E → Fin n → ℝ) (hRead : Continuous read)
    (ν : Measure C(ℝ≥0,E)) [IsProbabilityMeasure ν]
    (Z : ℝ≥0 → C(ℝ≥0,E) → interiorStrictChamber I n)
    (_hZ : ∀ t, StronglyMeasurable (Z t))
    (hPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Z t f).val = read (f t))
    (μ₀ : Measure (interiorStrictChamber I n))
    (M : MarkovTransitionFamily (interiorStrictChamber I n))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z μ₀ M) :
    ∃ Q : Measure C(ℝ≥0,Fin n → ℝ), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (interiorStrictChamber I n : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t)) μ₀ M := by
  let p : C(ℝ≥0,E) → C(ℝ≥0,Fin n → ℝ) := fun f => ⟨read ∘ f,hRead.comp f.continuous⟩
  have hp : Measurable p := ContinuousMap.measurable_iff_eval.mpr fun t =>
    hRead.measurable.comp (ContinuousMap.measurable_eval t)
  let Q := ν.map p
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let Obs (t : ℝ≥0) (f : C(ℝ≥0,Fin n → ℝ)) := observationIn y₀ id (f t)
  have hObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber hI n).measurableSet y₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)
  have hEq (t : ℝ≥0) : Z t =ᵐ[ν] Obs t ∘ p := by
    filter_upwards [hPhysical] with f hf
    have hm : (p f) t ∈ (interiorStrictChamber I n : Set _) := by
      change read (f t) ∈ (interiorStrictChamber I n : Set _)
      exact hf t ▸ (Z t f).property
    exact Subtype.ext ((hf t).trans (observationIn_coe_of_mem y₀ id _ hm).symm)
  have hOP : Measurable (fun f : C(ℝ≥0,Fin n → ℝ) => fun t => Obs t f) := Measurable.of_eval hObs
  have hLaw : IdentDistrib (fun f : C(ℝ≥0,Fin n → ℝ) => fun t => Obs t f)
      (fun f : C(ℝ≥0,E) => fun t => Obs t (p f)) Q ν :=
    ⟨hOP.aemeasurable,(hOP.comp hp).aemeasurable,Measure.map_map hOP hp⟩
  refine ⟨Q,inferInstance,?_,hasMarkovFiniteDimensionalLaws_of_identDistrib
    hObs (fun t => (hObs t).comp hp) hLaw (hFDD.congr_observations hEq)⟩
  have hm := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
    (isOpen_interiorStrictChamber hI n).isLocallyClosed
  apply (ae_map_iff hp.aemeasurable hm).mpr
  filter_upwards [hPhysical] with f hf t
  change read (f t) ∈ (interiorStrictChamber I n : Set _)
  exact hf t ▸ (Z t f).property

/-- Actual fixed-label lower reference laws are measurably mixed using their
initial-state kernel and common Markov laws, preserving all-time survival. -/
theorem exists_lowerContinuousReference_initialMixture
    {A : Type*} [MeasurableSpace A] {I : Set ℝ} {n : ℕ}
    (hI : IsOpen I) (y₀ : interiorStrictChamber I n)
    (ν : A → Measure C(ℝ≥0,Fin n → ℝ)) [∀ a, IsProbabilityMeasure (ν a)]
    (Λ : Kernel A (interiorStrictChamber I n))
    (M : MarkovTransitionFamily (interiorStrictChamber I n))
    (hSurv : ∀ a, ∀ᵐ f ∂ν a, ∀ t : ℝ≥0, f t ∈ (interiorStrictChamber I n : Set _))
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a)
      (fun t f => observationIn y₀ id (f t)) (Λ a) M)
    (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ Q : Measure C(ℝ≥0,Fin n → ℝ), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (interiorStrictChamber I n : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t)) (Λ ∘ₘ μ) M := by
  have hOpen := isOpen_interiorStrictChamber hI n
  obtain ⟨C,hC,hEq⟩ := exists_continuousPathKernel_of_initialKernel hOpen.measurableSet y₀ ν Λ M
    (fun a t => (hSurv a).mono fun f hf => hf t) hFDD
  let : IsMarkovKernel C := hC
  let Q := C ∘ₘ μ
  have hm := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed
  have hSurvC (a : A) : ∀ᵐ f ∂C a, ∀ t : ℝ≥0, f t ∈ (interiorStrictChamber I n : Set _) := by
    rw [hEq a]
    exact hSurv a
  have hFDDC (a : A) : HasMarkovFiniteDimensionalLaws (C a)
      (fun t f => observationIn y₀ id (f t)) (Λ a) M := by
    rw [hEq a]
    exact hFDD a
  have hObs (t : ℝ≥0) : Measurable (fun f : C(ℝ≥0,Fin n → ℝ) => observationIn y₀ id (f t)) :=
    (measurable_observationIn hOpen.measurableSet y₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  exact ⟨Q,inferInstance,Measure.ae_comp_of_ae_ae hm (Eventually.of_forall hSurvC),
    hasMarkovFiniteDimensionalLaws_initialMixture μ C Λ _ hObs M (Eventually.of_forall hFDDC)⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
