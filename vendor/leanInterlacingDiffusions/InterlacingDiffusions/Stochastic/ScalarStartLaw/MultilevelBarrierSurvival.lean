module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierPathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobAmbient
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
import Mathlib.Tactic

/-! Continuous lower reference laws obtained by projecting actual paired
position laws. Endpoint-specific constructors discharge the pair-law input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

/-- Project an actual continuous pair law to a continuous, all-time surviving
lower law with its genuine chronological Markov transitions. This lemma does
not assert existence of the pair law; the endpoint adapters construct it. -/
theorem exists_lowerContinuousReference_of_pairLaw
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E}
    (hS : MeasurableSet S) (z₀ : S)
    {I : Set ℝ} {n : ℕ} (hI : IsOpen I) (y₀ : interiorStrictChamber I n)
    (read : E → Fin n → ℝ) (hRead : Continuous read)
    (φ : S → interiorStrictChamber I n) (hφ : Measurable φ)
    (hReadφ : ∀ z : S, (φ z).val = read z.val)
    (ν : Measure C(ℝ≥0,E)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ S)
    (μ₀ : Measure S) (J : MarkovTransitionFamily S)
    (hJoint : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ id (f t)) μ₀ J)
    (M : MarkovTransitionFamily (interiorStrictChamber I n))
    (hProjection : ∀ s t, s ≤ t →
      Kernel.deterministic φ hφ ∘ₖ J.kernel s t =
        M.kernel s t ∘ₖ Kernel.deterministic φ hφ) :
    ∃ Q : Measure C(ℝ≥0,Fin n → ℝ), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (interiorStrictChamber I n : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t))
        (μ₀.map φ) M := by
  let Obs (t : ℝ≥0) (f : C(ℝ≥0,E)) := observationIn z₀ id (f t)
  have hObs (t : ℝ≥0) : StronglyMeasurable (Obs t) :=
    ((measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  let Low (t : ℝ≥0) := φ ∘ Obs t
  have hLow (t : ℝ≥0) : StronglyMeasurable (Low t) :=
    (hφ.comp (hObs t).measurable).stronglyMeasurable
  let _ : IsProbabilityMeasure μ₀ := by
    rw [← hJoint.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hObs 0).measurable.aemeasurable).mpr inferInstance
  have hNatural := hasNaturalMarkovProperty_of_markovFDD ν μ₀ J Obs hObs hJoint
  have hLower := hNatural.project ν Obs hObs J φ hφ hLow M hProjection
  have hFDD := markovFDD_of_natural_markov ν Low hLow M hLower
  have hInitial : ν.map (Low 0) = μ₀.map φ := by
    rw [show Low 0 = φ ∘ Obs 0 from rfl,← Measure.map_map hφ (hObs 0).measurable,hJoint.initial]
  rw [hInitial] at hFDD
  let p : C(ℝ≥0,E) → C(ℝ≥0,Fin n → ℝ) := fun f => ⟨read ∘ f,hRead.comp f.continuous⟩
  have hp : Measurable p := ContinuousMap.measurable_iff_eval.mpr fun t =>
    hRead.measurable.comp (ContinuousMap.measurable_eval t)
  let Q := ν.map p
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let Yobs (t : ℝ≥0) (f : C(ℝ≥0,Fin n → ℝ)) := observationIn y₀ id (f t)
  have hYobs (t : ℝ≥0) : Measurable (Yobs t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber hI n).measurableSet y₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)
  have hEq : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (Low t f).val = (p f) t := by
    filter_upwards [hLive] with f hf t
    exact (hReadφ (Obs t f)).trans
      (congrArg read (observationIn_coe_of_mem z₀ id (f t) (hf t)))
  have hCong (t : ℝ≥0) : Low t =ᵐ[ν] Yobs t ∘ p := by
    filter_upwards [hEq] with f hf
    have hm : (p f) t ∈ (interiorStrictChamber I n : Set _) := hf t ▸ (Low t f).property
    exact Subtype.ext ((hf t).trans (observationIn_coe_of_mem y₀ id _ hm).symm)
  have hYP : Measurable (fun f : C(ℝ≥0,Fin n → ℝ) => fun t => Yobs t f) :=
    Measurable.of_eval hYobs
  have hLaw : IdentDistrib (fun f : C(ℝ≥0,Fin n → ℝ) => fun t => Yobs t f)
      (fun f : C(ℝ≥0,E) => fun t => Yobs t (p f)) Q ν :=
    ⟨hYP.aemeasurable,(hYP.comp hp).aemeasurable,Measure.map_map hYP hp⟩
  refine ⟨Q,inferInstance,?_,hasMarkovFiniteDimensionalLaws_of_identDistrib
    hYobs (fun t => (hYobs t).comp hp) hLaw (hFDD.congr_observations hCong)⟩
  have hm := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
    (isOpen_interiorStrictChamber hI n).isLocallyClosed
  apply (ae_map_iff hp.aemeasurable hm).mpr
  filter_upwards [hEq] with f hf t
  exact hf t ▸ (Low t f).property

/-- Compatibility transfers all-time survival once an actual paired
reference law and its projected transitions have been constructed. The
supplied physical row is assumed interior only at each deterministic time. -/
theorem ae_barrier_interior_of_pairReference
    {E Ω : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {S : Set E}
    (hS : MeasurableSet S) (z₀ : S)
    {I : Set ℝ} {n : ℕ} (hI : IsOpen I) (y₀ : interiorStrictChamber I n)
    (read : E → Fin n → ℝ) (hRead : Continuous read)
    (φ : S → interiorStrictChamber I n) (hφ : Measurable φ)
    (hReadφ : ∀ z : S, (φ z).val = read z.val)
    (ν : Measure C(ℝ≥0,E)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ S)
    (μ₀ : Measure S) (J : MarkovTransitionFamily S)
    (hJoint : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ id (f t)) μ₀ J)
    (M : MarkovTransitionFamily (interiorStrictChamber I n))
    (hProjection : ∀ s t, s ≤ t →
      Kernel.deterministic φ hφ ∘ₖ J.kernel s t =
        M.kernel s t ∘ₖ Kernel.deterministic φ hφ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → C(ℝ≥0,Fin n → ℝ)) (hF : Measurable F)
    (X : ℝ≥0 → Ω → interiorStrictChamber I n)
    (hPhysical : ∀ t, Subtype.val ∘ X t =ᵐ[μ] fun ω => F ω t)
    (hActual : HasMarkovFiniteDimensionalLaws μ X (μ₀.map φ) M) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, F ω t ∈ (interiorStrictChamber I n : Set _) := by
  obtain ⟨Q,hQ,hSurv,hRef⟩ := exists_lowerContinuousReference_of_pairLaw hS z₀ hI y₀
    read hRead φ hφ hReadφ ν hLive μ₀ J hJoint M hProjection
  let : IsProbabilityMeasure Q := hQ
  exact ae_barrier_interior_of_compatible_markov_laws hI μ F hF Q y₀ X hPhysical
    (μ₀.map φ) M hActual hRef hSurv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
