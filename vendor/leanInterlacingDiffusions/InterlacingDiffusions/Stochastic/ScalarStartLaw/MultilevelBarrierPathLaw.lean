module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The compatible row transitions in (34) identify the physical
continuous path law of every row that serves as a barrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

/-- Equality of genuine Markov finite-dimensional laws on the chamber
transfers simultaneous interior and noncollision from a compatible
continuous lower reference to the actual physical barrier. The actual
row is only compared with the typed chamber at deterministic times. -/
theorem ae_barrier_interior_of_compatible_markov_laws
    {Ω : Type*} [MeasurableSpace Ω] {I : Set ℝ} {n : ℕ} (hI : IsOpen I)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → C(ℝ≥0,Fin n → ℝ)) (hF : Measurable F)
    (Q : Measure C(ℝ≥0,Fin n → ℝ)) [IsProbabilityMeasure Q]
    (x₀ : interiorStrictChamber I n)
    (X : ℝ≥0 → Ω → interiorStrictChamber I n)
    (hPhysical : ∀ t, Subtype.val ∘ X t =ᵐ[μ] fun ω => F ω t)
    (ν : Measure (interiorStrictChamber I n))
    (M : MarkovTransitionFamily (interiorStrictChamber I n))
    (hActual : HasMarkovFiniteDimensionalLaws μ X ν M)
    (hReference : HasMarkovFiniteDimensionalLaws Q
      (fun t f => observationIn x₀ id (f t)) ν M)
    (hSurvival : ∀ᵐ f ∂Q, ∀ t, f t ∈ (interiorStrictChamber I n : Set _)) :
    ∀ᵐ ω ∂μ, ∀ t, F ω t ∈ (interiorStrictChamber I n : Set _) := by
  let E := C(ℝ≥0,Fin n → ℝ)
  let Obs (t : ℝ≥0) (f : E) := observationIn x₀ id (f t)
  have hOpen : IsOpen (interiorStrictChamber I n : Set (Fin n → ℝ)) :=
    isOpen_interiorStrictChamber hI n
  have hObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn hOpen.measurableSet x₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hAt (t : ℝ≥0) : X t =ᵐ[μ] Obs t ∘ F := by
    filter_upwards [hPhysical t] with ω he
    have hm : F ω t ∈ (interiorStrictChamber I n : Set _) := he ▸ (X t ω).property
    exact Subtype.ext (he.trans (observationIn_coe_of_mem x₀ id _ hm).symm)
  have hFV (t : ℝ≥0) : (fun f : E => (Obs t f).val) =ᵐ[μ.map F] fun f => f t := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
      (measurable_subtype_coe.comp (hObs t)) (ContinuousMap.measurable_eval t))).mpr
    filter_upwards [hAt t,hPhysical t] with ω he hv
    exact (congrArg Subtype.val he).symm.trans hv
  have hQV (t : ℝ≥0) : (fun f : E => (Obs t f).val) =ᵐ[Q] fun f => f t :=
    hSurvival.mono fun f hf => observationIn_coe_of_mem x₀ id _ (hf t)
  have hObsF : Measurable (fun f : E => fun t => Obs t f) := Measurable.of_eval hObs
  have hLaw : IdentDistrib (fun f : E => fun t => Obs t f)
      (fun ω => fun t => Obs t (F ω)) (μ.map F) μ :=
    ⟨hObsF.aemeasurable,(hObsF.comp hF).aemeasurable,Measure.map_map hObsF hF⟩
  have hPush : HasMarkovFiniteDimensionalLaws (μ.map F) Obs ν M :=
    hasMarkovFiniteDimensionalLaws_of_identDistrib hObs (fun t => (hObs t).comp hF)
      hLaw (hActual.congr_observations hAt)
  have hEq : μ.map F = Q := measure_eq_of_common_markovFDD_readout
    (μ.map F) Q Obs Obs hObs hObs Subtype.val measurable_subtype_coe hFV hQV ν M hPush hReference
  have hm := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed
  exact (ae_map_iff hF.aemeasurable hm).mp (hEq.symm ▸ hSurvival)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
