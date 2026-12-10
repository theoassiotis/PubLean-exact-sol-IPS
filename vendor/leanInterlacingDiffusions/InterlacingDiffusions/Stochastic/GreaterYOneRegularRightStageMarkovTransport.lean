module

public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! Actual Markov finite-dimensional laws under Borel state conjugation and
pushforward of the original probability space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions
open Stochastic ScalarStartLaw

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Conjugate the actual transition family by a measurable isomorphism. -/
def MarkovTransitionFamily.transport (M : MarkovTransitionFamily B) (e : A ≃ᵐ B) :
    MarkovTransitionFamily A where
  kernel := fun s t => transportKernelBetween e e (M.kernel s t)
  markov := fun s t => transportKernelBetween_isMarkov e e (M.kernel s t)
  identity := fun s => by
    rw [M.identity]
    simpa only [transportKernelBetween,transportKernel] using transportKernel_id e
  composition := by
    intro s t u hst htu
    rw [← transportKernelBetween_comp,M.composition s t u hst htu]

theorem MarkovTransitionFamily.transport_projection (M : MarkovTransitionFamily B) (e : A ≃ᵐ B)
    (s t : ℝ≥0) :
    Kernel.deterministic e.symm e.symm.measurable ∘ₖ M.kernel s t =
      (M.transport e).kernel s t ∘ₖ Kernel.deterministic e.symm e.symm.measurable := by
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
  ext1 z
  simp only [Kernel.map_apply _ e.symm.measurable,Kernel.comap_apply,
    MarkovTransitionFamily.transport,transportKernelBetween_apply,MeasurableEquiv.apply_symm_apply]

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [TopologicalSpace B] [MetrizableSpace B] [BorelSpace B] [SecondCountableTopology B]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Actual latent-state FDD conjugate to the pushed initial law. The natural
Markov property and the finite-history laws are proved, not assumed. -/
theorem HasMarkovFiniteDimensionalLaws.transport
    {Z : ℝ≥0 → Ω → B} {ν : Measure B} {M : MarkovTransitionFamily B}
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν M)
    (hZ : ∀ t, StronglyMeasurable (Z t)) (e : A ≃ᵐ B) :
    HasMarkovFiniteDimensionalLaws μ (fun t ω => e.symm (Z t ω)) (ν.map e.symm) (M.transport e) := by
  letI : IsProbabilityMeasure ν := by
    rw [← hFDD.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hZ 0).measurable.aemeasurable).2 inferInstance
  have hY (t : ℝ≥0) : StronglyMeasurable (e.symm ∘ Z t) :=
    (e.symm.measurable.comp (hZ t).measurable).stronglyMeasurable
  have hLaw := HasNaturalMarkovProperty.project μ Z hZ M
    (hasNaturalMarkovProperty_of_markovFDD μ ν M Z hZ hFDD)
    e.symm e.symm.measurable hY (M.transport e)
    (fun s t _ => M.transport_projection e s t)
  have hInit : μ.map (e.symm ∘ Z 0) = ν.map e.symm := by
    rw [← Measure.map_map e.symm.measurable (hZ 0).measurable,hFDD.initial]
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ (M.transport e)
    (Filtration.natural (fun t => e.symm ∘ Z t) hY) (fun t => e.symm ∘ Z t)
    (fun t => (Filtration.stronglyAdapted_natural hY t).measurable) hInit
  intro s t hst S hS
  exact natural_markov_future_law μ (M.transport e) _ hY hLaw s t hst S hS

/-- A pointwise observation identity transports the full chronological laws
onto the actual pushforward probability space. -/
theorem HasMarkovFiniteDimensionalLaws.map_base
    {Ω' : Type*} [MeasurableSpace Ω'] (T : Ω → Ω') (hT : Measurable T)
    {Z : ℝ≥0 → Ω → A} {W : ℝ≥0 → Ω' → A} {ν : Measure A} {M : MarkovTransitionFamily A}
    (hZ : ∀ t, Measurable (Z t)) (hW : ∀ t, Measurable (W t))
    (hComm : ∀ t ω, W t (T ω) = Z t ω)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν M) :
    HasMarkovFiniteDimensionalLaws (μ.map T) W ν M := by
  have hHistory : Measurable (fun ω' t => W t ω') := Measurable.of_eval hW
  have hIdent : IdentDistrib (fun ω' t => W t ω') (fun ω t => Z t ω) (μ.map T) μ := by
    refine ⟨hHistory.aemeasurable,(Measurable.of_eval hZ).aemeasurable,?_⟩
    rw [Measure.map_map hHistory hT]
    congr 1
    funext ω t
    exact hComm t ω
  exact hasMarkovFiniteDimensionalLaws_of_identDistrib hW hZ hIdent hFDD

/-- Fallback observations commute exactly with a spatial isomorphism,
including points outside the live carriers. -/
theorem observationIn_equiv {S : Set A} {T : Set B}
    (e : A ≃ᵐ B) (eS : S ≃ᵐ T) (hVal : ∀ z : S, (eS z).val = e z.val)
    (z₀ : S) (v : A) :
    ContinuousPathHorizon.observationIn (eS z₀) id (e v) =
      eS (ContinuousPathHorizon.observationIn z₀ id v) := by
  classical
  have hm : e v ∈ T ↔ v ∈ S := by
    constructor
    · intro hv
      let z := eS.symm ⟨e v,hv⟩
      have hz : e z.val = e v := (hVal z).symm.trans
        (congrArg Subtype.val (eS.apply_symm_apply ⟨e v,hv⟩))
      exact e.injective hz ▸ z.property
    · intro hv
      have hp := (eS ⟨v,hv⟩).property
      rwa [hVal ⟨v,hv⟩] at hp
  by_cases hv : v ∈ S
  · apply Subtype.ext
    rw [ContinuousPathHorizon.observationIn_coe_of_mem (eS z₀) id (e v) (hm.mpr hv),hVal,
      ContinuousPathHorizon.observationIn_coe_of_mem z₀ id v hv]
    rfl
  · simp only [ContinuousPathHorizon.observationIn,id_eq,hv,hm.not.mpr hv,dite_false]

end InterlacingDiffusions
