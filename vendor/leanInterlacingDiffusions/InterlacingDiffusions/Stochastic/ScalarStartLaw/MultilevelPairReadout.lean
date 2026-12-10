module

public import InterlacingDiffusions.Kernel.HistoryConditionalLaw
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobAmbient

/-! Readout of a normalized two-level law with an arbitrary top marginal. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- An identified two-level transition family with the Gibbs initial
law gives both the upper row Markov law and the lower row posterior
given every upper observation through the present time. -/
theorem linked_rows_markov_and_history_posterior
    {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (upper : B → A) (hUpper : Measurable upper) (lower : B → E) (hLower : Measurable lower)
    (hSupport : ∀ a, ∀ᵐ b ∂Λ a, upper b = a)
    (hIntertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hX : ∀ t, StronglyMeasurable (upper ∘ Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q) :
    μ.map (upper ∘ Z 0) = ν ∧
      HasNaturalMarkovProperty μ (fun t => upper ∘ Z t) hX P ∧
      ∀ t, HasCondDistrib (lower ∘ Z t) (fun ω (s : Iic t) => upper (Z s.val ω))
        ((Λ.map lower).comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  obtain ⟨hInitial,hMarkov⟩ := markovFunctions_process μ ν P Q Λ upper hUpper hSupport
    hIntertwine Z hZ hX hFDD
  refine ⟨hInitial,hMarkov,?_⟩
  intro t
  have : IsMarkovKernel (Λ.map lower) := Kernel.IsMarkovKernel.map Λ hLower
  apply hasCondDistrib_of_natural_posterior μ (fun t => upper ∘ Z t) hX t
    (lower ∘ Z t) (hLower.comp (hZ t)) (Λ.map lower)
  intro f hf C hBound
  have hp := ambient_fibre_posterior_of_ae_observation μ ν (fun t => upper ∘ Z t) hX
    Z hZ upper hUpper id measurable_id id measurable_id (fun _ => rfl)
    (fun _ => EventuallyEq.rfl) P Q Λ hSupport hIntertwine hFDD
    t (f ∘ lower) (hf.comp hLower) C (fun b => hBound (lower b))
  filter_upwards [hp] with ω he
  rw [Kernel.map_apply _ hLower, integral_map hLower.aemeasurable hf.aestronglyMeasurable]
  exact he

/-- Read out the same conclusions for the actual row processes. The
typed row observations may be identified only at each deterministic
time. The posterior is still on the actual observation history. -/
theorem linked_actual_rows_markov_and_history_posterior
    {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (upper : B → A) (hUpper : Measurable upper) (lower : B → E) (hLower : Measurable lower)
    (hSupport : ∀ a, ∀ᵐ b ∂Λ a, upper b = a)
    (hIntertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (Y : ℝ≥0 → Ω → E) (hY : ∀ t, Measurable (Y t))
    (hXEq : ∀ t, upper ∘ Z t =ᵐ[μ] X t)
    (hYEq : ∀ t, lower ∘ Z t =ᵐ[μ] Y t)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q) :
    μ.map (X 0) = ν ∧
      HasNaturalMarkovProperty μ X hX P ∧
      ∀ t, HasCondDistrib (Y t) (fun ω (s : Iic t) => X s.val ω)
        ((Λ.map lower).comap (fun p : Iic t → A => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  have hZX (t : ℝ≥0) : StronglyMeasurable (upper ∘ Z t) :=
    (hUpper.comp (hZ t)).stronglyMeasurable
  obtain ⟨h₀,hM⟩ := markovFunctions_process μ ν P Q Λ upper hUpper hSupport
    hIntertwine Z hZ hZX hFDD
  have hF : HasMarkovFiniteDimensionalLaws μ (fun t => upper ∘ Z t) ν P :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event μ ν P (Filtration.natural _ hZX) _
      (fun t => (Filtration.stronglyAdapted_natural hZX t).measurable) h₀
      (fun s t hst A hA => natural_markov_future_law μ P _ hZX hM s t hst A hA)
  have hx := hF.congr_observations hXEq
  refine ⟨hx.initial,hasNaturalMarkovProperty_of_markovFDD μ ν P X hX hx,?_⟩
  intro t
  have : IsMarkovKernel (Λ.map lower) := Kernel.IsMarkovKernel.map Λ hLower
  apply hasCondDistrib_of_natural_posterior μ X hX t (Y t) (hY t) (Λ.map lower)
  intro f hf C hBound
  have hp := ambient_fibre_posterior_of_ae_observation μ ν X hX Z hZ upper hUpper
    id measurable_id id measurable_id (fun _ => rfl) hXEq P Q Λ hSupport hIntertwine hFDD
    t (f ∘ lower) (hf.comp hLower) C (fun b => hBound (lower b))
  have hCond := condExp_congr_ae (m := Filtration.natural X hX t)
    ((hYEq t).mono (fun _ he => congrArg f he))
  filter_upwards [hCond,hp] with ω hc he
  rw [Kernel.map_apply _ hLower, integral_map hLower.aemeasurable hf.aestronglyMeasurable]
  exact hc.symm.trans he

end InterlacingDiffusions
