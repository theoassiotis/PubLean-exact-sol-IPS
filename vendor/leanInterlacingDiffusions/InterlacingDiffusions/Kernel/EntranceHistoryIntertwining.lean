module

public import InterlacingDiffusions.Kernel.EntranceHistory
import Mathlib.Tactic

/-! Markov-functions transfer for a supplied actual positive-time entrance
process. The full latent transition FDD are the input; no projected Markov
property or process construction is included among the hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Actual latent Markov finite-dimensional laws starting at every positive
time. The initial measure at shift e is the actual entrance marginal η e. -/
def HasEntranceFiniteDimensionalLaws {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) (Z : ℝ≥0 → Ω → B) (η : ℝ≥0 → Measure B)
    (Q : MarkovTransitionFamily B) : Prop :=
  ∀ e : ℝ≥0, 0 < e → HasMarkovFiniteDimensionalLaws μ (fun u => Z (e+u))
    (η e) (entranceShiftTransitions Q e)

/-- Actual projected entrance marginals follow from the linked latent
entrance law and the true fibre support. -/
theorem entranceHistory_observed_marginal
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (Q : MarkovTransitionFamily B) (Λ : Kernel A B) [IsMarkovKernel Λ]
    (φ : B → A) (hφ : Measurable φ) (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (t : ℝ≥0) (ht : 0 < t) : μ.map (fun ω => φ (Z t ω)) = ν t := by
  let := hν t ht
  have hh := markovFunctions_initial_law μ (ν t) (entranceShiftTransitions Q t) Λ φ hφ hsupport
    (fun u => Z (t+u)) (by simpa only [add_zero] using hZ t) (hFDD t ht)
  simpa only [add_zero] using hh

/-- True latent entrance FDD, support and positive-time intertwining derive
the projected Markov property in every full shifted natural filtration. -/
theorem entranceHistory_shifted_natural_markov
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hX : ∀ t, StronglyMeasurable (fun ω => φ (Z t ω)))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (e : ℝ≥0) (he : 0 < e) :
    HasNaturalMarkovProperty μ (fun u ω => φ (Z (e+u) ω))
      (fun u => hX (e+u)) (entranceShiftTransitions P e) := by
  let := hν e he
  apply markovFunctions_natural_markov μ (ν e) (entranceShiftTransitions P e) (entranceShiftTransitions Q e)
    Λ φ hφ hsupport _ (fun u => Z (e+u)) (fun u => hZ (e+u)) (fun u => hX (e+u)) (hFDD e he)
  intro s t hst
  exact hintertwine (e+s) (e+t) (by positivity) (by simpa only [add_comm] using add_le_add_left hst e)

/-- Entrance-law analogue of the upper Markov-functions conclusion: actual
top entrance marginals and the conditional kernel given every positive past
observation. This is a law theorem for a supplied latent process. -/
theorem entranceHistory_markovFunctions
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hX : ∀ t, StronglyMeasurable (fun ω => φ (Z t ω)))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q) :
    (∀ t : ℝ≥0, 0 < t → μ.map (fun ω => φ (Z t ω)) = ν t) ∧
      HasEntranceHistoryMarkovProperty μ (fun t ω => φ (Z t ω)) P := by
  refine ⟨entranceHistory_observed_marginal μ ν hν Q Λ φ hφ hsupport Z hZ hFDD,?_⟩
  apply entranceHistoryMarkov_of_shifted_natural_markov μ _ hX P
  exact entranceHistory_shifted_natural_markov μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hX hFDD

end InterlacingDiffusions
