module

public import InterlacingDiffusions.Kernel.EntranceHistoryAmbient
public import InterlacingDiffusions.Kernel.HistoryConditionalLaw
import Mathlib.Tactic

/-! Actual conditional distribution given the whole positive upper history,
with the current lower row or whole lower array supplied as a measurable
readout. This is a law conclusion for an actual supplied entrance process. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

lemma entranceHistorySpace_eq_comap {Ω E : Type*} [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (s : ℝ≥0) :
    entranceHistorySpace X s = MeasurableSpace.comap (fun ω (r : Ioc (0 : ℝ≥0) s) => X r.val ω) inferInstance := by
  rw [MeasurableSpace.comap_process_pi]
  rfl

/-- Bounded posterior tests give the actual joint law with all positive upper
observations, including the observation at the conditioning time. -/
theorem hasCondDistrib_of_entranceHistory_posterior
    {Ω E D : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable (X t)) (s : ℝ≥0) (hs : 0 < s)
    (Y : Ω → D) (hY : Measurable Y) (K : Kernel E D) [IsMarkovKernel K]
    (h : ∀ f : D → ℝ, Measurable f → ∀ C : ℝ≥0, (∀ d, ‖f d‖ ≤ (C : ℝ)) →
      μ[(fun ω => f (Y ω)) | entranceHistorySpace X s] =ᵐ[μ]
        fun ω => ∫ d, f d ∂K (X s ω)) :
    HasCondDistrib Y (fun ω (r : Ioc (0 : ℝ≥0) s) => X r.val ω)
      (K.comap (fun p : Ioc (0 : ℝ≥0) s → E => p ⟨s,hs,le_rfl⟩) (measurable_pi_apply _)) μ := by
  let H (ω : Ω) (r : Ioc (0 : ℝ≥0) s) := X r.val ω
  have hH : Measurable H := Measurable.of_eval fun r => hX r.val
  apply hasCondDistrib_of_indicator_condExp μ H hH Y hY
  intro V hV
  let f : D → ℝ := V.indicator (fun _ => 1)
  have hb (d : D) : ‖f d‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    by_cases he : d ∈ V <;> simp [f,he]
  have hh := h f (measurable_const.indicator hV) 1 hb
  rw [entranceHistorySpace_eq_comap] at hh
  filter_upwards [hh] with ω hω
  exact hω.trans (integral_indicator_one hV)

/-- Full latent-state conditional law given the literal positive physical
upper history. Composing the left variable with a measurable lower-row or
array readout gives the corresponding Gibbs history posterior. -/
theorem entranceHistory_ambient_hasCondDistrib
    {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (ι : A → E) (hι : Measurable ι) (r : E → A) (hr : Measurable r)
    (hLeft : Function.LeftInverse r ι)
    (hEq : ∀ t : ℝ≥0, 0 < t → ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (s : ℝ≥0) (hs : 0 < s) :
    HasCondDistrib (Z s) (fun ω (u : Ioc (0 : ℝ≥0) s) => X u.val ω)
      ((Λ.comap r hr).comap (fun p : Ioc (0 : ℝ≥0) s → E => p ⟨s,hs,le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  apply hasCondDistrib_of_entranceHistory_posterior μ X (fun t => (hX t).measurable) s hs (Z s) (hZ s) (Λ.comap r hr)
  exact entranceHistory_ambient_posterior μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hFDD X hX ι hι r hr hLeft hEq s hs

end InterlacingDiffusions
