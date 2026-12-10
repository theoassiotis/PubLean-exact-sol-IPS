module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw

/-! Equality of continuous-path laws under agreement of the transitions
through the observation horizon. -/

@[expose] public section
noncomputable section

open Set Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- Stop the time arguments of a transition family at a deterministic horizon. -/
def MarkovTransitionFamily.clamp {A : Type*} [MeasurableSpace A]
    (K : MarkovTransitionFamily A) (T : ℝ≥0) : MarkovTransitionFamily A where
  kernel s t := K.kernel (min s T) (min t T)
  markov s t := K.markov (min s T) (min t T)
  identity s := K.identity (min s T)
  composition s t u hst htu := K.composition (min s T) (min t T) (min u T)
    (min_le_min_right _ hst) (min_le_min_right _ htu)

namespace Stochastic.ContinuousPathHorizon

/-- Observing a time-clamped path through `s` is equivalent to observing
the original path through `min s T`. -/
theorem natural_clamp_eq {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    {X : ℝ≥0 → Ω → A} (hX : ∀ t, StronglyMeasurable (X t))
    (s T : ℝ≥0) :
    Filtration.natural (fun t => X (min t T)) (fun t => hX (min t T)) s =
      Filtration.natural X hX (min s T) := by
  rw [Filtration.natural_eq_comap,Filtration.natural_eq_comap]
  apply le_antisymm
  · let read (p : Iic (min s T) → A) (u : Iic s) :=
      p ⟨min u.val T,min_le_min_right _ u.property⟩
    have hm : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
    exact MeasurableSpace.comap_le_comap_of_eq_comp read hm rfl
  · let read (p : Iic s → A) (u : Iic (min s T)) :=
      p ⟨u.val,u.property.trans (min_le_left _ _)⟩
    have hm : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
    apply MeasurableSpace.comap_le_comap_of_eq_comp read hm
    funext ω u
    change X u.val ω = X (min u.val T) ω
    have hu : (u : ℝ≥0) ≤ min s T := u.property
    rw [min_eq_left (hu.trans (min_le_right s T))]

end Stochastic.ContinuousPathHorizon

theorem HasNaturalMarkovProperty.clamp {Ω A : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure Ω} {X : ℝ≥0 → Ω → A} {hX : ∀ t, StronglyMeasurable (X t)}
    {K : MarkovTransitionFamily A} (h : HasNaturalMarkovProperty μ X hX K) (T : ℝ≥0) :
    HasNaturalMarkovProperty μ (fun t => X (min t T)) (fun t => hX (min t T)) (K.clamp T) := by
  intro s t hst f hf C hfC
  rw [Stochastic.ContinuousPathHorizon.natural_clamp_eq hX s T]
  exact h (min s T) (min t T) (min_le_min_right _ hst) f hf C hfC

namespace Stochastic.ContinuousPathHorizon

/-- Continuous segments have equal laws when their typed observations
start from the same distribution and use the same transitions through `T`. -/
theorem map_continuousSegment_eq_of_common_markov_through {Ω Ξ A E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν] (T : ℝ≥0)
    (F : Ω → C(Iic T,E)) (G : Ξ → C(Iic T,E)) (hF : Measurable F) (hG : Measurable G)
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (Y : ℝ≥0 → Ξ → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ)
    (hEqX : ∀ t : Iic T, (fun ω => φ (X t.val ω)) =ᵐ[μ] (fun ω => F ω t))
    (hEqY : ∀ t : Iic T, (fun ω => φ (Y t.val ω)) =ᵐ[ν] (fun ω => G ω t))
    (hInit : μ.map (X 0) = ν.map (Y 0)) {K L : MarkovTransitionFamily A}
    (hμ : HasNaturalMarkovProperty μ X hX K) (hν : HasNaturalMarkovProperty ν Y hY L)
    (hKL : ∀ s t, s ≤ t → t ≤ T → K.kernel s t = L.kernel s t) : μ.map F = ν.map G := by
  have hC : IsCompact (Iic T : Set ℝ≥0) :=
    isCompact_Icc.of_isClosed_subset isClosed_Iic (fun t ht => ⟨bot_le,ht⟩)
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp hC
  have hν' : HasNaturalMarkovProperty ν (fun t => Y (min t T)) (fun t => hY (min t T))
      (K.clamp T) := by
    intro s t hst f hf C hh
    have h := hν.clamp T s t hst f hf C hh
    change _ =ᵐ[ν] (fun ω => ∫ z, f z ∂K.kernel (min s T) (min t T) (Y (min s T) ω))
    rw [hKL _ _ (min_le_min_right _ hst) (min_le_right _ _)]
    exact h
  exact map_continuousPath_eq_of_common_natural_markov (Function.Embedding.subtype _)
    μ ν F G hF hG (fun t => X (min t T)) (fun t => hX (min t T))
    (fun t => Y (min t T)) (fun t => hY (min t T)) φ hφ
    (fun t => by
      have ht : (t : ℝ≥0) ≤ T := t.property
      simpa only [Function.Embedding.subtype_apply, min_eq_left ht] using hEqX t)
    (fun t => by
      have ht : (t : ℝ≥0) ≤ T := t.property
      simpa only [Function.Embedding.subtype_apply, min_eq_left ht] using hEqY t)
    (by simpa only [zero_min] using hInit) (K.clamp T) (hμ.clamp T) hν'

end Stochastic.ContinuousPathHorizon
end InterlacingDiffusions
