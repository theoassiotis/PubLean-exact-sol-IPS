module

public import InterlacingDiffusions.Kernel.EntranceHistoryIntertwining
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Adding the genuine initial observation to an entrance history. Actual
right continuity recovers it from positive observations. A time-zero Markov
kernel is asserted only when its actual deterministic-start entrance value is
supplied, separately from the positive-time entrance conclusion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

lemma entranceHistorySpace_eq_natural_of_initial_measurable
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t)) (s : ℝ≥0)
    (h0 : Measurable[entranceHistorySpace X s] (X 0)) :
    entranceHistorySpace X s = Filtration.natural X hX s := by
  rw [natural_eq_observationSpace]
  change (⨆ r : Ioc (0 : ℝ≥0) s, (inferInstance : MeasurableSpace A).comap (X r.val)) =
    ⨆ r : Iic s, (inferInstance : MeasurableSpace A).comap (X r.val)
  apply le_antisymm
  · exact iSup_le fun r => le_iSup_of_le ⟨r.val,r.property.2⟩ le_rfl
  · apply iSup_le
    intro r
    by_cases hr : r.val = 0
    · change (inferInstance : MeasurableSpace A).comap (X r.val) ≤ entranceHistorySpace X s
      rw [hr]
      exact h0.comap_le
    · have hp : 0 < r.val := lt_of_le_of_ne bot_le (Ne.symm hr)
      exact le_iSup_of_le ⟨r.val,hp,r.property⟩ le_rfl

lemma measurable_initial_entranceHistorySpace_of_fixed
    {Ω A : Type*} [MeasurableSpace A] (X : ℝ≥0 → Ω → A)
    (x₀ : A) (h0 : ∀ ω, X 0 ω = x₀) (s : ℝ≥0) :
    Measurable[entranceHistorySpace X s] (X 0) := by
  have he : X 0 = fun _ => x₀ := funext h0
  rw [he]
  exact measurable_const

/-- Actual right continuity at zero makes the initial readout measurable from
all positive observations up to any supplied s>0. -/
lemma measurable_initial_entranceHistorySpace_of_continuousAt
    {Ω A : Type*} [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (X : ℝ≥0 → Ω → A) (s : ℝ≥0) (hs : 0 < s)
    (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    Measurable[entranceHistorySpace X s] (X 0) := by
  let r (n : ℕ) : ℝ≥0 := s / (n+1 : ℕ)
  have hrpos (n : ℕ) : 0 < r n := div_pos hs (by positivity)
  have hrle (n : ℕ) : r n ≤ s := by
    apply div_le_self (by positivity)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hrlim : Tendsto r atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 1)
  let : MeasurableSpace Ω := entranceHistorySpace X s
  apply measurable_of_tendsto_metrizable (fun n =>
    measurable_observationSpace (fun r : Ioc (0 : ℝ≥0) s => X r.val) ⟨r n,hrpos n,hrle n⟩)
  exact tendsto_pi_nhds.mpr fun ω => (hc ω).tendsto.comp hrlim

/-- The full ordinary natural-past conclusion at positive times, once the
actual initial observation is known to belong to the positive history. -/
theorem entranceHistoryMarkov_natural_of_initial_measurable
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (P : MarkovTransitionFamily A) (hMarkov : HasEntranceHistoryMarkovProperty μ X P)
    (h0 : ∀ s : ℝ≥0, 0 < s → Measurable[entranceHistorySpace X s] (X 0)) :
    ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : A → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
          fun ω => ∫ a, f a ∂P.kernel s t (X s ω) := by
  intro s t hs hst f hf C hC
  rw [← entranceHistorySpace_eq_natural_of_initial_measurable X hX s (h0 s hs)]
  exact hMarkov s t hs hst f hf C hC

/-- All-path right continuity, supplied by the actual model, gives the upper
kernel conditional on its full original natural past at every positive time. -/
theorem entranceHistoryMarkov_natural_of_continuousAt
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (P : MarkovTransitionFamily A) (hMarkov : HasEntranceHistoryMarkovProperty μ X P)
    (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : A → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
          fun ω => ∫ a, f a ∂P.kernel s t (X s ω) :=
  entranceHistoryMarkov_natural_of_initial_measurable μ X hX P hMarkov
    (fun s hs => measurable_initial_entranceHistorySpace_of_continuousAt X s hs hc)

lemma natural_zero_eq_bot_of_fixed
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (x₀ : A) (h0 : ∀ ω, X 0 ω = x₀) : Filtration.natural X hX 0 = ⊥ := by
  rw [natural_eq_observationSpace]
  apply bot_unique
  apply iSup_le
  intro r
  have hr : r.val = 0 := le_antisymm r.property bot_le
  change (inferInstance : MeasurableSpace A).comap (X r.val) ≤ ⊥
  rw [hr,show X 0 = fun _ => x₀ from funext h0]
  have hm : @Measurable Ω A ⊥ inferInstance (fun _ => x₀) := measurable_const
  exact hm.comap_le

/-- At a supplied actual deterministic start, conditioning on the initial
natural past gives the actual marginal entrance law. This does not invent a
transition kernel from a boundary point excluded from the kernel carrier. -/
theorem entranceHistory_initial_condExp_of_fixed
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (x₀ : A) (h0 : ∀ ω, X 0 ω = x₀)
    (t : ℝ≥0) (ν : Measure A) (hMarg : μ.map (X t) = ν)
    (f : A → ℝ) (hf : Measurable f) :
    μ[(fun ω => f (X t ω)) | Filtration.natural X hX 0] =ᵐ[μ]
      fun _ => ∫ a, f a ∂ν := by
  rw [natural_zero_eq_bot_of_fixed X hX x₀ h0,condExp_bot]
  have hh : (∫ ω, f (X t ω) ∂μ) = ∫ a, f a ∂ν := by
    rw [← hMarg]
    exact (integral_map_of_stronglyMeasurable (hX t).measurable hf.stronglyMeasurable).symm
  exact Eventually.of_forall fun _ => hh

/-- Full including-time-zero Markov property requires the actual extension
value P(0,t)(x₀)=νt, in addition to the positive-time entrance conclusion. -/
theorem entranceHistoryMarkov_full_natural_of_fixed
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (P : MarkovTransitionFamily A)
    (hMarkov : HasEntranceHistoryMarkovProperty μ X P)
    (ν : ℝ≥0 → Measure A) (hMarg : ∀ t : ℝ≥0, 0 < t → μ.map (X t) = ν t)
    (x₀ : A) (h0 : ∀ ω, X 0 ω = x₀)
    (hKernel0 : ∀ t : ℝ≥0, 0 < t → P.kernel 0 t x₀ = ν t) :
    HasNaturalMarkovProperty μ X hX P := by
  intro s t hst f hf C hC
  by_cases hs : 0 < s
  · exact entranceHistoryMarkov_natural_of_initial_measurable μ X hX P hMarkov
      (fun s _ => measurable_initial_entranceHistorySpace_of_fixed X x₀ h0 s) s t hs hst f hf C hC
  · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
    subst s
    have hMargK : μ.map (X t) = P.kernel 0 t x₀ := by
      by_cases ht : 0 < t
      · exact (hMarg t ht).trans (hKernel0 t ht).symm
      · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
        subst t
        rw [P.identity,Kernel.id_apply,show X 0 = fun _ => x₀ from funext h0]
        simp
    have hh := entranceHistory_initial_condExp_of_fixed μ X hX x₀ h0 t (P.kernel 0 t x₀) hMargK f hf
    filter_upwards [hh] with ω hω
    simpa only [h0 ω] using hω

end InterlacingDiffusions
