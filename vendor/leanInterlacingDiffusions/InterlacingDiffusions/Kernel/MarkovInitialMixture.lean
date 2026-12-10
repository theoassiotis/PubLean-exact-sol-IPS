module

public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib

/-! Markov finite-dimensional laws can be mixed over a conditional
starting parameter. The conditional path measure must be a kernel. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- A mixture of path laws with common chronological transitions has
their common finite-dimensional transition law, with mixed initial law. -/
theorem hasMarkovFiniteDimensionalLaws_initialMixture
    {X Ω A : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace A]
    (ν : Measure X) (C : Kernel X Ω) (Λ : Kernel X A)
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, Measurable (Z t))
    (M : MarkovTransitionFamily A)
    (hFibres : ∀ᵐ x ∂ν, HasMarkovFiniteDimensionalLaws (C x) Z (Λ x) M) :
    HasMarkovFiniteDimensionalLaws (C ∘ₘ ν) Z (Λ ∘ₘ ν) M := by
  intro ts hts t ht U hU
  let D := markovCylinder Z ts U
  have hD : MeasurableSet D := measurableSet_markovCylinder Z hZ ts U hU
  let L := markovFiniteObservationKernel M (fun r => (U r).indicator (fun _ => 1)) ts t
  ext B hB
  change ((C ∘ₘ ν).restrict D).map (Z t) B = (L ∘ₘ (Λ ∘ₘ ν)) B
  rw [Measure.map_apply (hZ t) hB,Measure.restrict_apply (hZ t hB),
    Measure.bind_apply ((hZ t hB).inter hD) C.aemeasurable,
    Measure.comp_assoc,Measure.bind_apply hB (L ∘ₖ Λ).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hFibres] with x hx
  have he := congrArg (fun μ : Measure A => μ B) (hx ts hts t ht U hU)
  rw [Measure.map_apply (hZ t) hB,Measure.restrict_apply (hZ t hB)] at he
  exact he

/-- A specified conditional path kernel gives the initial mixture on
the actual observable. Standard Borel assumptions are needed only if
the kernel itself is to be constructed by disintegration. -/
theorem hasMarkovFiniteDimensionalLaws_map_of_hasCondDistrib
    {X Ω W A : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace W] [MeasurableSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω → X) (path : Ω → W)
    (C : Kernel X W) [IsSFiniteKernel C] (hC : HasCondDistrib path x₀ C μ)
    (Z : ℝ≥0 → W → A) (hZ : ∀ t, Measurable (Z t))
    (Λ : Kernel X A) (M : MarkovTransitionFamily A)
    (hFibres : ∀ᵐ x ∂(μ.map x₀), HasMarkovFiniteDimensionalLaws (C x) Z (Λ x) M) :
    HasMarkovFiniteDimensionalLaws (μ.map path) Z (Λ ∘ₘ (μ.map x₀)) M := by
  have hSFinite : SFinite (μ.map x₀) := inferInstance
  have hLaw : μ.map path = C ∘ₘ (μ.map x₀) := by
    rw [← Measure.snd_compProd,← hC.map_eq,
      Measure.snd_map_prodMk₀ hC.aemeasurable_fst hC.aemeasurable_snd]
  rw [hLaw]
  exact hasMarkovFiniteDimensionalLaws_initialMixture (μ.map x₀) C Λ Z hZ M hFibres

/-- Disintegrate the actual path observable over the starting parameter
and integrate its conditional Markov finite-dimensional laws. -/
theorem hasMarkovFiniteDimensionalLaws_map_of_condDistrib
    {X Ω W A : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω → X) (h₀ : AEMeasurable x₀ μ)
    (path : Ω → W) (hPath : AEMeasurable path μ)
    (Z : ℝ≥0 → W → A) (hZ : ∀ t, Measurable (Z t))
    (Λ : Kernel X A) (M : MarkovTransitionFamily A)
    (hFibres : ∀ᵐ x ∂(μ.map x₀),
      HasMarkovFiniteDimensionalLaws (condDistrib path x₀ μ x) Z (Λ x) M) :
    HasMarkovFiniteDimensionalLaws (μ.map path) Z (Λ ∘ₘ (μ.map x₀)) M := by
  rw [← condDistrib_comp_map h₀ hPath]
  exact hasMarkovFiniteDimensionalLaws_initialMixture
    (μ.map x₀) (condDistrib path x₀ μ) Λ Z hZ M hFibres

/-- Pull back the disintegrated finite-dimensional laws to the same
original sample space and its actual observations. -/
theorem HasMarkovFiniteDimensionalLaws.comp_aemeasurable
    {Ω W A : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace A]
    {μ : Measure Ω} {path : Ω → W} (hp : AEMeasurable path μ)
    {Z : ℝ≥0 → W → A} (hZ : ∀ t, Measurable (Z t)) {ν : Measure A}
    {M : MarkovTransitionFamily A}
    (h : HasMarkovFiniteDimensionalLaws (μ.map path) Z ν M) :
    HasMarkovFiniteDimensionalLaws μ (fun t => Z t ∘ path) ν M := by
  intro ts hs t ht U hU
  have hC : MeasurableSet (markovCylinder Z ts U) := measurableSet_markovCylinder Z hZ ts U hU
  have h' := h ts hs t ht U hU
  rw [Measure.restrict_map_of_aemeasurable hp hC,
    AEMeasurable.map_map_of_aemeasurable (hZ t).aemeasurable hp.restrict] at h'
  exact h'

theorem HasMarkovFiniteDimensionalLaws.comp_measurable
    {Ω W A : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace A]
    {μ : Measure Ω} {path : Ω → W} (hp : Measurable path)
    {Z : ℝ≥0 → W → A} (hZ : ∀ t, Measurable (Z t)) {ν : Measure A}
    {M : MarkovTransitionFamily A}
    (h : HasMarkovFiniteDimensionalLaws (μ.map path) Z ν M) :
    HasMarkovFiniteDimensionalLaws μ (fun t => Z t ∘ path) ν M :=
  h.comp_aemeasurable hp.aemeasurable hZ

/-- Choice of a fallback typed state is immaterial when both observation
versions agree almost surely at each deterministic time. -/
theorem HasMarkovFiniteDimensionalLaws.congr_observations
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {Z Z' : ℝ≥0 → Ω → A} {ν : Measure A}
    {M : MarkovTransitionFamily A}
    (h : HasMarkovFiniteDimensionalLaws μ Z ν M)
    (hObs : ∀ t, Z t =ᵐ[μ] Z' t) : HasMarkovFiniteDimensionalLaws μ Z' ν M := by
  intro ts hs t ht U hU
  have hFinite : ∀ᵐ ω ∂μ, ∀ r : ts.toFinset, Z r.val ω = Z' r.val ω :=
    ae_all_iff.mpr fun r : ts.toFinset => hObs r.val
  have hC : markovCylinder Z ts U =ᵐ[μ] markovCylinder Z' ts U := by
    filter_upwards [hFinite] with ω he
    exact propext (forall₂_congr fun r hr => by
      rw [he ⟨r,List.mem_toFinset.mpr hr⟩])
  rw [← Measure.restrict_congr_set hC,
    ← Measure.map_congr (ae_restrict_of_ae (hObs t))]
  exact h ts hs t ht U hU

end InterlacingDiffusions
