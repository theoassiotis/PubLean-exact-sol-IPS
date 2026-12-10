module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobAmbient
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! For interior joint observations, the normalized link readout gives
the literal upper-history conditional laws of the physical pair. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  {I : Set ℝ} {n : ℕ} (hI : IsOpen I)

local notation "Row" => (Fin n → ℝ)
local notation "Live" => interlacingLiveSet {z : Row × Row | equalInterlaces z.1 z.2} I I
local notation "Chamber" => interiorStrictChamber I n

include hI in
theorem equalInteriorCoupling_readout
    (x : Chamber) (Λ : Kernel Chamber Live) [IsMarkovKernel Λ]
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, physicalUpperProjection x z = a)
    (M : MarkovTransitionFamily Live) (U V : MarkovTransitionFamily Chamber)
    (hInter : ∀ s t, s ≤ t → Λ ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ)
    (hLower : ∀ s t, s ≤ t →
      liveYProjectionKernel {z : Row × Row | equalInterlaces z.1 z.2} I I ∘ₖ M.kernel s t =
        V.kernel s t ∘ₖ liveYProjectionKernel {z : Row × Row | equalInterlaces z.1 z.2} I I)
    (raw : ℝ≥0 → Ω → Row × Row) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ x) M)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[ν] raw t)
    (hInterior : ∀ t, ∀ᵐ ω ∂ν, (Z t ω).val.1 ∈ (Chamber : Set Row)) :
    let X (t : ℝ≥0) (ω : Ω) := (raw t ω).1
    let Y (t : ℝ≥0) (ω : Ω) := liveYProjection (Z t ω)
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hRaw t)).stronglyMeasurable
    (∀ t, ∀ᵐ ω ∂ν, (Y t ω).val = (raw t ω).2) ∧
    (∀ t, ∀ᵐ ω ∂ν, X t ω ∈ (Chamber : Set Row)) ∧
    ν.map (X 0) = Measure.dirac x.val ∧
    ν.map (Y 0) = (Λ x).map liveYProjection ∧
    (∃ hY : ∀ t, StronglyMeasurable (Y t), HasNaturalMarkovProperty ν Y hY V) ∧
    (∀ s t, s ≤ t → ∀ f : Row → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
        fun ω => ∫ a, f a.val ∂U.kernel s t (observationIn x id (X s ω))) ∧
    (∀ t, ∀ f : Chamber → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (Y t ω)) | Filtration.natural X hX t] =ᵐ[ν]
        fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map liveYProjection) := by
  intro X Y hX
  let φ : Live → Chamber := physicalUpperProjection x
  let r : Row → Chamber := observationIn x id
  let ι : Chamber → Row := Subtype.val
  have hφ : Measurable φ := measurable_physicalUpperProjection hI x
  have hr : Measurable r := measurable_observationIn
    (isOpen_interiorStrictChamber hI n).measurableSet x measurable_id
  have hι : Measurable ι := measurable_subtype_coe
  have hLeft : Function.LeftInverse r ι := fun z =>
    Subtype.ext (observationIn_coe_of_mem x id z.val z.property)
  have hEq (t : ℝ≥0) : ι ∘ φ ∘ Z t =ᵐ[ν] X t := by
    filter_upwards [hInterior t,hPair t] with ω hi hp
    exact (physicalUpperProjection_eq_of_mem x (Z t ω) hi).trans (congrArg Prod.fst hp)
  have hXInterior (t : ℝ≥0) : ∀ᵐ ω ∂ν, X t ω ∈ (Chamber : Set Row) := by
    filter_upwards [hEq t] with ω hω
    exact hω ▸ (φ (Z t ω)).property
  have hUpper (t : ℝ≥0) : StronglyMeasurable (φ ∘ Z t) :=
    (hφ.comp (hZ t).measurable).stronglyMeasurable
  have hY (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    (measurable_liveYProjection.comp (hZ t).measurable).stronglyMeasurable
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind Λ.measurable]
    exact hFDD
  obtain ⟨hInit,hMarkov⟩ := markovFunctions_process ν (Measure.dirac x) U M Λ φ
    hφ hSupport hInter Z (fun t => (hZ t).measurable) hUpper hInitialFDD
  have hJoint := hasNaturalMarkovProperty_of_markovFDD ν (Λ x) M Z hZ hFDD
  have hLowerMarkov := hJoint.project ν Z hZ M liveYProjection measurable_liveYProjection hY V hLower
  refine ⟨fun t => (hPair t).mono fun _ hp => congrArg Prod.snd hp,
    hXInterior,?_,?_,⟨hY,hLowerMarkov⟩,?_,?_⟩
  · change ν.map (φ ∘ Z 0) = Measure.dirac x at hInit
    rw [← Measure.map_congr (hEq 0),← Measure.map_map hι (hUpper 0).measurable,hInit]
    exact Measure.map_dirac x
  · change ν.map (liveYProjection ∘ Z 0) = (Λ x).map liveYProjection
    rw [← Measure.map_map measurable_liveYProjection (hZ 0).measurable,hFDD.initial]
  · intro s t hst f hf c hc
    exact ambient_markov_condExp_of_ae_observation ν X hX (fun t => φ ∘ Z t) hUpper
      ι hι r hr hLeft hEq U hMarkov s t hst f hf c hc
  · intro t f hf c hc
    have hp := ambient_fibre_posterior_of_ae_observation ν (Measure.dirac x) X hX Z
      (fun t => (hZ t).measurable) φ hφ ι hι r hr hLeft hEq U M Λ hSupport hInter hInitialFDD
      t (f ∘ liveYProjection) (hf.comp measurable_liveYProjection) c (fun z => hc (liveYProjection z))
    simpa only [integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable,
      Y,Function.comp_apply] using hp

end InterlacingDiffusions.Stochastic
