module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! Lift deterministic-start continuous Doob position laws to a measurable
path kernel and use that same law for a random initial distribution. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

section FDD

variable {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {S : Set E} {Ω : Type*} [MeasurableSpace Ω]

/-- The continuous law is identified by genuine natural-filtration transitions. -/
theorem markovFDD_of_natural_markov
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℝ≥0 → Ω → S)
    (hZ : ∀ t, StronglyMeasurable (Z t)) (M : MarkovTransitionFamily S)
    (hMarkov : HasNaturalMarkovProperty μ Z hZ M) :
    HasMarkovFiniteDimensionalLaws μ Z (μ.map (Z 0)) M :=
  hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ M (Filtration.natural Z hZ) Z
    (fun t => (Filtration.stronglyAdapted_natural hZ t).measurable)
    rfl (fun s t hst A hA => natural_markov_future_law μ M Z hZ hMarkov s t hst A hA)

end FDD

section Mixture

variable {A E : Type*} [MeasurableSpace A] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {S : Set E}
  (hS : MeasurableSet S) (z₀ : S)
  (ν : A → Measure C(ℝ≥0,E)) [∀ a, IsProbabilityMeasure (ν a)]
  (initial : A → S) (hInitial : Measurable initial) (K : MarkovTransitionFamily S)

local notation "Obs" => (fun (t : ℝ≥0) (f : C(ℝ≥0,E)) => observationIn z₀ id (f t))

include hS hInitial in
/-- A continuous Markov path law is measurable in the starting parameter
as soon as its initial state is measurable. No measurable selection of
solutions of the SDE is required for position laws. -/
theorem measurable_continuousPathLaw_of_markov
    (hPhysical : ∀ a, ∀ᵐ f ∂ν a, ∀ t : ℝ≥0, f t ∈ S)
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a) Obs (Measure.dirac (initial a)) K) :
    Measurable ν := by
  classical
  let ev (f : C(ℝ≥0,E)) (t : ℝ≥0) := f t
  have hev : Measurable ev := Measurable.of_eval ContinuousMap.measurable_eval
  have hM (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hFinite (D : Finset ℝ≥0) :
      Measurable (fun a => (ν a).map (fun f (i : D) => f i.val)) := by
    let p (f : C(ℝ≥0,E)) (i : D) := f i.val
    have hp : Measurable p := Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
    change Measurable (fun a => (ν a).map p)
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨U,hU,rfl⟩
    have hUm (i : D) : MeasurableSet (U i) := hU i (mem_univ i)
    let V (r : ℝ≥0) : Set S :=
      if hr : r ∈ D then Subtype.val ⁻¹' U ⟨r,hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ D
      · simpa only [V,dite_eq_left hr] using measurable_subtype_coe (hUm ⟨r,hr⟩)
      · simp only [V,dite_eq_right hr,MeasurableSet.univ]
    let ts := D.sort (· ≤ ·)
    let t := D.sup id
    have hts : ts.Pairwise (· ≤ ·) := D.pairwise_sort _
    have hMem (r : ℝ≥0) : r ∈ ts ↔ r ∈ D := Finset.mem_sort _
    have ht : ∀ r ∈ ts, r ≤ t := fun r hr =>
      Finset.le_sup (f := id) ((hMem r).mp hr)
    let R := markovFiniteObservationKernel K
      (fun r => (V r).indicator (fun _ => (1 : ℝ≥0))) ts t
    have hEq (a : A) : (ν a).map p (univ.pi U) = R (initial a) univ := by
      have hPre : p ⁻¹' (univ.pi U) =ᵐ[ν a] markovCylinder Obs ts V := by
        filter_upwards [hPhysical a] with f hf
        apply propext
        simp only [mem_preimage,mem_univ_pi,p,markovCylinder,mem_ofPred_eq]
        refine ⟨fun h r hr => ?_,fun h i => ?_⟩
        · have hr' := (hMem r).mp hr
          simpa only [V,dite_eq_left hr',mem_preimage,observationIn_coe_of_mem z₀ id _ (hf r),
            id_eq] using h ⟨r,hr'⟩
        · have hi := h i.val ((hMem _).mpr i.property)
          simpa only [V,dite_eq_left i.property,mem_preimage,
            observationIn_coe_of_mem z₀ id _ (hf i.val),id_eq] using hi
      rw [Measure.map_apply hp (MeasurableSet.univ_pi hUm),measure_congr hPre]
      have hMass := congrArg (fun ρ : Measure S => ρ univ) (hFDD a ts hts t ht V hVm)
      rw [Measure.map_apply (hM t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
        Measure.dirac_bind R.measurable (initial a)] at hMass
      exact hMass
    simp_rw [hEq]
    exact (R.measurable_coe MeasurableSet.univ).comp hInitial
  have hPath : Measurable (fun a => (ν a).map ev) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : ℝ≥0 => E)).symm
      isPiSystem_measurableCylinders
    intro B hB
    obtain ⟨D,V,hV,rfl⟩ := (mem_measurableCylinders B).mp hB
    have he (a : A) : (ν a).map ev (cylinder D V) =
        (ν a).map (fun f (i : D) => f i.val) V := by
      rw [Measure.map_apply hev hV.cylinder,
        Measure.map_apply (Measurable.of_eval (fun i => ContinuousMap.measurable_eval i.val)) hV]
      rfl
    simp_rw [he]
    exact (Measure.measurable_coe hV).comp (hFinite D)
  apply Measure.measurable_of_measurable_coe
  intro D hD
  have hComap : (inferInstance : MeasurableSpace C(ℝ≥0,E)) =
      MeasurableSpace.comap ev inferInstance := by
    simpa only [MeasurableSpace.comap_id,id_eq,ev] using comap_continuousMap_eq_comap_evaluations
      (id : C(ℝ≥0,E) → C(ℝ≥0,E))
  have hD' : MeasurableSet[MeasurableSpace.comap ev inferInstance] D := by
    rw [← hComap]
    exact hD
  obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD'
  simp_rw [← Measure.map_apply hev hT]
  exact (Measure.measurable_coe hT).comp hPath

include hS hInitial in
/-- The actual mixture of continuous position laws retains the distribution
of its genuine starting state and exactly the same Markov transitions. -/
theorem continuousPath_mixture_markovFDD
    (hν : Measurable ν)
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a) Obs (Measure.dirac (initial a)) K)
    (μ : Measure A) :
    HasMarkovFiniteDimensionalLaws (μ.bind ν) Obs (μ.map initial) K := by
  intro ts hts t ht U hU
  let D := markovCylinder Obs ts U
  have hObs (r : ℝ≥0) : Measurable (Obs r) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval r)
  have hD : MeasurableSet D := measurableSet_markovCylinder Obs hObs ts U hU
  apply Measure.ext
  intro B hB
  let L := markovFiniteObservationKernel K (fun r => (U r).indicator (fun _ => (1 : ℝ≥0))) ts t
  change ((μ.bind ν).restrict D).map (Obs t) B = ((μ.map initial).bind L) B
  rw [Measure.map_apply (hObs t) hB,Measure.restrict_apply (hObs t hB),
    Measure.bind_apply ((hObs t hB).inter hD) hν.aemeasurable,
    Measure.bind_map hInitial.aemeasurable L.measurable.aemeasurable]
  have hL : Measurable (fun a => L (initial a)) := L.measurable.comp hInitial
  rw [Measure.bind_apply hB hL.aemeasurable]
  apply lintegral_congr
  intro a
  have h := congrArg (fun v : Measure S => v B) (hFDD a ts hts t ht U hU)
  rw [Measure.map_apply (hObs t) hB,Measure.restrict_apply (hObs t hB),
    Measure.dirac_bind L.measurable (initial a)] at h
  exact h

end Mixture

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
