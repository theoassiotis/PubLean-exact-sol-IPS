module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture

/-! A family of continuous physical path laws is measurable when its
typed finite-dimensional laws have common kernels and measurable initial
laws. Typed observations may use a fallback off the fixed-time carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Measurability of the raw continuous laws follows from finite
deterministic-time agreement with the typed observations. The initial
typed law may vary through a kernel. -/
theorem measurable_continuousPathLaw_of_markovFDD_observation_ae
    {A S E : Type*} [MeasurableSpace A] [MeasurableSpace S]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : A → Measure C(ℝ≥0,E)) [∀ a, IsProbabilityMeasure (ν a)]
    (initial : Kernel A S) (K : MarkovTransitionFamily S) (φ : S → E) (hφ : Measurable φ)
    (Z : A → ℝ≥0 → C(ℝ≥0,E) → S) (hZ : ∀ a t, Measurable (Z a t))
    (hRead : ∀ a t, (fun f => φ (Z a t f)) =ᵐ[ν a] fun f => f t)
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a) (Z a) (initial a) K) :
    Measurable ν := by
  classical
  let ev (f : C(ℝ≥0,E)) (t : ℝ≥0) := f t
  have hev : Measurable ev := Measurable.of_eval ContinuousMap.measurable_eval
  have hFinite (D : Finset ℝ≥0) :
      Measurable (fun a => (ν a).map (fun f (i : D) => f i.val)) := by
    let p (f : C(ℝ≥0,E)) (i : D) := f i.val
    have hp : Measurable p := Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
    change Measurable (fun a => (ν a).map p)
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨U,hU,rfl⟩
    have hUm (i : D) : MeasurableSet (U i) := hU i (mem_univ i)
    let V (r : ℝ≥0) : Set S := if hr : r ∈ D then φ ⁻¹' U ⟨r,hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ D
      · simpa only [V,dite_eq_left hr] using hφ (hUm ⟨r,hr⟩)
      · simp only [V,dite_eq_right hr,MeasurableSet.univ]
    let ts := D.sort (· ≤ ·)
    let t := D.sup id
    have hts : ts.Pairwise (· ≤ ·) := D.pairwise_sort _
    have hMem (r : ℝ≥0) : r ∈ ts ↔ r ∈ D := Finset.mem_sort _
    have ht : ∀ r ∈ ts, r ≤ t := fun r hr =>
      Finset.le_sup (f := id) ((hMem r).mp hr)
    let R := markovFiniteObservationKernel K
      (fun r => (V r).indicator (fun _ => (1 : ℝ≥0))) ts t
    have hEq (a : A) : (ν a).map p (univ.pi U) = (R ∘ₖ initial) a univ := by
      have hAll : ∀ᵐ f ∂ν a, ∀ i : D, φ (Z a i.val f) = f i.val :=
        ae_all_iff.mpr fun i => hRead a i.val
      have hPre : p ⁻¹' (univ.pi U) =ᵐ[ν a] markovCylinder (Z a) ts V := by
        filter_upwards [hAll] with f hf
        apply propext
        simp only [mem_preimage,mem_univ_pi,p,markovCylinder,mem_ofPred_eq]
        refine ⟨fun h r hr => ?_,fun h i => ?_⟩
        · have hr' := (hMem r).mp hr
          simpa only [V,dite_eq_left hr',mem_preimage,hf ⟨r,hr'⟩] using h ⟨r,hr'⟩
        · have hi := h i.val ((hMem _).mpr i.property)
          simpa only [V,dite_eq_left i.property,mem_preimage,hf i] using hi
      rw [Measure.map_apply hp (MeasurableSet.univ_pi hUm),measure_congr hPre]
      have hMass := congrArg (fun ρ : Measure S => ρ univ) (hFDD a ts hts t ht V hVm)
      rw [Measure.map_apply (hZ a t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hMass
      exact hMass.trans (congrArg (fun ρ : Measure S => ρ univ) (Kernel.comp_apply _ _ _)).symm
    simp_rw [hEq]
    exact (R ∘ₖ initial).measurable_coe MeasurableSet.univ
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

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
