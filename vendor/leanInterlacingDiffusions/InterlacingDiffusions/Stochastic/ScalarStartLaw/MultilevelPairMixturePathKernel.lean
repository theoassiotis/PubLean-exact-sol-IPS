module

public import InterlacingDiffusions.Kernel.MarkovInitialMixtureInput
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! Turn the checked continuous pair position laws into a Borel family
indexed by their upper initial row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

section Mixture

variable {A E : Type*} [MeasurableSpace A] [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {S : Set E}
  (hS : MeasurableSet S) (z₀ : S)
  (ν : A → Measure C(ℝ≥0,E)) [∀ a, IsProbabilityMeasure (ν a)]
  (Λ : Kernel A S) (K : MarkovTransitionFamily S)

local notation "Obs" => (fun (t : ℝ≥0) (f : C(ℝ≥0,E)) => observationIn z₀ id (f t))

include hS in
/-- The initial-state kernel and the common transitions determine
measurability of the continuous position laws. For a finite set of observation
times it is enough that the typed observations are physical at those times. -/
theorem measurable_continuousPathLaw_of_initialKernel
    (hPhysical : ∀ a t, ∀ᵐ f ∂ν a, f t ∈ S)
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a) Obs (Λ a) K) :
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
    have hEq (a : A) : (ν a).map p (univ.pi U) = (R ∘ₖ Λ) a univ := by
      have hPre : p ⁻¹' (univ.pi U) =ᵐ[ν a] markovCylinder Obs ts V := by
        have hPhysicalD : ∀ᵐ f ∂ν a, ∀ i : D, f i.val ∈ S :=
          ae_all_iff.mpr fun i : D => hPhysical a i.val
        filter_upwards [hPhysicalD] with f hf
        apply propext
        simp only [mem_preimage,mem_univ_pi,p,markovCylinder,mem_ofPred_eq]
        refine ⟨fun h r hr => ?_,fun h i => ?_⟩
        · have hr' := (hMem r).mp hr
          simpa only [V,dite_eq_left hr',mem_preimage,observationIn_coe_of_mem z₀ id _ (hf ⟨r,hr'⟩),
            id_eq] using h ⟨r,hr'⟩
        · have hi := h i.val ((hMem _).mpr i.property)
          simpa only [V,dite_eq_left i.property,mem_preimage,
            observationIn_coe_of_mem z₀ id _ (hf i),id_eq] using hi
      rw [Measure.map_apply hp (MeasurableSet.univ_pi hUm),measure_congr hPre]
      have hMass := congrArg (fun ρ : Measure S => ρ univ) (hFDD a ts hts t ht V hVm)
      rw [Measure.map_apply (hM t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hMass
      exact hMass
    simp_rw [hEq]
    exact (R ∘ₖ Λ).measurable_coe MeasurableSet.univ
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

include hS in
/-- Assemble the selected position laws into a Markov path kernel.
Only the measures on positions are selected. The transition identities
prove their measurability. -/
theorem exists_continuousPathKernel_of_initialKernel
    (hPhysical : ∀ a t, ∀ᵐ f ∂ν a, f t ∈ S)
    (hFDD : ∀ a, HasMarkovFiniteDimensionalLaws (ν a) Obs (Λ a) K) :
    ∃ C : Kernel A C(ℝ≥0,E), IsMarkovKernel C ∧ ∀ a, C a = ν a := by
  let C : Kernel A C(ℝ≥0,E) :=
    ⟨ν,measurable_continuousPathLaw_of_initialKernel hS z₀ ν Λ K hPhysical hFDD⟩
  exact ⟨C,⟨fun a => inferInstanceAs (IsProbabilityMeasure (ν a))⟩,fun _ => rfl⟩

end Mixture

/-- Fixed-time agreement of the physical and typed evaluations suffices
to identify continuous path laws from common Markov cylinder laws. -/
theorem measure_eq_of_common_markovFDD_readout
    {E A : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (P Q : Measure C(ℝ≥0,E)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Z Z' : ℝ≥0 → C(ℝ≥0,E) → A)
    (hZ : ∀ t, Measurable (Z t)) (hZ' : ∀ t, Measurable (Z' t))
    (read : A → E) (hRead : Measurable read)
    (hP : ∀ t, (fun f => read (Z t f)) =ᵐ[P] fun f => f t)
    (hQ : ∀ t, (fun f => read (Z' t f)) =ᵐ[Q] fun f => f t)
    (ν : Measure A) (M : MarkovTransitionFamily A)
    (hFDD : HasMarkovFiniteDimensionalLaws P Z ν M)
    (hFDD' : HasMarkovFiniteDimensionalLaws Q Z' ν M) : P = Q := by
  apply measure_eq_of_finite_evaluations_eq P Q
  intro D
  let f : (D → A) → (D → E) := fun q i => read (q i)
  have hf : Measurable f := Measurable.of_eval fun i => hRead.comp (measurable_pi_apply i)
  have hPev : Measurable (fun p : C(ℝ≥0,E) => fun (i : D) => Z i.val p) :=
    Measurable.of_eval fun i => hZ i.val
  have hQev : Measurable (fun p : C(ℝ≥0,E) => fun (i : D) => Z' i.val p) :=
    Measurable.of_eval fun i => hZ' i.val
  have hLaw := map_finite_evaluations_eq_of_markov_finite_laws
    P Q Z hZ Z' hZ' ν M hFDD hFDD' D
  have hMapped := congrArg (fun m : Measure (D → A) => m.map f) hLaw
  rw [Measure.map_map hf hPev,Measure.map_map hf hQev] at hMapped
  have hp : (f ∘ fun p i => Z i.val p) =ᵐ[P] (fun p i => p i.val) :=
    (ae_all_iff.mpr (fun i : D => hP i.val)).mono fun _ h => funext h
  have hq : (f ∘ fun p i => Z' i.val p) =ᵐ[Q] (fun p i => p i.val) :=
    (ae_all_iff.mpr (fun i : D => hQ i.val)).mono fun _ h => funext h
  exact (Measure.map_congr hp).symm.trans (hMapped.trans (Measure.map_congr hq))

/-- Identify the conditional law of the actual continuous path given its
initial row using the checked fixed-start position laws. The common
Markov law of the actual path already has the mixed initial distribution. -/
theorem hasCondDistrib_continuousPath_of_initialKernel_FDD
    {Ω X E A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x₀ : Ω → X)
    (path : Ω → C(ℝ≥0,E)) (hp : AEMeasurable path μ)
    (C : Kernel X C(ℝ≥0,E)) [IsMarkovKernel C]
    (start : C(ℝ≥0,E) → X) (hStart : Measurable start)
    (hInitial : start ∘ path =ᵐ[μ] x₀) (hSupport : ∀ x, ∀ᵐ p ∂C x, start p = x)
    (Z : ℝ≥0 → C(ℝ≥0,E) → A) (hZ : ∀ t, Measurable (Z t))
    (read : A → E) (hRead : Measurable read)
    (hActual : ∀ t, (fun f => read (Z t f)) =ᵐ[μ.map path] fun f => f t)
    (hFixed : ∀ x t, (fun f => read (Z t f)) =ᵐ[C x] fun f => f t)
    (Λ : Kernel X A) (M : MarkovTransitionFamily A)
    (hFDD : HasMarkovFiniteDimensionalLaws (μ.map path) Z (Λ ∘ₘ (μ.map x₀)) M)
    (hC : ∀ x, HasMarkovFiniteDimensionalLaws (C x) Z (Λ x) M) :
    HasCondDistrib path x₀ C μ := by
  have hXm : AEMeasurable x₀ μ := (hStart.comp_aemeasurable hp).congr hInitial
  let _ : IsProbabilityMeasure (μ.map x₀) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map path) := (Measure.isProbabilityMeasure_map_iff hp).2 inferInstance
  have hMix := hasMarkovFiniteDimensionalLaws_initialMixture (μ.map x₀) C Λ Z hZ M
    (Eventually.of_forall hC)
  have hFixedMix (t : ℝ≥0) : (fun f => read (Z t f)) =ᵐ[C ∘ₘ (μ.map x₀)] fun f => f t :=
    Measure.ae_comp_of_ae_ae (measurableSet_eq_fun (hRead.comp (hZ t)) (ContinuousMap.measurable_eval t))
      (Eventually.of_forall fun x => hFixed x t)
  have hEq := measure_eq_of_common_markovFDD_readout
    (μ.map path) (C ∘ₘ (μ.map x₀)) Z Z hZ hZ read hRead hActual hFixedMix _ M hFDD hMix
  exact hasCondDistrib_of_pathMixture μ x₀ path hp C start hStart hInitial hSupport hEq

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
