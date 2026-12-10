module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonIndependence
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws

/-! Finite evaluation laws determine a continuous path law. These
identities also apply to processes with the same initial and Markov laws. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Finite-dimensional evaluation distributions determine the law on
the Borel space of continuous paths, including pathwise events. -/
theorem measure_eq_of_finite_evaluations_eq
    {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
    [BorelSpace E] (P Q : Measure C(T, E)) [IsFiniteMeasure P]
    (h : ∀ I : Finset T, P.map (fun f (i : I) => f i.val) = Q.map (fun f (i : I) => f i.val)) :
    P = Q := by
  let obs (f : C(T, E)) (t : T) := f t
  have hObs : Measurable obs := Measurable.of_eval ContinuousMap.measurable_eval
  let marg (I : Finset T) := P.map (fun f (i : I) => f i.val)
  letI (I : Finset T) : IsFiniteMeasure (marg I) := by dsimp [marg]; infer_instance
  have hProj (M : Measure C(T, E)) (I : Finset T) :
      (M.map obs).map (I.restrict (π := fun _ : T => E)) = M.map (fun f (i : I) => f i.val) :=
    Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply i.val) hObs
  have hP : IsProjectiveLimit (P.map obs) marg := hProj P
  have hQ : IsProjectiveLimit (Q.map obs) marg := fun I => (hProj Q I).trans (h I).symm
  have hLaw := hP.unique hQ
  have hComap : (inferInstance : MeasurableSpace C(T, E)) =
      MeasurableSpace.comap obs inferInstance := by
    simpa only [MeasurableSpace.comap_id,id_eq,obs] using comap_continuousMap_eq_comap_evaluations
      (id : C(T, E) → C(T, E))
  ext D hD
  have hD' : MeasurableSet[MeasurableSpace.comap obs inferInstance] D := hComap ▸ hD
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD'
  rw [← Measure.map_apply hObs hS, hLaw, Measure.map_apply hObs hS]

section Markov

variable {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]

/-- The checked chronological cylinder laws determine every finite joint
evaluation distribution, including unordered finite sets of times. -/
theorem map_finite_evaluations_eq_of_markov_finite_laws
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, Measurable (X t))
    (Y : ℝ≥0 → Ξ → A) (hY : ∀ t, Measurable (Y t))
    (init : Measure A) (K : MarkovTransitionFamily A)
    (hμ : HasMarkovFiniteDimensionalLaws μ X init K)
    (hν : HasMarkovFiniteDimensionalLaws ν Y init K)
    (I : Finset ℝ≥0) :
    μ.map (fun ω (i : I) => X i.val ω) = ν.map (fun ω (i : I) => Y i.val ω) := by
  classical
  let Xeval (ω : Ω) (i : I) := X i.val ω
  let Yeval (ω : Ξ) (i : I) := Y i.val ω
  have hXm : Measurable Xeval := Measurable.of_eval fun i => hX i.val
  have hYm : Measurable Yeval := Measurable.of_eval fun i => hY i.val
  change μ.map Xeval = ν.map Yeval
  apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨U,hU,rfl⟩
    have hUm : ∀ i : I, MeasurableSet (U i) := fun i => hU i (mem_univ _)
    let V (r : ℝ≥0) := if hr : r ∈ I then U ⟨r,hr⟩ else univ
    have hVm (r : ℝ≥0) : MeasurableSet (V r) := by
      by_cases hr : r ∈ I
      · simpa only [V,dite_eq_left hr] using hUm ⟨r,hr⟩
      · simp only [V,dite_eq_right hr,MeasurableSet.univ]
    let ts := I.sort (· ≤ ·)
    let t := I.sup id
    have hts : ts.Pairwise (· ≤ ·) := I.pairwise_sort _
    have hMem (r : ℝ≥0) : r ∈ ts ↔ r ∈ I := by simp only [ts,Finset.mem_sort]
    have ht : ∀ r ∈ ts, r ≤ t := fun r hr =>
      Finset.le_sup (f := id) ((hMem r).mp hr)
    have hEvent (p : ℝ≥0 → A) :
        (fun i : I => p i.val) ∈ univ.pi U ↔ ∀ r ∈ ts, p r ∈ V r := by
      simp only [Set.mem_pi, mem_univ, forall_const]
      refine ⟨fun h r hr => ?_,fun h i => ?_⟩
      · have hr' : r ∈ I := (hMem r).mp hr
        simpa only [V,dite_eq_left hr'] using h ⟨r,hr'⟩
      · simpa only [V,dite_eq_left i.property] using h i.val ((hMem i.val).mpr i.property)
    have hPreX : Xeval ⁻¹' (univ.pi U) = markovCylinder X ts V := by
      ext ω
      exact hEvent (fun r => X r ω)
    have hPreY : Yeval ⁻¹' (univ.pi U) = markovCylinder Y ts V := by
      ext ω
      exact hEvent (fun r => Y r ω)
    rw [Measure.map_apply hXm (MeasurableSet.univ_pi hUm),Measure.map_apply hYm (MeasurableSet.univ_pi hUm),
      hPreX,hPreY]
    have hK := (hμ ts hts t ht V hVm).trans (hν ts hts t ht V hVm).symm
    have hMass := congrArg (fun ρ : Measure A => ρ univ) hK
    simpa only [Measure.map_apply (hX t) MeasurableSet.univ,
      Measure.map_apply (hY t) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using hMass
  · rw [Measure.map_apply hXm MeasurableSet.univ,Measure.map_apply hYm MeasurableSet.univ]
    simp only [preimage_univ,measure_univ]

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- The same initial law and the same full natural-filtration transition
family give equal joint evaluation laws on arbitrary finite time sets. -/
theorem map_finite_evaluations_eq_of_common_natural_markov
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (Y : ℝ≥0 → Ξ → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (hInit : μ.map (X 0) = ν.map (Y 0)) (K : MarkovTransitionFamily A)
    (hμ : HasNaturalMarkovProperty μ X hX K)
    (hν : HasNaturalMarkovProperty ν Y hY K)
    (I : Finset ℝ≥0) :
    μ.map (fun ω (i : I) => X i.val ω) = ν.map (fun ω (i : I) => Y i.val ω) := by
  apply map_finite_evaluations_eq_of_markov_finite_laws μ ν X (fun t => (hX t).measurable)
    Y (fun t => (hY t).measurable) (ν.map (Y 0)) K _ _ I
  · exact hasMarkovFiniteDimensionalLaws_of_earlier_event μ _ K
      (Filtration.natural X hX) X (fun t => (Filtration.stronglyAdapted_natural hX t).measurable)
      hInit (fun s t hst A hA => natural_markov_future_law μ K X hX hμ s t hst A hA)
  · exact hasMarkovFiniteDimensionalLaws_of_earlier_event ν _ K
      (Filtration.natural Y hY) Y (fun t => (Filtration.stronglyAdapted_natural hY t).measurable)
      rfl (fun s t hst A hA => natural_markov_future_law ν K Y hY hν s t hst A hA)

/-- Compare the physical continuous path laws of two processes on possibly
different sample spaces. Agreement of measurable typed observations at
each deterministic time and of their initial and Markov laws suffices. -/
theorem map_continuousPath_eq_of_common_natural_markov
    {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
    [BorelSpace E] (time : T ↪ ℝ≥0)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (F : Ω → C(T, E)) (G : Ξ → C(T, E)) (hF : Measurable F) (hG : Measurable G)
    (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (Y : ℝ≥0 → Ξ → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ)
    (hEqX : ∀ t : T, (fun ω => φ (X (time t) ω)) =ᵐ[μ] (fun ω => F ω t))
    (hEqY : ∀ t : T, (fun ω => φ (Y (time t) ω)) =ᵐ[ν] (fun ω => G ω t))
    (hInit : μ.map (X 0) = ν.map (Y 0)) (K : MarkovTransitionFamily A)
    (hμ : HasNaturalMarkovProperty μ X hX K)
    (hν : HasNaturalMarkovProperty ν Y hY K) :
    μ.map F = ν.map G := by
  apply measure_eq_of_finite_evaluations_eq (μ.map F) (ν.map G)
  intro I
  let J := I.map time
  let toJ (i : I) : J := ⟨time i.val, Finset.mem_map_of_mem time i.property⟩
  let obs (x : J → A) (i : I) := φ (x (toJ i))
  have hm : Measurable obs := Measurable.of_eval fun i => hφ.comp (measurable_pi_apply (toJ i))
  have hLaw := map_finite_evaluations_eq_of_common_natural_markov μ ν X hX Y hY hInit K hμ hν J
  have he := congrArg (fun ρ : Measure (J → A) => ρ.map obs) hLaw
  have hXm : Measurable (fun x (i : J) => X i.val x) := Measurable.of_eval fun i => (hX i.val).measurable
  have hYm : Measurable (fun x (i : J) => Y i.val x) := Measurable.of_eval fun i => (hY i.val).measurable
  rw [Measure.map_map hm hXm,Measure.map_map hm hYm] at he
  have heX : (fun ω (i : I) => φ (X (time i.val) ω)) =ᵐ[μ] fun ω i => F ω i.val :=
    (ae_all_iff.mpr fun i : I => hEqX i.val).mono fun _ h => funext h
  have heY : (fun ω (i : I) => φ (Y (time i.val) ω)) =ᵐ[ν] fun ω i => G ω i.val :=
    (ae_all_iff.mpr fun i : I => hEqY i.val).mono fun _ h => funext h
  have hEval : Measurable (fun (f : C(T, E)) (i : I) => f i.val) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  rw [Measure.map_map hEval hF,Measure.map_map hEval hG]
  exact (Measure.map_congr heX).symm.trans (he.trans (Measure.map_congr heY))

/-- Two continuous path laws agree if their measurable typed observations
have the same initial law and Markov transitions, and give the physical
evaluations almost surely at each deterministic time. This works for a
finite segment by embedding its time domain into the nonnegative reals. -/
theorem measure_eq_of_common_natural_markov_observations
    {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
    [BorelSpace E] (time : T ↪ ℝ≥0)
    (μ : Measure C(T, E)) [IsProbabilityMeasure μ]
    (ν : Measure C(T, E)) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → C(T, E) → A) (hX : ∀ t, StronglyMeasurable (X t))
    (Y : ℝ≥0 → C(T, E) → A) (hY : ∀ t, StronglyMeasurable (Y t))
    (φ : A → E) (hφ : Measurable φ)
    (hEqX : ∀ t : T, (fun f => φ (X (time t) f)) =ᵐ[μ] (fun f => f t))
    (hEqY : ∀ t : T, (fun f => φ (Y (time t) f)) =ᵐ[ν] (fun f => f t))
    (hInit : μ.map (X 0) = ν.map (Y 0)) (K : MarkovTransitionFamily A)
    (hμ : HasNaturalMarkovProperty μ X hX K)
    (hν : HasNaturalMarkovProperty ν Y hY K) :
    μ = ν := by
  simpa only [Measure.map_id] using map_continuousPath_eq_of_common_natural_markov
    time μ ν id id measurable_id measurable_id X hX Y hY φ hφ hEqX hEqY hInit K hμ hν

end Markov

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
