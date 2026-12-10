module

public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural

/-! The physical upper transition and the chamber observation preserve
the original upper natural Markov law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A physical Markov transition formula gives the natural Markov law
of the typed observations, including when a physical path visits a regular
wall at a random time. The transition acts on the chamber, and its
physical image is the transition occurring in the raw formula. -/
theorem hasNaturalMarkovProperty_of_physical_observation
    {Ω E A : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (observe : E → A) (hObserve : Measurable observe)
    (val : A → E) (hInv : LeftInverse observe val)
    (hTyped : ∀ t, StronglyMeasurable (observe ∘ X t))
    (K : MarkovTransitionFamily A)
    (hPhysical : ∀ (s t : ℝ≥0), s ≤ t → ∀ (f : E → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ z, ‖f z‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
          fun ω => ∫ z, f (val z) ∂K.kernel s t (observe (X s ω))) :
    HasNaturalMarkovProperty μ (fun t => observe ∘ X t) hTyped K := by
  let Y (t : ℝ≥0) := observe ∘ X t
  intro s t hst f hf R hBound
  let 𝒢 := Filtration.natural Y hTyped
  let ℱ := Filtration.natural X hX
  have hLe : 𝒢 s ≤ ℱ s := by
    dsimp only [𝒢,ℱ]
    rw [Filtration.natural_eq_comap,Filtration.natural_eq_comap]
    let read (p : Iic s → E) (u : Iic s) := observe (p u)
    have hm : Measurable read := Measurable.of_eval fun u => hObserve.comp (measurable_pi_apply u)
    exact MeasurableSpace.comap_le_comap_of_eq_comp read hm rfl
  have he := hPhysical s t hst (f ∘ observe) (hf.comp hObserve) R (fun z => hBound (observe z))
  have hVal (z : A) : observe (val z) = z := hInv z
  have hRaw : μ[(fun ω => f (Y t ω)) | ℱ s] =ᵐ[μ]
      fun ω => ∫ z, f z ∂K.kernel s t (Y s ω) := by
    simpa only [Function.comp_apply,hVal,Y,ℱ] using he
  let G (ω : Ω) := ∫ z, f z ∂K.kernel s t (Y s ω)
  have hG : StronglyMeasurable[𝒢 s] G :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable
      (Filtration.stronglyAdapted_natural hTyped s).measurable
  have hGi : Integrable G μ :=
    markov_bounded_integrable μ G (hG.measurable.mono (𝒢.le s) le_rfl) R
      (fun ω => markov_kernel_integral_bound (K.kernel s t) f R hBound (Y s ω))
  calc
    μ[(fun ω => f (Y t ω)) | 𝒢 s] =ᵐ[μ] μ[μ[(fun ω => f (Y t ω)) | ℱ s] | 𝒢 s] :=
      (condExp_condExp_of_le hLe (ℱ.le s)).symm
    _ =ᵐ[μ] μ[G | 𝒢 s] := condExp_congr_ae hRaw
    _ =ᵐ[μ] G := EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝒢.le s) hG hGi)

/-- A typed chamber Markov law gives the original physical transition
against the entire physical past. Agreement with the chamber is needed
almost surely at each deterministic time. Finite observed cylinders
then give the raw-history conditional expectation, including paths
that reach a reflecting endpoint at a random time. -/
theorem physical_markov_of_typed_observation
    {Ω E A : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (observe : E → A) (hObserve : Measurable observe) (val : A → E) (hVal : Measurable val)
    (hTyped : ∀ t, StronglyMeasurable (observe ∘ X t))
    (hPhysical : ∀ t, (fun ω => val (observe (X t ω))) =ᵐ[μ] X t)
    (K : MarkovTransitionFamily A)
    (hMarkov : HasNaturalMarkovProperty μ (fun t => observe ∘ X t) hTyped K) :
    ∀ (s t : ℝ≥0), s ≤ t → ∀ (f : E → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ z, ‖f z‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
          fun ω => ∫ z, f (val z) ∂K.kernel s t (observe (X s ω)) := by
  intro s t hst f hf R hBound
  let Y (u : ℝ≥0) := observe ∘ X u
  let h := f ∘ val
  have hh : Measurable h := hf.comp hVal
  let G (ω : Ω) := ∫ z, h z ∂K.kernel s t (Y s ω)
  have hGK : StronglyMeasurable (fun x => ∫ z, h z ∂K.kernel s t x) :=
    hh.stronglyMeasurable.integral_kernel
  have hGi : Integrable G μ := markov_bounded_integrable μ G
    (hGK.measurable.comp (hTyped s).measurable) R
    (fun ω => markov_kernel_integral_bound (K.kernel s t) h R (fun a => hBound (val a)) (Y s ω))
  have hXi : Integrable (fun ω => f (X t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hX t).measurable) R (fun ω => hBound (X t ω))
  have hYi : Integrable (fun ω => h (Y t ω)) μ :=
    markov_bounded_integrable μ _ (hh.comp (hTyped t).measurable) R (fun ω => hBound (val (Y t ω)))
  let ℱ := Filtration.natural X hX
  let 𝒢 := Filtration.natural Y hTyped
  have hObs : Measurable[ℱ s] (Y s) :=
    hObserve.comp (Filtration.stronglyAdapted_natural hX s).measurable
  have hGm : AEStronglyMeasurable[ℱ s] G μ :=
    (hGK.comp_measurable hObs).aestronglyMeasurable
  apply condExp_natural_of_finite_intersections μ X hX s (fun ω => f (X t ω)) G hXi hGi hGm
  intro J v hv
  obtain ⟨ts,_,hBefore,U,hU,hevent⟩ := observation_intersection_eq_markovCylinder X s J v hv
  rw [hevent]
  let C := markovCylinder Y ts (fun u => val ⁻¹' U u)
  have hC : MeasurableSet[𝒢 s] C := by
    have he : C = ⋂ u ∈ ts.toFinset, Y u ⁻¹' (val ⁻¹' U u) := by
      ext ω
      simp [C,markovCylinder,mem_ofPred_eq,mem_iInter,List.mem_toFinset,mem_preimage]
    rw [he]
    apply Finset.measurableSet_biInter
    intro u hu
    have had := (Filtration.stronglyAdapted_natural hTyped u).measurable
    exact 𝒢.mono (hBefore u (List.mem_toFinset.mp hu)) _ (had (hVal (hU u)))
  have hFin : ∀ᵐ ω ∂μ, ∀ u : ts.toFinset, val (Y u.val ω) = X u.val ω :=
    ae_all_iff.mpr fun u : ts.toFinset => hPhysical u.val
  have hCeq : markovCylinder X ts U =ᵐ[μ] C := by
    filter_upwards [hFin] with ω he
    apply propext
    simp only [markovCylinder,mem_ofPred_eq,mem_preimage,C]
    exact forall₂_congr fun u hu => by rw [he ⟨u,List.mem_toFinset.mpr hu⟩]
  have hFuture : (fun ω => h (Y t ω)) =ᵐ[μ] fun ω => f (X t ω) :=
    (hPhysical t).mono fun _ he => congrArg f he
  have hCE := hMarkov s t hst h hh R (fun z => hBound (val z))
  rw [Measure.restrict_congr_set hCeq]
  symm
  calc
    (∫ ω in C, f (X t ω) ∂μ) = ∫ ω in C, h (Y t ω) ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hFuture.symm)
    _ = ∫ ω in C, μ[(fun ω => h (Y t ω)) | 𝒢 s] ω ∂μ :=
      (setIntegral_condExp (𝒢.le s) hYi hC).symm
    _ = ∫ ω in C, G ω ∂μ := integral_congr_ae (ae_restrict_of_ae hCE)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
