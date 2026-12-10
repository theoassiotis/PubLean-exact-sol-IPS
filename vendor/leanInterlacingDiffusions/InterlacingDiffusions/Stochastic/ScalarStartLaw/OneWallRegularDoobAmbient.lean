module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov

/-! Markov and posterior readouts for the literal ambient observations
of a continuous regular-wall joint position law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- Transport the bounded-test observation law to the literal ambient
process. The inclusion agrees with the ambient observation at each fixed
time. Its sample paths may nevertheless leave the included carrier. -/
theorem ambient_markov_condExp_of_ae_observation
    {Ω A E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (ι : A → E) (hι : Measurable ι) (r : E → A) (hr : Measurable r)
    (hLeft : Function.LeftInverse r ι) (hEq : ∀ t, ι ∘ Z t =ᵐ[μ] X t)
    (K : MarkovTransitionFamily A) (hMarkov : HasNaturalMarkovProperty μ Z hZ K)
    (s t : ℝ≥0) (hst : s ≤ t) (f : E → ℝ) (hf : Measurable f)
    (C : ℝ≥0) (hC : ∀ e, ‖f e‖ ≤ (C : ℝ)) :
    μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
      fun ω => ∫ a, f (ι a) ∂K.kernel s t (r (X s ω)) := by
  let fA : A → ℝ := f ∘ ι
  let gA : A → ℝ := fun a => ∫ a', fA a' ∂K.kernel s t a
  let g : Ω → ℝ := gA ∘ r ∘ X s
  have hfA : Measurable fA := hf.comp hι
  have hgA : StronglyMeasurable gA := hfA.stronglyMeasurable.integral_kernel
  have hFi : Integrable (fun ω => f (X t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hX t).measurable) C (fun ω => hC _)
  have hGi : Integrable g μ :=
    markov_bounded_integrable μ g (hgA.measurable.comp (hr.comp (hX s).measurable)) C
      (fun ω => markov_kernel_integral_bound (K.kernel s t) fA C
        (fun a => hC (ι a)) (r (X s ω)))
  have hGm : AEStronglyMeasurable[Filtration.natural X hX s] g μ :=
    (hgA.comp_measurable (hr.comp ((Filtration.stronglyAdapted_natural hX s).measurable))).aestronglyMeasurable
  change μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ] g
  apply condExp_natural_of_finite_intersections μ X hX s _ g hFi hGi hGm
  intro J v hv
  obtain ⟨ts,hts,hBefore,U,hU,hEvent⟩ := observation_intersection_eq_markovCylinder X s J v hv
  rw [hEvent]
  let UC : ℝ≥0 → Set A := fun u => ι ⁻¹' U u
  have hFinite : ∀ (us : List ℝ≥0), ∀ᵐ ω ∂μ, ∀ u ∈ us, ι (Z u ω) = X u ω := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      filter_upwards [hEq u, ih] with ω he hi q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact hi q hq
  have hCylEq : markovCylinder X ts U =ᵐ[μ] markovCylinder Z ts UC := by
    filter_upwards [hFinite ts] with ω he
    simp only [markovCylinder, mem_ofPred_eq, UC, mem_preimage]
    apply propext
    exact forall₂_congr (fun u hu => by rw [he u hu])
  have hRestrict := Measure.restrict_congr_set hCylEq
  rw [hRestrict]
  let Γ := markovCylinder Z ts UC
  have hΓ : MeasurableSet[Filtration.natural Z hZ s] Γ := by
    have he : Γ = ⋂ u ∈ ts.toFinset, Z u ⁻¹' UC u := by
      ext ω
      simp only [Γ, markovCylinder, mem_ofPred_eq, mem_iInter, List.mem_toFinset, mem_preimage]
    rw [he]
    apply Finset.measurableSet_biInter
    intro u hu
    have hu' : u ≤ s := hBefore _ (List.mem_toFinset.mp hu)
    exact ((((Filtration.stronglyAdapted_natural hZ u).measurable).mono
      ((Filtration.natural Z hZ).mono hu') le_rfl) (hι (hU u)))
  have heG : g =ᵐ[μ] gA ∘ Z s := by
    filter_upwards [hEq s] with ω he
    simp only [g, Function.comp_apply] at he ⊢
    rw [← he, hLeft]
  have heF : (fun ω => f (X t ω)) =ᵐ[μ] fA ∘ Z t := by
    filter_upwards [hEq t] with ω he
    exact congrArg f he.symm
  change (∫ ω in Γ, g ω ∂μ) = ∫ ω in Γ, f (X t ω) ∂μ
  rw [integral_congr_ae (ae_restrict_of_ae heG), integral_congr_ae (ae_restrict_of_ae heF)]
  have hCond := hMarkov s t hst fA hfA C (fun a => hC (ι a))
  have hFAi : Integrable (fA ∘ Z t) μ :=
    markov_bounded_integrable μ _ (hfA.comp (hZ t).measurable) C (fun ω => hC _)
  have hInt := setIntegral_condExp ((Filtration.natural Z hZ).le s) hFAi hΓ
  exact (integral_congr_ae (ae_restrict_of_ae hCond)).symm.trans hInt


/-- The normalized link gives the conditional latent law given the full
literal ambient observation history. Each deterministic ambient observation
agrees almost surely with the embedded observation used in the link. -/
theorem ambient_fibre_posterior_of_ae_observation
    {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (φ : B → A) (hφ : Measurable φ) (ι : A → E) (hι : Measurable ι)
    (r : E → A) (hr : Measurable r) (hLeft : Function.LeftInverse r ι)
    (hEq : ∀ t, ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) Q)
    (t : ℝ≥0) (f : B → ℝ) (hf : Measurable f)
    (C : ℝ≥0) (hC : ∀ b, ‖f b‖ ≤ (C : ℝ)) :
    μ[(fun ω => f (Z t ω)) | Filtration.natural X hX t] =ᵐ[μ]
      fun ω => ∫ b, f b ∂Λ (r (X t ω)) := by
  let gA : A → ℝ := fun a => ∫ b, f b ∂Λ a
  let g : Ω → ℝ := gA ∘ r ∘ X t
  have hgA : StronglyMeasurable gA := hf.stronglyMeasurable.integral_kernel
  have hFi : Integrable (fun ω => f (Z t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hZ t)) C (fun ω => hC _)
  have hGbound (a : A) : ‖gA a‖ ≤ (C : ℝ) := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Λ a) (Eventually.of_forall hC)
  have hGi : Integrable g μ :=
    markov_bounded_integrable μ g (hgA.measurable.comp (hr.comp (hX t).measurable)) C
      (fun ω => hGbound _)
  have hGm : AEStronglyMeasurable[Filtration.natural X hX t] g μ :=
    (hgA.comp_measurable (hr.comp ((Filtration.stronglyAdapted_natural hX t).measurable))).aestronglyMeasurable
  change μ[(fun ω => f (Z t ω)) | Filtration.natural X hX t] =ᵐ[μ] g
  apply condExp_natural_of_finite_intersections μ X hX t _ g hFi hGi hGm
  intro J v hv
  obtain ⟨ts,hts,hBefore,U,hU,hEvent⟩ := observation_intersection_eq_markovCylinder X t J v hv
  rw [hEvent]
  let UC : ℝ≥0 → Set A := fun u => ι ⁻¹' U u
  have hUC (u : ℝ≥0) : MeasurableSet (UC u) := hι (hU u)
  have hFinite : ∀ (us : List ℝ≥0), ∀ᵐ ω ∂μ, ∀ u ∈ us, ι (φ (Z u ω)) = X u ω := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      filter_upwards [hEq u, ih] with ω he hi q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact hi q hq
  let Γ := markovCylinder (fun u ω => φ (Z u ω)) ts UC
  have hCylEq : markovCylinder X ts U =ᵐ[μ] Γ := by
    filter_upwards [hFinite ts] with ω he
    simp only [markovCylinder, mem_ofPred_eq, UC, Γ, mem_preimage]
    apply propext
    exact forall₂_congr (fun u hu => by rw [he u hu])
  rw [Measure.restrict_congr_set hCylEq]
  have heG : g =ᵐ[μ] gA ∘ φ ∘ Z t := by
    filter_upwards [hEq t] with ω he
    simp only [g, Function.comp_apply] at he ⊢
    rw [← he, hLeft]
  rw [integral_congr_ae (ae_restrict_of_ae heG)]
  have hLatent := markovFunctions_finite_link_law μ ν P Q Λ hφ hsupport
    hintertwine Z hFDD ts hts t hBefore UC hUC
  have hObs := markovFunctions_finite_observed_law μ ν P Q Λ hφ hsupport
    hintertwine Z hZ hFDD ts hts t hBefore UC hUC
  have hMap : (μ.restrict Γ).map (Z t) =
      Λ ∘ₘ (μ.restrict Γ).map (φ ∘ Z t) := hLatent.trans (congrArg (Λ ∘ₘ ·) hObs).symm
  have hIntF : Integrable f (Λ ∘ₘ (μ.restrict Γ).map (φ ∘ Z t)) :=
    markov_bounded_integrable _ f hf C hC
  change (∫ ω, gA ((φ ∘ Z t) ω) ∂μ.restrict Γ) = ∫ ω, f (Z t ω) ∂μ.restrict Γ
  rw [← integral_map_of_stronglyMeasurable (hZ t) hf.stronglyMeasurable, hMap,
    ← integral_map_of_stronglyMeasurable (hφ.comp (hZ t)) hgA]
  rw [Measure.comp_eq_comp_const_apply] at hIntF ⊢
  exact (Kernel.integral_comp hIntF).symm


/-- Deterministic kernel projection gives the actual projected Markov law
in the natural filtration generated by the projected positions. -/
theorem HasNaturalMarkovProperty.project
    {Ω A B : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Q : MarkovTransitionFamily A) (hLaw : HasNaturalMarkovProperty μ Z hZ Q)
    (φ : A → B) (hφ : Measurable φ)
    (hY : ∀ t, StronglyMeasurable (φ ∘ Z t)) (P : MarkovTransitionFamily B)
    (hProj : ∀ s t, s ≤ t →
      Kernel.deterministic φ hφ ∘ₖ Q.kernel s t = P.kernel s t ∘ₖ Kernel.deterministic φ hφ) :
    HasNaturalMarkovProperty μ (fun t => φ ∘ Z t) hY P := by
  let F := Filtration.natural Z hZ
  have hAdapt (t : ℝ≥0) : Measurable[F t] (φ ∘ Z t) :=
    hφ.comp (Filtration.stronglyAdapted_natural hZ t).measurable
  apply hasNaturalMarkovProperty_of_earlier_event μ F _ hY hAdapt P
  intro s t hst E hE
  rw [← Measure.map_map hφ (hZ t).measurable, ← Measure.map_map hφ (hZ s).measurable,
    natural_markov_future_law μ Q Z hZ hLaw s t hst E hE,
    ← Measure.deterministic_comp_eq_map hφ, ← Measure.deterministic_comp_eq_map hφ,
    Measure.comp_assoc, hProj s t hst, ← Measure.comp_assoc]

end InterlacingDiffusions
