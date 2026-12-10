module

public import InterlacingDiffusions.Kernel.EntranceHistoryInitial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobAmbient
import Mathlib.Tactic

/-! Entrance-history readouts on the actual physical carrier. A typed strict
interior observation can agree only almost surely at each positive time with
the physical process; no strict-carrier or regulator claim is made at zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Conditional laws in all positive shifted histories identify the law in
the entire positive history. Integrability and measurability are explicit. -/
theorem condExp_entranceHistory_of_shifted
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℝ≥0 → Ω → E)
    (hX : ∀ t, StronglyMeasurable (X t)) (s : ℝ≥0) (hs : 0 < s)
    (F G : Ω → ℝ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hGm : AEStronglyMeasurable[entranceHistorySpace X s] G μ)
    (hshift : ∀ e : ℝ≥0, 0 < e → e ≤ s →
      μ[F | Filtration.natural (fun u => X (e+u)) (fun u => hX (e+u)) (s-e)] =ᵐ[μ] G) :
    μ[F | entranceHistorySpace X s] =ᵐ[μ] G := by
  apply condExp_iSup_of_finite_intersections μ
    (fun r : Ioc (0 : ℝ≥0) s => (inferInstance : MeasurableSpace E).comap (X r.val))
    (fun r => (hX r.val).measurable.comap_le) F G hF hG hGm
  intro I V hV
  obtain ⟨e,he,hes,heI⟩ := exists_positive_le_finite_history hs I
  let N := Filtration.natural (fun u => X (e+u)) (fun u => hX (e+u))
  have hset : MeasurableSet[N (s-e)] (⋂ r ∈ I, V r) := by
    apply Finset.measurableSet_biInter
    intro r hr
    have hm := (Filtration.stronglyAdapted_natural (fun u => hX (e+u)) (r.val-e)).mono
      (N.mono (tsub_le_tsub_right r.property.2 e))
    have hm' : StronglyMeasurable[N (s-e)] (X r.val) := by
      simpa only [add_tsub_cancel_of_le (heI r hr)] using hm
    exact hm'.measurable.comap_le _ (hV r hr)
  calc
    (∫ ω in ⋂ r ∈ I, V r, G ω ∂μ) = ∫ ω in ⋂ r ∈ I, V r, μ[F | N (s-e)] ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hshift e he hes).symm)
    _ = ∫ ω in ⋂ r ∈ I, V r, F ω ∂μ := setIntegral_condExp (N.le _) hF hset

section Ambient
variable {Ω A B E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace E] [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
  [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]

omit [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
  [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E] in
/-- Literal physical upper entrance marginal at every positive time. -/
theorem entranceHistory_ambient_marginal
    (μ : Measure Ω) (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (Q : MarkovTransitionFamily B) (Λ : Kernel A B) [IsMarkovKernel Λ]
    (φ : B → A) (hφ : Measurable φ) (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (X : ℝ≥0 → Ω → E) (ι : A → E) (hι : Measurable ι)
    (hEq : ∀ t : ℝ≥0, 0 < t → ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (t : ℝ≥0) (ht : 0 < t) : μ.map (X t) = (ν t).map ι := by
  rw [← Measure.map_congr (hEq t ht)]
  rw [← Measure.map_map hι (hφ.comp (hZ t))]
  exact congrArg (fun η : Measure A => η.map ι)
    (entranceHistory_observed_marginal μ ν hν Q Λ φ hφ hsupport Z hZ hFDD t ht)

/-- Actual physical upper conditional kernel in the whole positive past.
The inverse r is used only at the current state, which agrees almost surely
with the included strict interior observation at each positive time. -/
theorem entranceHistory_ambient_markov
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hTyped : ∀ t, StronglyMeasurable (φ ∘ Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (ι : A → E) (hι : Measurable ι) (r : E → A) (hr : Measurable r)
    (hLeft : Function.LeftInverse r ι)
    (hEq : ∀ t : ℝ≥0, 0 < t → ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t)
    (f : E → ℝ) (hf : Measurable f) (C : ℝ≥0) (hC : ∀ a, ‖f a‖ ≤ (C : ℝ)) :
    μ[(fun ω => f (X t ω)) | entranceHistorySpace X s] =ᵐ[μ]
      fun ω => ∫ a, f (ι a) ∂P.kernel s t (r (X s ω)) := by
  let G := fun ω => ∫ a, f (ι a) ∂P.kernel s t (r (X s ω))
  have hfA : Measurable (fun a => f (ι a)) := hf.comp hι
  have hgK : StronglyMeasurable (fun a => ∫ b, f (ι b) ∂P.kernel s t a) := hfA.stronglyMeasurable.integral_kernel
  have hFi : Integrable (fun ω => f (X t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hX t).measurable) C (fun _ => hC _)
  have hGi : Integrable G μ := markov_bounded_integrable μ G
    (hgK.measurable.comp (hr.comp (hX s).measurable)) C
    (fun _ => markov_kernel_integral_bound _ _ C (fun _ => hC _) _)
  have hGm : AEStronglyMeasurable[entranceHistorySpace X s] G μ :=
    (hgK.comp_measurable (hr.comp (measurable_entranceHistorySpace_current X s hs))).aestronglyMeasurable
  apply condExp_entranceHistory_of_shifted μ X hX s hs _ G hFi hGi hGm
  intro e he hes
  have hM := entranceHistory_shifted_natural_markov μ ν hν P Q Λ φ hφ hsupport hintertwine Z hZ hTyped hFDD e he
  have hh := ambient_markov_condExp_of_ae_observation μ (fun u => X (e+u)) (fun u => hX (e+u))
    (fun u => φ ∘ Z (e+u)) (fun u => hTyped (e+u)) ι hι r hr hLeft
    (fun u => hEq (e+u) (by positivity)) (entranceShiftTransitions P e) hM
    (s-e) (t-e) (tsub_le_tsub_right hst e) f hf C hC
  simpa only [entranceShiftTransitions,add_tsub_cancel_of_le hes,add_tsub_cancel_of_le (hes.trans hst)] using hh

/-- Full latent-state posterior given every actual positive upper history
observation. A lower row or the whole lower array is obtained by a measurable
readout of the latent state; no conditional independence is assumed. -/
theorem entranceHistory_ambient_posterior
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ≥0 → Measure A)
    (hν : ∀ e : ℝ≥0, 0 < e → IsProbabilityMeasure (ν e))
    (P : MarkovTransitionFamily A) (Q : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ] (φ : B → A) (hφ : Measurable φ)
    (hsupport : ∀ a, ∀ᵐ b ∂Λ a, φ b = a)
    (hintertwine : ∀ s t, 0 < s → s ≤ t → Λ ∘ₖ P.kernel s t = Q.kernel s t ∘ₖ Λ)
    (Z : ℝ≥0 → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z (fun e => Λ ∘ₘ ν e) Q)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (ι : A → E) (hι : Measurable ι) (r : E → A) (hr : Measurable r)
    (hLeft : Function.LeftInverse r ι)
    (hEq : ∀ t : ℝ≥0, 0 < t → ι ∘ φ ∘ Z t =ᵐ[μ] X t)
    (s : ℝ≥0) (hs : 0 < s) (f : B → ℝ) (hf : Measurable f)
    (C : ℝ≥0) (hC : ∀ b, ‖f b‖ ≤ (C : ℝ)) :
    μ[(fun ω => f (Z s ω)) | entranceHistorySpace X s] =ᵐ[μ]
      fun ω => ∫ b, f b ∂Λ (r (X s ω)) := by
  let G := fun ω => ∫ b, f b ∂Λ (r (X s ω))
  have hgK : StronglyMeasurable (fun a => ∫ b, f b ∂Λ a) := hf.stronglyMeasurable.integral_kernel
  have hFi : Integrable (fun ω => f (Z s ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hZ s)) C (fun _ => hC _)
  have hBound (a : A) : ‖∫ b, f b ∂Λ a‖ ≤ (C : ℝ) := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := Λ a) (Eventually.of_forall hC)
  have hGi : Integrable G μ := markov_bounded_integrable μ G
    (hgK.measurable.comp (hr.comp (hX s).measurable)) C (fun _ => hBound _)
  have hGm : AEStronglyMeasurable[entranceHistorySpace X s] G μ :=
    (hgK.comp_measurable (hr.comp (measurable_entranceHistorySpace_current X s hs))).aestronglyMeasurable
  apply condExp_entranceHistory_of_shifted μ X hX s hs _ G hFi hGi hGm
  intro e he hes
  let := hν e he
  have hi : ∀ u v, u ≤ v → Λ ∘ₖ (entranceShiftTransitions P e).kernel u v =
      (entranceShiftTransitions Q e).kernel u v ∘ₖ Λ := by
    intro u v huv
    exact hintertwine (e+u) (e+v) (by positivity) (by simpa only [add_comm] using add_le_add_left huv e)
  have hh := ambient_fibre_posterior_of_ae_observation μ (ν e) (fun u => X (e+u)) (fun u => hX (e+u))
    (fun u => Z (e+u)) (fun u => hZ (e+u)) φ hφ ι hι r hr hLeft
    (fun u => hEq (e+u) (by positivity)) (entranceShiftTransitions P e) (entranceShiftTransitions Q e)
    Λ hsupport hi (hFDD e he) (s-e) f hf C hC
  simpa only [add_tsub_cancel_of_le hes] using hh

end Ambient
end InterlacingDiffusions
