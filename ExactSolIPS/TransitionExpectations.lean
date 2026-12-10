module

public import ExactSolIPS.Model
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ExactSolIPS

noncomputable section

/-- The open carrier in Definition 1.1 is Borel, including infinite endpoints. -/
theorem Interval.measurableSet_carrier (I : Interval) : MeasurableSet I.carrier := by
  change MeasurableSet ((fun x : ℝ => (x : EReal)) ⁻¹' Ioo I.lower I.upper)
  exact continuous_coe_real_ereal.measurable measurableSet_Ioo

/-- The ambient-state version of the interior scalar transition kernel. The
exterior rows are Dirac rows and are only used to define a Markov kernel on the
ambient state type. -/
def ScalarTransitions.markovKernel {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ≥0) : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) := by
  classical
  refine ⟨fun z => if z 0 ∈ I.carrier then p.transition t z else Measure.dirac z, ?_⟩
  exact (Measure.measurable_of_measurable_coe _ (p.transitionMeasurable t)).ite
    (measurable_pi_apply (0 : Fin 1) I.measurableSet_carrier) Measure.measurable_dirac

@[simp]
theorem ScalarTransitions.markovKernel_apply {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (t : ℝ≥0) (z : Fin 1 → ℝ) (hz : z 0 ∈ I.carrier) :
    p.markovKernel t z = p.transition t z := by
  classical
  change (if z 0 ∈ I.carrier then p.transition t z else Measure.dirac z) = _
  simp only [hz, ite_true]

instance {I : Interval} {C : Coefficients} (p : ScalarTransitions I C) (t : ℝ≥0) :
    IsMarkovKernel (p.markovKernel t) := by
  classical
  constructor
  intro z
  change IsProbabilityMeasure (if z 0 ∈ I.carrier then p.transition t z else Measure.dirac z)
  split_ifs with hz
  · have heq : z = (fun _ => z 0) := by
      ext i
      rw [Fin.eq_zero i]
    simpa only [← heq] using p.transitionProbability t (z 0) hz
  · infer_instance

private theorem indicator_comp {Ω S : Type*} (Y : Ω → S) (A : Set S) :
    (fun ω => A.indicator (fun _ => (1 : ℝ)) (Y ω)) =
      (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext ω
  by_cases h : Y ω ∈ A <;> simp [indicator, h]

/-- Identifying conditional expectations for indicators identifies the
restricted future marginal on every past event. -/
theorem map_restrict_eq_kernel_of_condExp_indicator
    {Ω S : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω} [MeasurableSpace S]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {Y : Ω → S} (hY : Measurable[mΩ] Y) (κ : Kernel[m] Ω S) [IsMarkovKernel κ]
    (hEvent : ∀ B : Set S, MeasurableSet B →
      (condExp m μ ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ)))) =ᵐ[μ]
        (fun ω => (κ ω B).toReal))
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (@Measure.map Ω S mΩ _ Y (μ.restrict A)) = @Measure.bind Ω S m _ ((μ.restrict A).trim hm) κ := by
  ext B hB
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  calc
    ((@Measure.map Ω S mΩ _ Y (μ.restrict A)) B).toReal =
        ∫ ω in A, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [Measure.map_apply hY hB, integral_indicator_const 1 (hY hB), smul_eq_mul, mul_one]
      rfl
    _ = ∫ ω in A, condExp m μ ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) ω ∂μ := by
      symm
      exact setIntegral_condExp hm ((integrable_const _).indicator (hY hB)) hA
    _ = ∫ ω in A, (κ ω B).toReal ∂μ := by
      apply setIntegral_congr_ae (hm A hA)
      filter_upwards [hEvent B hB] with ω hω
      exact fun _ => hω
    _ = ((@Measure.bind Ω S m _ ((μ.restrict A).trim hm) κ) B).toReal := by
      rw [integral_trim hm (κ.measurable_coe hB).ennreal_toReal.stronglyMeasurable,
        integral_toReal (κ.measurable_coe hB).aemeasurable
          (ae_of_all _ fun ω => measure_lt_top (κ ω) B),
        Measure.bind_apply hB κ.aemeasurable]

/-- An integral version of the deterministic-time Markov property for
integrable test functions, obtained from the indicator version. -/
theorem condExp_eq_integral_of_indicator
    {Ω S E : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {Y : Ω → S} (hY : Measurable[mΩ] Y) (κ : Kernel[m] Ω S) [IsMarkovKernel κ]
    (hEvent : ∀ B : Set S, MeasurableSet B →
      (condExp m μ ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ)))) =ᵐ[μ]
        (fun ω => (κ ω B).toReal))
    {f : S → E} (hf : StronglyMeasurable f) (hf_int : Integrable (fun ω => f (Y ω)) μ) :
    (condExp m μ (fun ω => f (Y ω))) =ᵐ[μ]
      (fun ω => ∫ y, f y ∂κ ω) := by
  have hpush {A : Set Ω} (hA : MeasurableSet[m] A) :=
    map_restrict_eq_kernel_of_condExp_indicator (mΩ := mΩ) (m := m) (μ := μ) hm hY κ hEvent hA
  have hInt {A : Set Ω} (hA : MeasurableSet[m] A) :
      Integrable f (@Measure.bind Ω S m _ ((μ.restrict A).trim hm) κ) := by
    rw [← hpush hA, integrable_map_measure hf.aestronglyMeasurable hY.aemeasurable]
    exact hf_int.integrableOn
  have hTrim : Integrable f (@Measure.bind Ω S m _ (μ.trim hm) κ) := by
    simpa only [Measure.restrict_univ] using hInt (A := univ) MeasurableSet.univ
  have hInner : StronglyMeasurable[m] (fun ω => ∫ y, f y ∂κ ω) := hf.integral_kernel
  have hInnerInt : Integrable (fun ω => ∫ y, f y ∂κ ω) μ := by
    apply integrable_of_integrable_trim hm
    rw [Measure.comp_eq_comp_const_apply] at hTrim
    simpa only [Kernel.const_apply] using hTrim.integral_comp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun _ _ _ => hInnerInt.integrableOn)
    (fun A hA _ => ?_) hInner.aestronglyMeasurable
  calc
    ∫ ω in A, (∫ y, f y ∂κ ω) ∂μ =
        ∫ ω, (∫ y, f y ∂κ ω) ∂((μ.restrict A).trim hm) :=
      integral_trim hm hInner
    _ = ∫ y, f y ∂(@Measure.bind Ω S m _ ((μ.restrict A).trim hm) κ) := by
      have h := hInt hA
      rw [Measure.comp_eq_comp_const_apply] at h
      rw [Measure.comp_eq_comp_const_apply]
      simpa only [Kernel.const_apply] using (Kernel.integral_comp h).symm
    _ = ∫ y, f y ∂((@Measure.map Ω S mΩ _ Y (μ.restrict A))) := by rw [hpush hA]
    _ = ∫ ω in A, f (Y ω) ∂μ := integral_map hY.aemeasurable hf.aestronglyMeasurable

/-- The indicator law carried by `HasTransitions` gives the polynomial and
other integrable transition tests in §3. The path stays in the physical
interval on the common event provided by the scalar process law. -/
theorem HasTransitions.scalar_condExp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Interval} {C : Coefficients}
    {P : Process Ω 1} (p : ScalarTransitions I C) (hP : HasTransitions P p.transition)
    (hInterior : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 ∈ I.carrier) (s t : ℝ≥0)
    {f : (Fin 1 → ℝ) → E} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω => f (P.path (s + t) ω)) P.law) :
    condExp (P.filtration s) P.law (fun ω => f (P.path (s + t) ω)) =ᵐ[P.law]
      (fun ω => ∫ y, f y ∂(p.transition t (P.path s ω))) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let κ : Kernel[P.filtration s] Ω (Fin 1 → ℝ) :=
    (p.markovKernel t).comap (P.path s) (P.adapted s).measurable
  have hκ (ω : Ω) : κ ω = p.markovKernel t (P.path s ω) := rfl
  have hκae : ∀ᵐ ω ∂P.law, κ ω = p.transition t (P.path s ω) := by
    filter_upwards [hInterior] with ω hω using by rw [hκ, p.markovKernel_apply t _ (hω s)]
  refine (condExp_eq_integral_of_indicator (P.filtration.le s)
    ((P.adapted (s + t)).measurable.mono (P.filtration.le (s + t)) le_rfl) κ
    (fun B hB => ?_) hf hf_int).trans ?_
  · rw [← indicator_comp]
    refine (hP s t B hB).trans ?_
    filter_upwards [hκae] with ω hω using by rw [hω]
  · filter_upwards [hκae] with ω hω using by rw [hω]

/-- The Markov law and the deterministic start give the one-time marginal. -/
theorem HasTransitions.scalar_marginal {Ω : Type*} [MeasurableSpace Ω]
    {I : Interval} {C : Coefficients} {P : Process Ω 1}
    (p : ScalarTransitions I C) (hP : HasTransitions P p.transition)
    {x : ℝ} (hx : x ∈ I.carrier) (hStart : ∀ᵐ ω ∂P.law, P.path 0 ω 0 = x)
    (t : ℝ≥0) :
    Measure.map (P.path t) P.law = p.transition t (fun _ => x) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let : IsProbabilityMeasure (p.transition t (fun _ => x)) := p.transitionProbability t x hx
  have hMeas : Measurable (P.path t) :=
    (P.adapted t).measurable.mono (P.filtration.le t) le_rfl
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hIndicator := hP 0 t A hA
  rw [zero_add, indicator_comp] at hIndicator
  calc
    (Measure.map (P.path t) P.law A).toReal =
        ∫ ω, ((P.path t) ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P.law := by
      rw [Measure.map_apply hMeas hA, integral_indicator_const 1 (hMeas hA), smul_eq_mul, mul_one]
      rfl
    _ = ∫ ω, condExp (P.filtration 0) P.law
        (((P.path t) ⁻¹' A).indicator (fun _ => (1 : ℝ))) ω ∂P.law := by
      exact (integral_condExp (P.filtration.le 0)).symm
    _ = ∫ ω, (p.transition t (P.path 0 ω) A).toReal ∂P.law :=
      integral_congr_ae hIndicator
    _ = (p.transition t (fun _ => x) A).toReal := by
      calc
        _ = ∫ _ : Ω, (p.transition t (fun _ => x) A).toReal ∂P.law := by
          refine integral_congr_ae ?_
          filter_upwards [hStart] with ω hω
          have heq : P.path 0 ω = (fun _ => x) := by
            ext i
            rw [Fin.eq_zero i]
            exact hω
          rw [heq]
        _ = _ := by simp

end
end ExactSolIPS
