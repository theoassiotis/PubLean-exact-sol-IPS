module

public import InterlacingDiffusions.Stochastic.FiniteHorizonBayesMartingale
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Move the terminal martingale density inside an actual Lebesgue time
integral of a bounded adapted observation. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Fubini and the earlier-event Bayes identity transfer a bounded adapted
generator test on the whole deterministic time window. The observation
may already include a measurable stopped-prefix indicator. -/
theorem integral_time_terminalDensity_eq_integral_weighted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (W f : ℝ≥0 → Ω → ℝ) (hW : Martingale W ℱ P)
    (hWa : Measurable (Function.uncurry W)) (hf : StronglyAdapted ℱ f)
    (hfa : Measurable (Function.uncurry f))
    (T : ℝ≥0) (hWT : 0 ≤ᵐ[P] W T)
    (C : ℝ≥0) (hC : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖f t ω‖ ≤ (C : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (W T ω))
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), f r.toNNReal ω) Q ∧
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω*f r.toNNReal ω) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), f r.toNNReal ω) ∂Q) =
        ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), W r.toNNReal ω*f r.toNNReal ω) ∂P := by
  intro Q
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))
  let F (q : ℝ × Ω) := f q.1.toNNReal q.2
  let G (q : ℝ × Ω) := W q.1.toNNReal q.2*f q.1.toNNReal q.2
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  have hmap : Measurable (fun q : ℝ × Ω => (q.1.toNNReal,q.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hFm : Measurable F := hfa.comp hmap
  have hGm : Measurable G := (hWa.comp hmap).mul hFm
  have hTime : ∀ᵐ r ∂μ, r.toNNReal ≤ T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (Real.toNNReal_le_iff_le_coe).mpr hr.2
  have hF : Integrable F (μ.prod Q) := by
    apply Integrable.of_bound hFm.aestronglyMeasurable (C : ℝ)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hFm.norm measurable_const)).mpr
    exact hTime.mono fun r hr => hQabs.ae_le (hC r.toNNReal hr)
  have hNonneg (t : ℝ≥0) (ht : t ≤ T) : 0 ≤ᵐ[P] W t := by
    filter_upwards [condExp_nonneg (m := ℱ t) hWT,hW.condExp_ae_eq ht] with ω h₀ h
    exact h ▸ h₀
  have hMean (t : ℝ≥0) (ht : t ≤ T) : (∫ ω, W t ω ∂P) = ∫ ω, W T ω ∂P := by
    simpa only [setIntegral_univ] using hW.setIntegral_eq ht (s := univ) MeasurableSet.univ
  have hGi (t : ℝ≥0) (ht : t ≤ T) : Integrable (fun ω => W t ω*f t ω) P :=
    (hW.integrable t).mul_bdd ((hf t).mono (ℱ.le t)).aestronglyMeasurable (hC t ht)
  have hG : Integrable G (μ.prod P) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).mpr
    refine ⟨hTime.mono fun r hr => hGi r.toNNReal hr,?_⟩
    apply (integrable_const ((C : ℝ)*(∫ ω, W T ω ∂P))).mono_nonneg
      hGm.norm.aestronglyMeasurable.integral_prod_right'
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _)
    filter_upwards [hTime] with r hr
    let t := r.toNNReal
    change (∫ ω, ‖W t ω*f t ω‖ ∂P) ≤ _
    calc
      _ ≤ ∫ ω, (C : ℝ)*W t ω ∂P := by
        apply integral_mono_ae (hGi t hr).norm ((hW.integrable t).const_mul _)
        filter_upwards [hNonneg t hr,hC t hr] with ω hw hfw
        simp only [norm_mul,Real.norm_of_nonneg hw]
        rw [mul_comm (W t ω)]
        exact mul_le_mul_of_nonneg_right hfw hw
      _ = _ := by rw [integral_const_mul,hMean t hr]
  refine ⟨hF.integral_prod_right,hG.integral_prod_right,?_⟩
  change (∫ ω, (∫ r, F (r,ω) ∂μ) ∂Q) = ∫ ω, (∫ r, G (r,ω) ∂μ) ∂P
  rw [← integral_prod_symm F hF,← integral_prod_symm G hG,integral_prod F hF,integral_prod G hG]
  apply integral_congr_ae
  filter_upwards [hTime] with r hr
  simpa only [Q,F,G,setIntegral_univ] using
    setIntegral_terminalDensity_eq_weight_at_time hW hr hWT (hf r.toNNReal)
      (hC r.toNNReal hr) (A := univ) MeasurableSet.univ

end InterlacingDiffusions.Stochastic
