import InterlacingDiffusions.Stochastic.WeightedIntervalPushBayes

/-! Stopped Dynkin tests under a terminal martingale density. Optional tests
at earlier-event stopping times transfer the actual generator compensator. -/

open Filter Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

/-- An ordinary time integral through a finite stopped prefix remains
adapted in the original filtration, including off the full-measure chart. -/
theorem stoppedTestIntegral_stronglyAdapted {g : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyProgressive F g) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyAdapted F (fun t ω => ∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ), g r.toNNReal ω) := by
  intro t
  let : MeasurableSpace Ω := F t
  have hstop : Measurable (fun ω => min t (ρ ω)) := by
    have hτ : IsStoppingTime F (fun ω => ((min t (ρ ω) : ℝ≥0) : WithTop ℝ≥0)) := by
      simpa only [WithTop.coe_min] using (isStoppingTime_const F t).min hρ
    have hh := hτ.measurable_of_le (i := t) (fun ω => WithTop.coe_le_coe.mpr (min_le_left _ _))
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, Function.comp_def] using hh.untopA
  have hm (r : ℝ) : min r.toNNReal t ∈ Iic t := mem_Iic.mpr (min_le_right _ _)
  let q (p : ℝ × Ω) : Iic t × Ω := (⟨min p.1.toNNReal t, hm p.1⟩, p.2)
  have hq : Measurable q :=
    (((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk).prodMk
      measurable_snd
  have hmask : MeasurableSet {p : ℝ × Ω | p.1 ∈
        Ioc (0 : ℝ) ((min t (ρ p.2) : ℝ≥0) : ℝ)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst
        (NNReal.continuous_coe.measurable.comp (hstop.comp measurable_snd)))
  have hFubini := (((hg t).measurable.comp hq).indicator hmask).stronglyMeasurable.integral_prod_left'
    (μ := (volume : Measure ℝ))
  convert hFubini using 1
  funext ω
  have he (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ)) :
      min r.toNNReal t = r.toNNReal :=
    min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_left _ _))
  symm
  change (∫ r, ({p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) ((min t (ρ p.2) : ℝ≥0) : ℝ)}.indicator
        (fun p => g (q p).1 p.2)) (r,ω) ∂volume) =
      (∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ), g r.toNNReal ω)
  have hind (r : ℝ) :
      ({p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) ((min t (ρ p.2) : ℝ≥0) : ℝ)}.indicator
        (fun p => g (q p).1 p.2)) (r,ω) =
      (Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ)).indicator (fun r => g r.toNNReal ω) r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ)
    · have hm : (r, ω) ∈ {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) ((min t (ρ p.2) : ℝ≥0) : ℝ)} := hr
      rw [indicator_of_mem hm, indicator_of_mem hr]
      change g (min r.toNNReal t) ω = _
      rw [he r hr]
    · have hm : (r, ω) ∉ {p : ℝ × Ω | p.1 ∈ Ioc (0 : ℝ) ((min t (ρ p.2) : ℝ≥0) : ℝ)} := hr
      rw [indicator_of_notMem hm, indicator_of_notMem hr]
  simp only [hind, integral_indicator measurableSet_Ioc]

/-- Bayes for a genuine bounded stopped weighted Dynkin test, using the
same terminal density for the endpoint and the stopped time compensator. -/
theorem terminalDensity_stopped_test_mean
    (W f g : ℝ≥0 → Ω → ℝ) (hW : Martingale W F μ)
    (hWp : IsStronglyProgressive F W) (hf : IsStronglyProgressive F f) (hg : IsStronglyProgressive F g)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hWT : 0 ≤ᵐ[μ] W T)
    (hWr : ∀ᵐ ω ∂μ, ContinuousWithinAt (fun s => W s ω) (Ici (ρ ω)) (ρ ω))
    (Cf Cg Cw : ℝ≥0)
    (hCf : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖f t ω‖ ≤ (Cf : ℝ))
    (hCg : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖g t ω‖ ≤ (Cg : ℝ))
    (hCw : ∀ᵐ ω ∂μ, ‖W (ρ ω) ω‖ ≤ (Cw : ℝ))
    (hMean : (∫ ω, W (ρ ω) ω * f (ρ ω) ω - W 0 ω * f 0 ω -
      (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), W r.toNNReal ω * g r.toNNReal ω) ∂μ) = 0) :
    let ν := μ.withDensity (fun ω => ENNReal.ofReal (W T ω))
    Integrable (fun ω => f (ρ ω) ω - f 0 ω -
      (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω)) ν ∧
      (∫ ω, f (ρ ω) ω - f 0 ω -
        (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) ∂ν) = 0 := by
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have hAbs : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  have hFobs : StronglyMeasurable[hρ.measurableSpace] (fun ω => f (ρ ω) ω) := by
    have he : stoppedValue f (fun ω => (ρ ω : WithTop ℝ≥0)) = (fun ω => f (ρ ω) ω) := by
      funext ω
      simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact (measurable_stoppedValue hf hρ).stronglyMeasurable
  have hWobs : StronglyMeasurable[hρ.measurableSpace] (fun ω => W (ρ ω) ω) := by
    have he : stoppedValue W (fun ω => (ρ ω : WithTop ℝ≥0)) = (fun ω => W (ρ ω) ω) := by
      funext ω
      simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact (measurable_stoppedValue hWp hρ).stronglyMeasurable
  have hIn := hρ.measurableSpace_le_of_le (n := T)
    (fun ω => WithTop.coe_le_coe.mpr (hρT ω))
  have hFr := hCf.mono fun ω h => h (ρ ω) le_rfl
  have hF₀ := hCf.mono fun ω h => h 0 bot_le
  have hFT := integral_terminalDensity_eq_weight_at_rightContinuous_stop W hW ρ hρ T hρT hWT
    hWr _ hFobs Cf hFr
  have hF0 := setIntegral_terminalDensity_eq_weight_at_time hW (show (0 : ℝ≥0) ≤ T from bot_le)
    hWT (hf.stronglyAdapted 0) hF₀ (A := univ) MeasurableSet.univ
  have hFν : Integrable (fun ω => f (ρ ω) ω) ν :=
    Integrable.of_bound (hFobs.mono hIn).aestronglyMeasurable Cf (hAbs.ae_le hFr)
  have hF0ν : Integrable (f 0) ν :=
    Integrable.of_bound ((hf.stronglyAdapted 0).mono (F.le 0)).aestronglyMeasurable Cf
      (hAbs.ae_le hF₀)
  have hWf : Integrable (fun ω => W (ρ ω) ω * f (ρ ω) ω) μ := by
    apply Integrable.of_bound ((hWobs.mul hFobs).mono hIn).aestronglyMeasurable (Cw * Cf : ℝ)
    filter_upwards [hCw, hFr] with ω hw hfω
    change ‖W (ρ ω) ω * f (ρ ω) ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hw hfω (norm_nonneg _) Cw.coe_nonneg
  have hWf0 : Integrable (fun ω => W 0 ω * f 0 ω) μ :=
    (hW.integrable 0).mul_bdd ((hf.stronglyAdapted 0).mono (F.le 0)).aestronglyMeasurable hF₀
  obtain ⟨hTimeν, hTimeμ, hTimeEq⟩ :=
    integral_time_terminalDensity_eq_integral_stopped_weighted W g hW hWp hg ρ hρ T hρT hWT Cg hCg
  simp only [setIntegral_univ] at hF0
  refine ⟨(hFν.sub hF0ν).sub hTimeν, ?_⟩
  change (∫ ω, (((fun ω => f (ρ ω) ω) - f 0) -
    (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω)) ω ∂ν) = 0
  rw [integral_sub' (hFν.sub hF0ν) hTimeν, integral_sub' hFν hF0ν]
  change ((∫ ω, f (ρ ω) ω ∂ν) - (∫ ω, f 0 ω ∂ν)) -
    (∫ ω, (∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), g r.toNNReal ω) ∂ν) = 0
  rw [hFT, hF0, hTimeEq]
  change (∫ ω, (((fun ω => W (ρ ω) ω * f (ρ ω) ω) - (fun ω => W 0 ω * f 0 ω)) -
    (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), W r.toNNReal ω * g r.toNNReal ω)) ω ∂μ) = 0 at hMean
  rwa [integral_sub' (hWf.sub hWf0) hTimeμ, integral_sub' hWf hWf0] at hMean

/-- The earlier-event martingale identity follows from optional tests at
subprefix stopping times. This retains the exact terminal tilted law. -/
theorem terminalDensity_stopped_test_martingale
    (W f g : ℝ≥0 → Ω → ℝ) (hW : Martingale W F μ)
    (hWp : IsStronglyProgressive F W) (hf : IsStronglyProgressive F f) (hg : IsStronglyProgressive F g)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hWT : 0 ≤ᵐ[μ] W T)
    (hWr : ∀ᵐ ω ∂μ, ∀ s ≤ ρ ω, ContinuousWithinAt (fun t => W t ω) (Ici s) s)
    (Cf Cg Cw : ℝ≥0)
    (hCf : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖f t ω‖ ≤ (Cf : ℝ))
    (hCg : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖g t ω‖ ≤ (Cg : ℝ))
    (hCw : ∀ᵐ ω ∂μ, ∀ t ≤ ρ ω, ‖W t ω‖ ≤ (Cw : ℝ))
    (hMean : ∀ σ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ ρ ω) →
      (∫ ω, W (σ ω) ω * f (σ ω) ω - W 0 ω * f 0 ω -
        (∫ r in Ioc (0 : ℝ) (σ ω : ℝ), W r.toNNReal ω * g r.toNNReal ω) ∂μ) = 0) :
    Martingale (fun t ω => f (min t (ρ ω)) ω - f 0 ω -
      (∫ r in Ioc (0 : ℝ) ((min t (ρ ω) : ℝ≥0) : ℝ), g r.toNNReal ω)) F
      (μ.withDensity (fun ω => ENNReal.ofReal (W T ω))) := by
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (W T ω))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable T) hWT]
    exact ENNReal.ofReal_ne_top)
  let Y (σ : Ω → ℝ≥0) (ω : Ω) := f (σ ω) ω - f 0 ω -
    ∫ r in Ioc (0 : ℝ) (σ ω : ℝ), g r.toNNReal ω
  let U (t : ℝ≥0) := Y (fun ω => min t (ρ ω))
  have hOpt (σ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
      (hσρ : ∀ ω, σ ω ≤ ρ ω) :
      Integrable (Y σ) ν ∧ (∫ ω, Y σ ω ∂ν) = 0 :=
    terminalDensity_stopped_test_mean W f g hW hWp hf hg σ hσ T
      (fun ω => (hσρ ω).trans (hρT ω)) hWT (hWr.mono fun ω h => h _ (hσρ ω))
      Cf Cg Cw
      (hCf.mono fun ω h t ht => h t (ht.trans (hσρ ω)))
      (hCg.mono fun ω h t ht => h t (ht.trans (hσρ ω)))
      (hCw.mono fun ω h => h _ (hσρ ω)) (hMean σ hσ hσρ)
  have hStopped : StronglyAdapted F (fun t ω => f (min t (ρ ω)) ω) := by
    have he : stoppedProcess f (fun ω => (ρ ω : WithTop ℝ≥0)) =
        fun t ω => f (min t (ρ ω)) ω := by
      funext t ω
      simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact (hf.stoppedProcess hρ).stronglyAdapted
  have hUa : StronglyAdapted F U := fun t =>
    ((hStopped t).sub ((hf.stronglyAdapted 0).mono (F.mono bot_le))).sub
      (stoppedTestIntegral_stronglyAdapted hg ρ hρ t)
  have hEt (t : ℝ≥0) : Integrable (U t) ν ∧ (∫ ω, U t ω ∂ν) = 0 := by
    apply hOpt
    · simpa only [WithTop.coe_min] using (isStoppingTime_const F t).min hρ
    · exact fun ω => min_le_right _ _
  refine ⟨hUa, fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hEt t).1
    (fun _ _ _ => (hEt s).1.integrableOn) ?_ (hUa s).aestronglyMeasurable
  intro A hA _
  classical
  let τ := A.piecewise (fun _ => t) (fun _ => s)
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := by
    have he : (fun ω => (τ ω : WithTop ℝ≥0)) =
        A.piecewise (fun _ => (t : WithTop ℝ≥0)) (fun _ => (s : WithTop ℝ≥0)) := by
      funext ω
      by_cases hw : ω ∈ A <;> simp [τ, Set.piecewise, hw]
    rw [he]
    exact (isStoppingTime_const F t).piecewise_of_le (isStoppingTime_const F s)
      (fun _ => WithTop.coe_le_coe.mpr hst) (fun _ => le_rfl) hA
  let σ (ω : Ω) := min (τ ω) (ρ ω)
  have hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
    simpa only [σ, WithTop.coe_min] using hτ.min hρ
  have hMeanσ := (hOpt σ hσ (fun _ => min_le_right _ _)).2
  have hRead : Y σ = A.piecewise (U t) (U s) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [Y, σ, τ, U, Set.piecewise, hw]
  have hAm := F.le s A hA
  rw [hRead, integral_piecewise hAm (hEt t).1.integrableOn (hEt s).1.integrableOn] at hMeanσ
  have hSplit := integral_add_compl hAm (hEt s).1
  linarith only [hMeanσ, hSplit, (hEt s).2]

#print axioms stoppedTestIntegral_stronglyAdapted
#print axioms terminalDensity_stopped_test_mean
#print axioms terminalDensity_stopped_test_martingale

end ExactSolIPS
