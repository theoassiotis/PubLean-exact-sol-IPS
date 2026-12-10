import IntrinsicLevyDynkinConsumer
import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion

/-! Bounded stopped intrinsic dynamics approximate the exact deterministic
bracket-rate martingale, including its compensator and filtration. -/

open Filter Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private theorem boundedAmplitudeExit (Y : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted F Y) (hc : ∀ ω, Continuous (fun t => Y t ω)) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
      (∀ n ω, τ n ω ≤ (n+1 : ℝ≥0)) ∧
      (∀ ω T, ∀ᶠ n in atTop, T < τ n ω) ∧
      ∀ n ω, Y 0 ω = 0 → ∀ t, ‖Y (min t (τ n ω)) ω‖ ≤ (n+1:ℝ) := by
  let q (n : ℕ) (t : ℝ≥0) (ω : Ω) := (n+1:ℝ) - ‖Y t ω‖
  let τ (n : ℕ) (ω : Ω) := boundedClosedExitTime (q n) (n+1) ω
  have hqc (n : ℕ) (ω : Ω) : Continuous (fun t => q n t ω) := continuous_const.sub (hc ω).norm
  refine ⟨τ,fun n => boundedClosedExitTime_isStoppingTime_of_continuous F (q n)
    (fun t => stronglyMeasurable_const.sub (ha t).norm) (hqc n) (n+1),?_,?_,?_⟩
  · exact fun n ω => boundedClosedExitTime_le (q n) (n+1) ω
  · intro ω T
    obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_bound_of_continuousOn
      (hc ω).continuousOn
    obtain ⟨k,hk⟩ := exists_nat_gt (max D (T:ℝ))
    filter_upwards [eventually_ge_atTop k] with n hn
    have hkn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hnD : D < (n:ℝ) := ((le_max_left _ _).trans_lt hk).trans_le hkn
    have hTn : T < (n+1:ℝ≥0) := by
      exact_mod_cast ((le_max_right _ _).trans_lt hk).trans ((hkn.trans_lt (by
        norm_num : (n:ℝ) < (n:ℝ)+1)))
    by_contra h
    have he := (boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous
      (q n) (n+1) T hTn ω (hqc n ω)).mp (le_of_not_gt h)
    rw [closedPrefixEvent_iff (q n) T ω (hqc n ω)] at he
    obtain ⟨r,hr,hqr⟩ := he
    have hb := hD r ⟨bot_le,hr⟩
    dsimp only [q] at hqr
    linarith
  · intro n ω h0 t
    by_cases he : τ n ω = 0
    · rw [he, min_zero, h0, norm_zero]
      positivity
    have hpos : 0 < τ n ω := pos_iff_ne_zero.mpr he
    have hm : MapsTo (fun t => q n t ω) (Ico 0 (τ n ω)) (Ici 0) :=
      fun t ht => (boundedClosedExitTime_before (q n) (n+1) ω t ht.2).le
    have hq : 0 ≤ q n (min t (τ n ω)) ω := by
      apply hm.closure_left (hqc n ω) isClosed_Ici
      rw [closure_Ico hpos.ne]
      exact ⟨bot_le,min_le_right _ _⟩
    exact sub_nonneg.mp hq

private theorem stoppedProcess_coeClock (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) :
    stoppedProcess X (fun ω => (τ ω : WithTop ℝ≥0)) = fun t ω => X (min t (τ ω)) ω := by
  funext t ω
  change X (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA ω = _
  rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- A deterministic-rate intrinsic local martingale gives a scalar Dynkin
identity on all earlier events, using ordinary bounded stopping and
the finite-grid martingale argument. -/
theorem intrinsicConstantBracket_dynkin
    (hM : IsLocalMartingale μ F M) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) (hM0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (k : ℝ≥0)
    (hComp : IsLocalMartingale μ F (fun t ω => M t ω * M t ω - (k:ℝ)*(t:ℝ)))
    (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[F 0] N)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B D E : ℝ≥0)
    (hf₀ : ∀ x, ‖f x‖ ≤ (B : ℝ))
    (hf₁ : ∀ x, ‖deriv f x‖ ≤ (D : ℝ)) (hf₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) (U : Set Ω) (hU : MeasurableSet[F s] U) :
    (∫ ω in U, f (M t ω) - f (M s ω) ∂μ) =
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ),
        iteratedDeriv 2 f (M r.toNNReal ω) * (k : ℝ)) ∂μ) := by
  obtain ⟨Y,hYa,hYc,hYM⟩ := exists_everywhereContinuous_adapted_version
    (fun N _ => hNull N) hMa hMc 0
  have hY0 : ∀ᵐ ω ∂μ, Y 0 ω = 0 := by
    filter_upwards [hYM, hM0] with ω he h0
    rw [he 0,h0]
  have hYLoc : IsLocalMartingale μ F Y :=
    hM.congr_indistinguishable hNull (hYM.mono fun _ h t => (h t).symm)
  let V (u : ℝ≥0) (ω : Ω) := Y u ω * Y u ω - (k:ℝ)*(u:ℝ)
  have hVLoc : IsLocalMartingale μ F V := by
    apply hComp.congr_indistinguishable hNull
    filter_upwards [hYM] with ω h u
    simp only [V,h u]
  have hVa : StronglyAdapted F V := fun u =>
    ((hYa u).mul (hYa u)).sub stronglyMeasurable_const
  have hVc (ω : Ω) : Continuous (fun u => V u ω) :=
    ((hYc ω).mul (hYc ω)).sub (continuous_const.mul NNReal.continuous_coe)
  obtain ⟨τ,hτ,hCap,hCof,hMag⟩ := boundedAmplitudeExit Y hYa hYc
  let Z (n : ℕ) (u : ℝ≥0) (ω : Ω) := Y (min u (τ n ω)) ω
  let A (n : ℕ) (u : ℝ≥0) (ω : Ω) := (k:ℝ)*((min u (τ n ω) : ℝ≥0):ℝ)
  let c (n : ℕ) (ω : Ω) (r : ℝ) := (Iic ((τ n ω : ℝ≥0) : ℝ)).indicator (fun _ => (k:ℝ)) r
  have hZStop (n : ℕ) : stoppedProcess Y (fun ω => (τ n ω : WithTop ℝ≥0)) = Z n :=
    stoppedProcess_coeClock Y (τ n)
  have hVStop (n : ℕ) : stoppedProcess V (fun ω => (τ n ω : WithTop ℝ≥0)) =
      (fun u => Z n u * Z n u - A n u) := stoppedProcess_coeClock V (τ n)
  have hZc (n : ℕ) (ω : Ω) : Continuous (fun u => Z n u ω) :=
    (hYc ω).comp (continuous_id.min continuous_const)
  have hZb (n : ℕ) : ∀ᵐ ω ∂μ, ∀ u, ‖Z n u ω‖ ≤ (n+1:ℝ) :=
    hY0.mono fun ω h => hMag n ω h
  have hZa (n : ℕ) : StronglyAdapted F (Z n) := hZStop n ▸ hYa.stoppedProcess hYc (hτ n)
  have hZ (n : ℕ) : Martingale (Z n) F μ := by
    have hL := hYLoc.stoppedProcess_of_ae_continuous_paths (ae_of_all _ hYc) hNull (hτ n)
    rw [hZStop] at hL
    exact hL.martingale_of_uniform_bound (hZa n) (n+1) (hZb n)
  have hZA (n : ℕ) : Martingale (fun u => Z n u * Z n u - A n u) F μ := by
    have hL := hVLoc.stoppedProcess_of_ae_continuous_paths (ae_of_all _ hVc) hNull (hτ n)
    rw [hVStop] at hL
    apply hL.martingale_of_uniform_bound (hVStop n ▸ hVa.stoppedProcess hVc (hτ n))
      ((n+1:ℝ)^2+(k:ℝ)*(n+1))
    filter_upwards [hZb n] with ω hz u
    change ‖Z n u ω * Z n u ω - A n u ω‖ ≤ _
    have hA₀ : 0 ≤ A n u ω := by dsimp [A]; positivity
    have hA₁ : A n u ω ≤ (k:ℝ)*(n+1) := by
      dsimp only [A]
      gcongr
      exact_mod_cast (min_le_right u (τ n ω)).trans (hCap n ω)
    have hZ₁ : ‖Z n u ω * Z n u ω‖ ≤ (n+1:ℝ)^2 := by
      rw [norm_mul,pow_two]
      exact mul_le_mul (hz u) (hz u) (norm_nonneg _) ((norm_nonneg _).trans (hz u))
    exact (norm_sub_le _ _).trans (add_le_add hZ₁ (by simpa only [Real.norm_of_nonneg hA₀] using hA₁))
  have hRateBound (n : ℕ) (ω : Ω) (r : ℝ) : 0 ≤ c n ω r ∧ c n ω r ≤ (k:ℝ) := by
    by_cases h : r ∈ Iic ((τ n ω : ℝ≥0) : ℝ)
    · simp only [c,indicator_of_mem h,k.coe_nonneg,le_rfl,and_self]
    · simp only [c,indicator_of_notMem h,le_rfl,k.coe_nonneg,and_self]
  have hRateI (n : ℕ) (ω : Ω) (u v : ℝ) : IntervalIntegrable (c n ω) volume u v := by
    have hm : Measurable (c n ω) := measurable_const.indicator measurableSet_Iic
    apply (intervalIntegrable_const (c := (k : ℝ))).mono_fun hm.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      have h := hRateBound n ω r
      change ‖c n ω r‖ ≤ ‖(k : ℝ)‖
      simpa only [Real.norm_of_nonneg h.1,Real.norm_of_nonneg k.coe_nonneg] using h.2
  have hRateEq (n : ℕ) (ω : Ω) (u : ℝ≥0) : A n u ω = timeIntegralPrimitive (c n ω) u := by
    change _ = ∫ r in Ioc (0 : ℝ) (u : ℝ), (Iic ((τ n ω : ℝ≥0) : ℝ)).indicator (fun _ => (k:ℝ)) r
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (le_min u.coe_nonneg (τ n ω).coe_nonneg)]
    simp only [A,NNReal.coe_min,sub_zero,smul_eq_mul,mul_comm]
  have hZb' (n : ℕ) : ∀ᵐ ω ∂μ, ∀ u, ‖Z n u ω‖ ≤ ((n+1 : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using (hZb n)
  have hD (n : ℕ) := boundedIntrinsicMartingale_dynkin (hZ n) (hZA n)
    (ae_of_all _ (hZc n)) (n+1) (hZb' n) (c n) (ae_of_all _ (hRateEq n)) (ae_of_all _ (hRateI n))
    k (ae_of_all _ (hRateBound n)) f hf D E hf₁ hf₂ s t hst U hU
  let L (n : ℕ) (ω : Ω) := f (Z n t ω) - f (Z n s ω)
  let R (n : ℕ) (ω : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (Z n r.toNNReal ω) * c n ω r
  have hLm (n : ℕ) : AEStronglyMeasurable (L n) μ :=
    ((hf.continuous.comp_stronglyMeasurable ((hZa n t).mono (F.le t))).sub
      (hf.continuous.comp_stronglyMeasurable ((hZa n s).mono (F.le s)))).aestronglyMeasurable
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    have hmτ : Measurable (τ n) := by
      have hh := (hτ n).measurable'.untopD (d := (0 : ℝ≥0))
      simpa only [WithTop.untopD_coe] using hh
    have hmRate : Measurable (Function.uncurry (fun (r : ℝ) (ω : Ω) => c n ω r)) := by
      change Measurable (({p : ℝ × Ω | p.1 ≤ (τ n p.2 : ℝ)}).indicator (fun _ => (k : ℝ)))
      exact measurable_const.indicator
        (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hmτ.comp measurable_snd)))
    have hZ' : StronglyMeasurable (Function.uncurry (Z n)) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (hZc n) (fun u => (hZa n u).mono (F.le u))
    have hh : Measurable (fun p : ℝ × Ω => iteratedDeriv 2 f (Z n p.1.toNNReal p.2) * c n p.2 p.1) :=
      (((hf.continuous_iteratedDeriv' 2).measurable.comp hZ'.measurable).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)).mul hmRate
    exact (hh.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (s:ℝ) (t:ℝ)))).aestronglyMeasurable
  have hLimL : Tendsto (fun n => ∫ ω in U, L n ω ∂μ) atTop
      (𝓝 (∫ ω in U, f (M t ω)-f (M s ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ)*(B:ℝ))
      (fun n => (hLm n).restrict) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun ω => ?_
      change ‖f (Z n t ω)-f (Z n s ω)‖ ≤ _
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hf₀ _) (hf₀ _))
    · apply ae_restrict_of_ae
      filter_upwards [hYM] with ω he
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hCof ω t] with n hn
      have hs : s < τ n ω := hst.trans_lt hn
      simp only [L,Z,min_eq_left hn.le,min_eq_left hs.le,he]
  have hLimR : Tendsto (fun n => ∫ ω in U, R n ω ∂μ) atTop
      (𝓝 (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ),
        iteratedDeriv 2 f (M r.toNNReal ω) * (k : ℝ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ((E:ℝ)*(k:ℝ))*((t:ℝ)-(s:ℝ)))
      (fun n => (hRm n).restrict) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all _ fun ω => ?_
      have hst' : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
      unfold R
      rw [← intervalIntegral.integral_of_le hst']
      simpa only [abs_of_nonneg (sub_nonneg.mpr hst')] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (s:ℝ)) (b := (t:ℝ))
          (C := (E:ℝ)*(k:ℝ)) (f := fun r => iteratedDeriv 2 f (Z n r.toNNReal ω) * c n ω r) (fun r _ => by
            rw [norm_mul,Real.norm_of_nonneg (hRateBound n ω r).1]
            exact mul_le_mul (hf₂ _) (hRateBound n ω r).2 (hRateBound n ω r).1 E.coe_nonneg)
    · apply ae_restrict_of_ae
      filter_upwards [hYM] with ω he
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hCof ω t] with n hn
      unfold R
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hStop : r.toNNReal ≤ τ n ω := hrt.trans hn.le
      have hReal : r ∈ Iic ((τ n ω : ℝ≥0) : ℝ) :=
        hr.2.trans (by exact_mod_cast hn.le)
      simp only [Z,min_eq_left hStop,he,c,indicator_of_mem hReal]
  have he (n : ℕ) : (∫ ω in U, L n ω ∂μ) = (1/2 : ℝ)*(∫ ω in U, R n ω ∂μ) := hD n
  exact tendsto_nhds_unique hLimL ((hLimR.const_mul (1/2 : ℝ)).congr (fun n => (he n).symm))

#print axioms intrinsicConstantBracket_dynkin

end ExactSolIPS
