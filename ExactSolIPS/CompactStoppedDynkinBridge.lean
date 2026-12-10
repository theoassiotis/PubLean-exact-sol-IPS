module

public import ExactSolIPS.ScalarItoTests

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- The finite time at which the path is evaluated when stopped at `τ`. -/
def finiteStop (t : ℝ≥0) (τ : WithTop ℝ≥0) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) τ).untopA

@[simp]
theorem finiteStop_top (t : ℝ≥0) : finiteStop t ⊤ = t := by
  rw [finiteStop, min_eq_left le_top]
  rfl

@[simp]
theorem finiteStop_coe (t u : ℝ≥0) : finiteStop t (u : WithTop ℝ≥0) = min t u := by
  rw [finiteStop, ← WithTop.coe_min]
  rfl

/-- The value at a finite exit time has no effect on the Lebesgue time
integral. This identifies the strict cutoff with the stopped Itô convention. -/
theorem intervalIntegral_stoppedPolynomialRate
    {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) (C₀ : Coefficients)
    (τ : Ω → WithTop ℝ≥0) (f : Polynomial ℂ) (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
    (∫ s in (0 : ℝ)..t, stoppedPolynomialRate P C₀ τ f s ω) =
      ∫ s in Ioc 0 (finiteStop t.toNNReal (τ ω) : ℝ),
        pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω := by
  cases hτ : τ ω using WithTop.recTopCoe with
  | top =>
      simp only [finiteStop_top, Real.coe_toNNReal _ ht, intervalIntegral.integral_of_le ht]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      have hLt : (s.toNNReal : WithTop ℝ≥0) < τ ω := by rw [hτ]; exact WithTop.coe_lt_top _
      change (if (s.toNNReal : WithTop ℝ≥0) < τ ω then
        pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω else 0) = _
      exact ite_eq_left hLt
  | coe u =>
      let g : ℝ → ℂ := fun s => pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω
      have hEq : ∀ s ∈ Ioc (0 : ℝ) t,
          stoppedPolynomialRate P C₀ τ f s ω = (Iio (u : ℝ)).indicator g s := by
        intro s hs
        have hs' : 0 ≤ s := hs.1.le
        have hLt : (s.toNNReal : WithTop ℝ≥0) < (u : WithTop ℝ≥0) ↔ s < (u : ℝ) := by
          rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs']
        simp only [stoppedPolynomialRate, hτ, hLt, indicator, mem_Iio, g]
      rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hEq,
        setIntegral_indicator measurableSet_Iio, finiteStop_coe, NNReal.coe_min, Real.coe_toNNReal _ ht]
      calc
        _ = ∫ s in Ioc (0 : ℝ) t ∩ Iic (u : ℝ), g s := by
          apply setIntegral_congr_set
          exact EventuallyEqSet.inter EventuallyEq.rfl Iio_ae_eq_Iic
        _ = _ := by rw [Ioc_inter_Iic]

/-- The compact-prefix stochastic identity in the time-truncated form used
by stopped Itô. The variance normalization is `2a`, hence the second
spatial derivative has coefficient `a`. -/
def HasRealCompactPrefixDynkin {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) (x : ℝ) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ∀ t : ℝ≥0,
    (∫ ω, g (P.path (finiteStop t (τ ω)) ω 0) ∂P.law) = g x +
      ∫ ω, (∫ s in Ioc 0 (finiteStop t (τ ω) : ℝ),
        C₀.a (P.path s.toNNReal ω 0) * deriv (deriv g) (P.path s.toNNReal ω 0) +
        C₀.b (P.path s.toNNReal ω 0) * deriv g (P.path s.toNNReal ω 0)) ∂P.law

private theorem continuous_stoppedPathPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (τ : Ω → WithTop ℝ≥0) (f : Polynomial ℂ) (ω : Ω)
    (hCont : Continuous (fun t => P.path t ω)) :
    Continuous (fun t => stoppedPathPolynomial P τ f t ω) := by
  have hEval := (polynomial_test_continuous f).comp hCont
  change Continuous (fun t : ℝ => f.eval (P.path (finiteStop t.toNNReal (τ ω)) ω 0 : ℂ))
  cases hτ : τ ω using WithTop.recTopCoe with
  | top => simpa only [finiteStop_top, Function.comp_def] using hEval.comp continuous_real_toNNReal
  | coe u =>
      simpa only [finiteStop_coe, Function.comp_def] using
        hEval.comp (continuous_real_toNNReal.min continuous_const)

/-- Construct the complex stopped polynomial equations from real local Itô
on the same process. Compact range supplies integrability and continuity;
Fubini converts the random upper limit to the strict stopped-generator rate. -/
theorem hasCompactStoppedPolynomialDynkin_of_real_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime P.filtration τ)
    (hCont : ∀ ω, Continuous (fun t => P.path t ω))
    {a b : ℝ} (hRange : ∀ᵐ ω ∂P.law, ∀ t, stoppedProcess P.path τ t ω 0 ∈ Icc a b)
    (hDynkin : HasRealCompactPrefixDynkin P C₀ x τ) :
    HasCompactStoppedPolynomialDynkin P C₀ x τ := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hStateMeas (f : Polynomial ℂ) (t : ℝ) : StronglyMeasurable (stoppedPathPolynomial P τ f t) :=
    (polynomial_test_continuous f).comp_stronglyMeasurable
      (P.adapted.stronglyMeasurable_stoppedProcess hCont hτ t.toNNReal)
  have hBound (f : Polynomial ℂ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ ω ∂P.law, ∀ t : ℝ, ‖stoppedPathPolynomial P τ f t ω‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (f.continuous.comp Complex.continuous_ofReal).continuousOn
    exact ⟨max B 0, le_max_right _ _, hRange.mono fun ω hω t =>
      (hB _ (hω t.toNNReal)).trans (le_max_left _ _)⟩
  have hState (f : Polynomial ℂ) (t : ℝ) : Integrable (stoppedPathPolynomial P τ f t) P.law := by
    obtain ⟨B, _hB₀, hB⟩ := hBound f
    exact (integrable_const B).mono' (hStateMeas f t).aestronglyMeasurable (hB.mono fun _ hω => hω t)
  have hMeanCont (f : Polynomial ℂ) :
      Continuous (fun t : ℝ => ∫ ω, stoppedPathPolynomial P τ f t ω ∂P.law) := by
    obtain ⟨B, _hB₀, hB⟩ := hBound f
    apply continuous_iff_continuousAt.mpr
    intro t
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun s => (hStateMeas f s).aestronglyMeasurable)
      (Eventually.of_forall fun s => hB.mono fun _ hω => hω s) (integrable_const B)
      (Eventually.of_forall fun ω => (continuous_stoppedPathPolynomial P τ f ω (hCont ω)).tendsto t)
  let A : Set (ℝ × Ω) := {z | (z.1.toNNReal : WithTop ℝ≥0) < τ z.2}
  have hA : MeasurableSet A := measurableSet_lt
    ((WithTop.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_fst)
    (hτ.measurable'.comp measurable_snd)
  have hRateEq (f : Polynomial ℂ) (s : ℝ) (ω : Ω) :
      stoppedPolynomialRate P C₀ τ f s ω =
        A.indicator (fun z => stoppedPathPolynomial P τ (polynomialGenerator C₀ f) z.1 z.2) (s, ω) := by
    by_cases hs : (s.toNNReal : WithTop ℝ≥0) < τ ω
    · rw [indicator_of_mem (show (s, ω) ∈ A from hs), stoppedPolynomialRate, ite_eq_left hs]
      simp only [pathPolynomial, stoppedPathPolynomial, stoppedProcess_eq_of_le hs.le]
    · rw [indicator_of_notMem (show (s, ω) ∉ A from hs), stoppedPolynomialRate, ite_eq_right hs]
  have hRateMeas (f : Polynomial ℂ) : StronglyMeasurable
      (fun z : ℝ × Ω => stoppedPolynomialRate P C₀ τ f z.1 z.2) := by
    simp_rw [hRateEq]
    exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => continuous_stoppedPathPolynomial P τ (polynomialGenerator C₀ f) ω (hCont ω))
      (hStateMeas (polynomialGenerator C₀ f))).indicator hA
  have hRateBound (f : Polynomial ℂ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ ω ∂P.law, ∀ s : ℝ, ‖stoppedPolynomialRate P C₀ τ f s ω‖ ≤ B := by
    obtain ⟨B, hB₀, hB⟩ := hBound (polynomialGenerator C₀ f)
    refine ⟨B, hB₀, hB.mono fun ω hω s => ?_⟩
    rw [hRateEq]
    by_cases hs : (s, ω) ∈ A
    · simpa only [indicator_of_mem hs] using hω s
    · simpa only [indicator_of_notMem hs, norm_zero] using hB₀
  have hRate (f : Polynomial ℂ) (s : ℝ) : Integrable (stoppedPolynomialRate P C₀ τ f s) P.law := by
    obtain ⟨B, _, hB⟩ := hRateBound f
    exact (integrable_const B).mono'
      ((hRateMeas f).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hB.mono fun _ hω => hω s)
  have hProd (f : Polynomial ℂ) (t : ℝ) :
      Integrable (fun z : ℝ × Ω => stoppedPolynomialRate P C₀ τ f z.1 z.2)
        ((volume.restrict (uIoc 0 t)).prod P.law) := by
    let ν : Measure ℝ := volume.restrict (uIoc 0 t)
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
      ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
    obtain ⟨B, _, hB⟩ := hRateBound f
    exact (integrable_const B).mono' (hRateMeas f).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P.law)).ae hB |>.mono fun z hz => hz z.1)
  refine ⟨hState, hRate, hMeanCont, fun f t _ => ?_, fun f t ht => ?_⟩
  · exact intervalIntegrable_iff.mpr (hProd f t).integral_prod_left
  · have hProd' : Integrable (fun z : ℝ × Ω => stoppedPolynomialRate P C₀ τ f z.1 z.2)
        ((volume.restrict (Ioc 0 t)).prod P.law) := by
      simpa only [uIoc_of_le ht] using hProd f t
    have hSwap : (∫ s in (0 : ℝ)..t, ∫ ω, stoppedPolynomialRate P C₀ τ f s ω ∂P.law) =
        ∫ ω, (∫ s in (0 : ℝ)..t, stoppedPolynomialRate P C₀ τ f s ω) ∂P.law := by
      simpa only [intervalIntegral.integral_of_le ht] using
        integral_integral_swap (f := stoppedPolynomialRate P C₀ τ f) hProd'
    have hInner : Integrable (fun ω => ∫ s in (0 : ℝ)..t, stoppedPolynomialRate P C₀ τ f s ω) P.law := by
      simpa only [intervalIntegral.integral_of_le ht, uIoc_of_le ht] using
        (hProd f t).integral_prod_right
    rw [hSwap]
    apply Complex.ext
    · simp only [Complex.add_re]
      have hRe := hDynkin (fun y : ℝ => (f.eval (y : ℂ)).re)
        (contDiff_polynomial_realAxis_components f).1 t.toNNReal
      have hStatePart := integral_re (hState f t)
      have hRatePart := integral_re hInner
      simp only [RCLike.re_eq_complex_re] at hStatePart hRatePart
      rw [← hStatePart, ← hRatePart]
      refine hRe.trans ?_
      congr 1
      apply integral_congr_ae
      filter_upwards [P.continuous] with ω hω
      rw [intervalIntegral_stoppedPolynomialRate P C₀ τ f t ht ω]
      have hMeas : Continuous (fun s : ℝ => pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω) :=
        (((polynomial_test_continuous (polynomialGenerator C₀ f)).comp hω).comp continuous_real_toNNReal)
      have hi := hMeas.integrableOn_Ioc (μ := volume) (a := 0) (b := ↑(finiteStop t.toNNReal (τ ω)))
      have hPart := integral_re hi
      simp only [RCLike.re_eq_complex_re] at hPart
      rw [← hPart]
      simp only [pathPolynomial, polynomialGenerator_eval_re]
    · simp only [Complex.add_im]
      have hIm := hDynkin (fun y : ℝ => (f.eval (y : ℂ)).im)
        (contDiff_polynomial_realAxis_components f).2 t.toNNReal
      have hStatePart := integral_im (hState f t)
      have hRatePart := integral_im hInner
      simp only [RCLike.im_eq_complex_im] at hStatePart hRatePart
      rw [← hStatePart, ← hRatePart]
      refine hIm.trans ?_
      congr 1
      apply integral_congr_ae
      filter_upwards [P.continuous] with ω hω
      rw [intervalIntegral_stoppedPolynomialRate P C₀ τ f t ht ω]
      have hMeas : Continuous (fun s : ℝ => pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω) :=
        (((polynomial_test_continuous (polynomialGenerator C₀ f)).comp hω).comp continuous_real_toNNReal)
      have hi := hMeas.integrableOn_Ioc (μ := volume) (a := 0) (b := ↑(finiteStop t.toNNReal (τ ω)))
      have hPart := integral_im hi
      simp only [RCLike.im_eq_complex_im] at hPart
      rw [← hPart]
      simp only [pathPolynomial, polynomialGenerator_eval_im]

private theorem finiteStop_le_exit (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    (finiteStop t τ : WithTop ℝ≥0) ≤ τ := by
  cases τ using WithTop.recTopCoe with
  | top => exact le_top
  | coe u => rw [finiteStop_coe, WithTop.coe_le_coe]; exact min_le_right _ _

/-- Compact stopped identities transfer under equality of two processes on
one common full-measure event throughout the entire closed prefix. This
allows a chart continuation to be replaced by the glued scalar path. -/
theorem HasCompactStoppedPolynomialDynkin.congr_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    {τ : Ω → WithTop ℝ≥0} (hLaw : P.law = Q.law)
    (hPath : ∀ᵐ ω ∂P.law, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → P.path t ω = Q.path t ω)
    (h : HasCompactStoppedPolynomialDynkin Q C₀ x τ) : HasCompactStoppedPolynomialDynkin P C₀ x τ := by
  have hState (f : Polynomial ℂ) (t : ℝ) :
      stoppedPathPolynomial P τ f t =ᵐ[P.law] stoppedPathPolynomial Q τ f t := by
    filter_upwards [hPath] with ω hω
    change f.eval (P.path (finiteStop t.toNNReal (τ ω)) ω 0 : ℂ) =
      f.eval (Q.path (finiteStop t.toNNReal (τ ω)) ω 0 : ℂ)
    rw [hω _ (finiteStop_le_exit _ _)]
  have hRate (f : Polynomial ℂ) (t : ℝ) :
      stoppedPolynomialRate P C₀ τ f t =ᵐ[P.law] stoppedPolynomialRate Q C₀ τ f t := by
    filter_upwards [hPath] with ω hω
    unfold stoppedPolynomialRate
    split_ifs with hlt
    · simp only [pathPolynomial, hω _ hlt.le]
    · rfl
  have hStateMean (f : Polynomial ℂ) (t : ℝ) :
      (∫ ω, stoppedPathPolynomial P τ f t ω ∂P.law) =
        ∫ ω, stoppedPathPolynomial Q τ f t ω ∂Q.law :=
    (integral_congr_ae (hState f t)).trans (by rw [hLaw])
  have hRateMean (f : Polynomial ℂ) (t : ℝ) :
      (∫ ω, stoppedPolynomialRate P C₀ τ f t ω ∂P.law) =
        ∫ ω, stoppedPolynomialRate Q C₀ τ f t ω ∂Q.law :=
    (integral_congr_ae (hRate f t)).trans (by rw [hLaw])
  refine ⟨fun f t => ?_, fun f t => ?_, fun f => ?_, fun f t ht => ?_, fun f t ht => ?_⟩
  · rw [hLaw] at hState ⊢
    exact (h.state_integrable f t).congr (hState f t).symm
  · rw [hLaw] at hRate ⊢
    exact (h.rate_integrable f t).congr (hRate f t).symm
  · simp_rw [hStateMean]
    exact h.continuous_mean f
  · simp_rw [hRateMean]
    exact h.time_integrable f t ht
  · simp_rw [hStateMean, hRateMean]
    exact h.dynkin f t ht

end
end ExactSolIPS
