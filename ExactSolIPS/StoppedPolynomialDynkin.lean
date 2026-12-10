module

public import ExactSolIPS.StochasticDynkin
public import ExactSolIPS.StoppedMomentBounds
public import ExactSolIPS.UniformLocalization
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Interval NNReal ENNReal Topology BigOperators

namespace ExactSolIPS

noncomputable section

/-- Polynomial evaluated at the scalar path frozen at `τ`. -/
def stoppedPathPolynomial {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (τ : Ω → WithTop ℝ≥0) (f : Polynomial ℂ) (t : ℝ) (ω : Ω) : ℂ :=
  f.eval (stoppedProcess P.path τ t.toNNReal ω 0 : ℂ)

/-- Generator evaluated on the original path before the stopping time. -/
def stoppedPolynomialRate {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) (τ : Ω → WithTop ℝ≥0) (f : Polynomial ℂ) (t : ℝ) (ω : Ω) : ℂ :=
  if (t.toNNReal : WithTop ℝ≥0) < τ ω then
    pathPolynomial P (polynomialGenerator C₀ f) t.toNNReal ω
  else 0

/-- The compact-stopped inputs to the uniform even-moment argument. All
integrability and continuity here concern stopped processes. The rate is
integrated only up to a finite deterministic horizon. -/
structure HasCompactStoppedPolynomialDynkin {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (C₀ : Coefficients) (x : ℝ) (τ : Ω → WithTop ℝ≥0) : Prop where
  state_integrable : ∀ (f : Polynomial ℂ) (t : ℝ), Integrable (stoppedPathPolynomial P τ f t) P.law
  rate_integrable : ∀ (f : Polynomial ℂ) (t : ℝ), Integrable (stoppedPolynomialRate P C₀ τ f t) P.law
  continuous_mean : ∀ f : Polynomial ℂ,
    Continuous (fun t : ℝ => ∫ ω, stoppedPathPolynomial P τ f t ω ∂P.law)
  time_integrable : ∀ (f : Polynomial ℂ) (t : ℝ), 0 ≤ t →
    IntervalIntegrable (fun s => ∫ ω, stoppedPolynomialRate P C₀ τ f s ω ∂P.law) volume 0 t
  dynkin : ∀ (f : Polynomial ℂ) (t : ℝ), 0 ≤ t →
    (∫ ω, stoppedPathPolynomial P τ f t ω ∂P.law) = f.eval (x : ℂ) +
      ∫ s in (0 : ℝ)..t, ∫ ω, stoppedPolynomialRate P C₀ τ f s ω ∂P.law

private theorem stoppedPathPolynomial_lyapunov_re {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (τ : Ω → WithTop ℝ≥0) (m : ℕ) (t : ℝ) (ω : Ω) :
    (stoppedPathPolynomial P τ (lyapunovPolynomial m) t ω).re =
      (1 + (stoppedProcess P.path τ t.toNNReal ω 0) ^ 2) ^ m := by
  rw [stoppedPathPolynomial, eval_lyapunovPolynomial, Complex.ofReal_re]

private theorem stoppedPolynomialRate_lyapunov_re {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (C₀ : Coefficients) (τ : Ω → WithTop ℝ≥0) (m : ℕ) (t : ℝ) (ω : Ω) :
    (stoppedPolynomialRate P C₀ τ (lyapunovPolynomial m) t ω).re =
      stoppedLyapunovRate P C₀ τ m t ω := by
  unfold stoppedPolynomialRate stoppedLyapunovRate
  split_ifs <;> simp [pathPolynomial]

/-- Stopped Dynkin applied to the even test gives a common exponential
moment bound for every compact cutoff that satisfies the stopped identity. -/
theorem HasCompactStoppedPolynomialDynkin.lyapunovMoment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients}
    {x : ℝ} {τ : Ω → WithTop ℝ≥0} (h : HasCompactStoppedPolynomialDynkin P C₀ x τ)
    (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hGen : ∀ y : ℝ, ((polynomialGenerator C₀ (lyapunovPolynomial m)).eval (y : ℂ)).re
      ≤ K * (1 + y ^ 2) ^ m) (t : ℝ) (ht : 0 ≤ t) :
    stoppedLyapunovMoment P τ m t ≤ (1 + x ^ 2) ^ m * Real.exp (K * t) := by
  let f := lyapunovPolynomial m
  have hMean (s : ℝ) :
      (∫ ω, stoppedPathPolynomial P τ f s ω ∂P.law).re = stoppedLyapunovMoment P τ m s := by
    have hRe := integral_re (h.state_integrable f s)
    simp only [RCLike.re_eq_complex_re] at hRe
    rw [← hRe]
    exact integral_congr_ae (Eventually.of_forall (stoppedPathPolynomial_lyapunov_re P τ m s))
  have hRateMean (s : ℝ) :
      (∫ ω, stoppedPolynomialRate P C₀ τ f s ω ∂P.law).re =
        ∫ ω, stoppedLyapunovRate P C₀ τ m s ω ∂P.law := by
    have hRe := integral_re (h.rate_integrable f s)
    simp only [RCLike.re_eq_complex_re] at hRe
    rw [← hRe]
    exact integral_congr_ae (Eventually.of_forall (stoppedPolynomialRate_lyapunov_re P C₀ τ m s))
  apply stoppedLyapunovMoment_le_exp P C₀ τ m x hK hGen (T := t) _ _ _ _ _ t ⟨ht, le_rfl⟩
  · have hCont := Complex.continuous_re.comp (h.continuous_mean f)
    change Continuous (fun s => (∫ ω, stoppedPathPolynomial P τ f s ω ∂P.law).re) at hCont
    simpa only [hMean] using hCont
  · intro s _
    simpa only [RCLike.re_eq_complex_re, stoppedPathPolynomial_lyapunov_re] using (h.state_integrable (lyapunovPolynomial m) s).re
  · intro s _
    simpa only [RCLike.re_eq_complex_re, stoppedPolynomialRate_lyapunov_re] using (h.rate_integrable (lyapunovPolynomial m) s).re
  · intro s hs
    have hi := h.time_integrable f s hs.1
    simp_rw [← hRateMean]
    exact ⟨hi.1.re, hi.2.re⟩
  · intro s hs
    have hRe := congrArg Complex.re (h.dynkin f s hs.1)
    rw [Complex.add_re, hMean, eval_lyapunovPolynomial, Complex.ofReal_re] at hRe
    have hInt := intervalIntegral.intervalIntegral_re (h.time_integrable f s hs.1)
    simp only [RCLike.re_eq_complex_re, hRateMean] at hInt
    rw [hInt]
    exact hRe

private theorem eLpNorm_two_le_of_sq_integral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {F : Ω → E} {B : ℝ}
    (hF : AEStronglyMeasurable F μ) (hInt : Integrable (fun ω => ‖F ω‖ ^ 2) μ)
    (hB : (∫ ω, ‖F ω‖ ^ 2 ∂μ) ≤ B) :
    eLpNorm F 2 μ ≤ ((Real.sqrt B).toNNReal : ℝ≥0∞) := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF, hTwo]
  have hSq : (∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ ω, ‖F ω‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr
    intro ω
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]; norm_num
  have hB₀ : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hB
  rw [hSq]
  change _ ≤ ENNReal.ofReal (Real.sqrt B)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hB₀ (by norm_num)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hB) (by norm_num)

private theorem norm_mean_le_of_L2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → E} (hF : Integrable F μ) {C : ℝ≥0} (hC : eLpNorm F 2 μ ≤ (C : ℝ≥0∞)) :
    ‖∫ ω, F ω ∂μ‖ ≤ (C : ℝ) := by
  apply (norm_integral_le_integral_norm F).trans
  have h := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := F)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hC
  rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hF] at h
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp h

/-- The second moments of a polynomial at deterministic stopped times are
bounded uniformly in the cutoff on each compact time horizon. -/
theorem uniform_stoppedPolynomial_L2
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    {τ : ℕ → Ω → WithTop ℝ≥0} (h : ∀ n, HasCompactStoppedPolynomialDynkin P C₀ x (τ n))
    (f : Polynomial ℂ) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ n t, t ∈ Icc 0 T → eLpNorm (stoppedPathPolynomial P (τ n) f t) 2 P.law ≤ C := by
  let m := f.natDegree
  let D := ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨K, hK, hGen⟩ := polynomialGenerator_lyapunov_re_bound C₀ (m + m)
  let B := D ^ 2 * ((1 + x ^ 2) ^ (m + m) * Real.exp (K * T))
  refine ⟨(Real.sqrt B).toNNReal, fun n t ht => ?_⟩
  let Y := stoppedPathPolynomial P (τ n) f t
  let V : Ω → ℝ := fun ω => (1 + (stoppedProcess P.path (τ n) t.toNNReal ω 0) ^ 2) ^ (m + m)
  have hV : Integrable V P.law := by
    simpa only [V, RCLike.re_eq_complex_re, stoppedPathPolynomial_lyapunov_re] using
      ((h n).state_integrable (lyapunovPolynomial (m + m)) t).re
  have hPoint (ω : Ω) : ‖Y ω‖ ^ 2 ≤ D ^ 2 * V ω := by
    have hb := polynomial_norm_eval_le_lyapunov f m (by dsimp [m]; omega)
      (stoppedProcess P.path (τ n) t.toNNReal ω 0)
    have hs := pow_le_pow_left₀ (norm_nonneg (Y ω)) hb 2
    refine hs.trans_eq ?_
    change (D * (1 + (stoppedProcess P.path (τ n) t.toNNReal ω 0)^2)^m)^2 = D ^ 2 * V ω
    rw [mul_pow, ← pow_mul, Nat.mul_two]
  have hMeas := ((h n).state_integrable f t).aestronglyMeasurable
  have hSq : Integrable (fun ω => ‖Y ω‖ ^ 2) P.law := by
    refine (hV.const_mul (D ^ 2)).mono' (hMeas.norm.pow 2) (Eventually.of_forall ?_)
    intro ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Y ω‖)] using hPoint ω
  apply eLpNorm_two_le_of_sq_integral_le hMeas hSq
  calc
    _ ≤ ∫ ω, D ^ 2 * V ω ∂P.law := integral_mono hSq (hV.const_mul _) hPoint
    _ = D ^ 2 * stoppedLyapunovMoment P (τ n) (m + m) t := integral_const_mul _ _
    _ ≤ D ^ 2 * ((1 + x ^ 2) ^ (m + m) * Real.exp (K * t)) :=
      mul_le_mul_of_nonneg_left ((h n).lyapunovMoment_bound (m + m) hK hGen t ht.1) (sq_nonneg D)
    _ ≤ B := by
      dsimp [B]
      gcongr
      exact ht.2

private theorem stoppedPolynomialRate_L2_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    {τ : Ω → WithTop ℝ≥0} (h : HasCompactStoppedPolynomialDynkin P C₀ x τ)
    (f : Polynomial ℂ) (t : ℝ) :
    eLpNorm (stoppedPolynomialRate P C₀ τ f t) 2 P.law ≤
      eLpNorm (stoppedPathPolynomial P τ (polynomialGenerator C₀ f) t) 2 P.law := by
  refine eLpNorm_mono_ae (h.rate_integrable f t).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  unfold stoppedPolynomialRate stoppedPathPolynomial pathPolynomial
  split_ifs with htime
  · rw [stoppedProcess_eq_of_le htime.le]
  · exact norm_zero.trans_le (norm_nonneg _)

private theorem ae_tendsto_stoppedPathPolynomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ᵐ ω ∂P.law, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω) (f : Polynomial ℂ) (t : ℝ) :
    ∀ᵐ ω ∂P.law,
      Tendsto (fun n => stoppedPathPolynomial P (τ n) f t ω) atTop
        (𝓝 (pathPolynomial P f t.toNNReal ω)) := by
  filter_upwards [hτ] with ω hω
  obtain ⟨k, hk⟩ := hω.2 t.toNNReal
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  unfold stoppedPathPolynomial pathPolynomial
  rw [stoppedProcess_eq_of_le (hk.le.trans (hω.1 hn))]

private theorem ae_tendsto_stoppedPolynomialRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients}
    {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ᵐ ω ∂P.law, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω) (f : Polynomial ℂ) (t : ℝ) :
    ∀ᵐ ω ∂P.law,
      Tendsto (fun n => stoppedPolynomialRate P C₀ (τ n) f t ω) atTop
        (𝓝 (pathPolynomial P (polynomialGenerator C₀ f) t.toNNReal ω)) := by
  filter_upwards [hτ] with ω hω
  obtain ⟨k, hk⟩ := hω.2 t.toNNReal
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (ite_eq_left (hk.trans_le (hω.1 hn))).symm

private theorem continuous_polynomial_mean_of_local_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) (f : Polynomial ℂ)
    (hBound : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, eLpNorm (pathPolynomial P f t) 2 P.law ≤ C) :
    Continuous (fun t : ℝ => ∫ ω, pathPolynomial P f t.toNNReal ω ∂P.law) := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  suffices h : Continuous (fun t : ℝ≥0 => ∫ ω, pathPolynomial P f t ω ∂P.law) from
    h.comp continuous_real_toNNReal
  rw [continuous_iff_seqContinuous]
  intro u t ht
  let T := t + 1
  have htT : t < T := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨C, hC⟩ := hBound T
  let v : ℕ → ℝ≥0 := fun n => min (u n) T
  have hv : Tendsto v atTop (𝓝 t) := by
    simpa only [min_eq_left htT.le] using ht.min (tendsto_const_nhds (x := T))
  have hEvent : ∀ᶠ n in atTop, u n < T := ht.eventually (Iio_mem_nhds htT)
  have hPaths : ∀ᵐ ω ∂P.law, Tendsto (fun n => pathPolynomial P f (v n) ω) atTop
      (𝓝 (pathPolynomial P f t ω)) := by
    filter_upwards [P.continuous] with ω hω
    exact (((polynomial_test_continuous f).comp hω).tendsto t).comp hv
  have hMean := (integrable_and_tendsto_setIntegral_of_uniform_L2
    (μ := P.law) (X := fun n => pathPolynomial P f (v n))
    (fun n => (pathPolynomial_stronglyMeasurable P f (v n)).aestronglyMeasurable)
    C (fun n => hC (v n) (min_le_right _ _)) hPaths).2 univ
  simp only [Measure.restrict_univ] at hMean
  refine hMean.congr' (hEvent.mono fun n hn => ?_)
  rw [show v n = u n from min_eq_left hn.le]
  rfl

/-- Passing the compact stopped equations to the limit gives all three
unstopped inputs needed by the polynomial semigroup argument. The only
path assumptions at the removal step are continuity and cofinality of the
compact stops. In particular, no path-supremum moment is a hypothesis. -/
theorem integral_pathPolynomial_dynkin_of_compact_stops
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ᵐ ω ∂P.law, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω)
    (h : ∀ n, HasCompactStoppedPolynomialDynkin P C₀ x (τ n)) (f : Polynomial ℂ) :
    (∀ t : ℝ≥0, Integrable (pathPolynomial P f t) P.law) ∧
    Continuous (fun t : ℝ => ∫ ω, pathPolynomial P f t.toNNReal ω ∂P.law) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∫ ω, pathPolynomial P f t.toNNReal ω ∂P.law) = f.eval (x : ℂ) +
        ∫ s in (0 : ℝ)..t, ∫ ω, pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω ∂P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  have hL2 (T : ℝ≥0) : ∃ C : ℝ≥0, ∀ t ≤ T,
      eLpNorm (pathPolynomial P f t) 2 P.law ≤ C := by
    obtain ⟨C, hC⟩ := uniform_stoppedPolynomial_L2 h f (T : ℝ)
    refine ⟨C, fun t ht => ?_⟩
    have hlim := ae_tendsto_stoppedPathPolynomial hτ f (t : ℝ)
    rw [Real.toNNReal_coe] at hlim
    exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => hC n t ⟨t.coe_nonneg, ht⟩)
      (fun n => ((h n).state_integrable f t).aestronglyMeasurable)
      (pathPolynomial_stronglyMeasurable P f t).aestronglyMeasurable hlim
  refine ⟨?_, continuous_polynomial_mean_of_local_L2 P f hL2, ?_⟩
  · intro t
    obtain ⟨C, hC⟩ := hL2 t
    have hLp : MemLp (pathPolynomial P f t) 2 P.law :=
      (hC t le_rfl).trans_lt ENNReal.coe_lt_top
    exact hLp.integrable (by norm_num)
  · intro t ht
    obtain ⟨C, hC⟩ := uniform_stoppedPolynomial_L2 h f t
    obtain ⟨D, hD⟩ := uniform_stoppedPolynomial_L2 h (polynomialGenerator C₀ f) t
    have hHead := (integrable_and_tendsto_setIntegral_of_uniform_L2
      (μ := P.law) (X := fun n => stoppedPathPolynomial P (τ n) f t)
      (fun n => ((h n).state_integrable f t).aestronglyMeasurable)
      C (fun n => hC n t ⟨ht, le_rfl⟩) (ae_tendsto_stoppedPathPolynomial hτ f t)).2 univ
    have hDrift (s : ℝ) (hs : s ∈ Icc 0 t) :=
      (integrable_and_tendsto_setIntegral_of_uniform_L2
        (μ := P.law) (X := fun n => stoppedPolynomialRate P C₀ (τ n) f s)
        (fun n => ((h n).rate_integrable f s).aestronglyMeasurable)
        D (fun n => (stoppedPolynomialRate_L2_le (h n) f s).trans (hD n s hs))
        (ae_tendsto_stoppedPolynomialRate hτ f s)).2 univ
    simp only [Measure.restrict_univ] at hHead hDrift
    have hTime : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
        ∫ ω, stoppedPolynomialRate P C₀ (τ n) f s ω ∂P.law) atTop
        (𝓝 (∫ s in (0 : ℝ)..t,
          ∫ ω, pathPolynomial P (polynomialGenerator C₀ f) s.toNNReal ω ∂P.law)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (D : ℝ))
      · exact Eventually.of_forall fun n => ((h n).time_integrable f t ht).aestronglyMeasurable_restrict_uIoc
      · refine Eventually.of_forall fun n => Eventually.of_forall ?_
        intro s hs
        rw [uIoc_of_le ht] at hs
        exact norm_mean_le_of_L2 ((h n).rate_integrable f s)
          ((stoppedPolynomialRate_L2_le (h n) f s).trans (hD n s ⟨hs.1.le, hs.2⟩))
      · exact intervalIntegrable_const
      · refine Eventually.of_forall ?_
        intro s hs
        rw [uIoc_of_le ht] at hs
        exact hDrift s ⟨hs.1.le, hs.2⟩
    exact tendsto_nhds_unique hHead ((tendsto_const_nhds.add hTime).congr fun n => (h n).dynkin f t ht |>.symm)

/-- The expectation identity of Lemma 3.3 on the actual scalar path, before
selecting its Lebesgue density. Compact stopped Itô on a cofinal sequence
suffices for this conclusion. -/
theorem integral_pathPolynomial_eq_polynomialFlow_of_compact_stops
    {Ω : Type*} [MeasurableSpace Ω] {P : Process Ω 1} {C₀ : Coefficients} {x : ℝ}
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ᵐ ω ∂P.law, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω)
    (h : ∀ n, HasCompactStoppedPolynomialDynkin P C₀ x (τ n))
    (f : Polynomial ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (pathPolynomial P f t.toNNReal) P.law ∧
      (∫ ω, pathPolynomial P f t.toNNReal ω ∂P.law) =
        (polynomialFlow C₀ (t : ℂ) f).eval (x : ℂ) := by
  have hDyn (g : Polynomial ℂ) := integral_pathPolynomial_dynkin_of_compact_stops τ hτ h g
  let m (s : ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ ω, pathPolynomial P g s.toNNReal ω ∂P.law
      map_add' := by
        intro a b
        simp only [pathPolynomial, eval_add]
        exact integral_add ((hDyn a).1 s.toNNReal) ((hDyn b).1 s.toNNReal)
      map_smul' := by
        intro c g
        simp only [pathPolynomial, eval_smul, RingHom.id_apply]
        exact integral_smul c _ }
  exact ⟨(hDyn f).1 t.toNNReal,
    polynomialMoment_eq_polynomialFlow C₀ x m (fun g => (hDyn g).2.1) (fun g => (hDyn g).2.2) f ht⟩

/-- Compact stopped Itô identities on an external realization suffice once
its deterministic-time marginals have been identified with the transition
measures. The sample space need not be the canonical path space. -/
theorem ScalarTransitions.polynomialDynkinLaw_of_compact_stops_of_marginals
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (P : ℝ → Process Ω 1)
    (hMarginal : ∀ x ∈ I.carrier, ∀ t : ℝ≥0,
      Measure.map ((P x).path t) (P x).law = p.transition t (fun _ => x))
    (hCompact : ∀ x ∈ I.carrier, ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ᵐ ω ∂(P x).law, Monotone (fun n => τ n ω) ∧
        ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, HasCompactStoppedPolynomialDynkin (P x) C₀ x (τ n)) : PolynomialDynkinLaw p := by
  intro x hx f
  obtain ⟨τ, hτ, h⟩ := hCompact x hx
  have hY (t : ℝ≥0) : Measurable ((P x).path t) :=
    ((P x).adapted t).measurable.mono ((P x).filtration.le t) le_rfl
  have hEq (t : ℝ) (g : Polynomial ℂ) :
      transitionMoment p x t g = ∫ ω, pathPolynomial (P x) g t.toNNReal ω ∂(P x).law := by
    rw [transitionMoment, ← hMarginal x hx]
    exact integral_map (hY t.toNNReal).aemeasurable
      (polynomial_test_continuous g).measurable.aestronglyMeasurable
  obtain ⟨hInt, hCont, hForward⟩ := integral_pathPolynomial_dynkin_of_compact_stops τ hτ h f
  refine ⟨fun t => ?_, ?_, fun t ht => ?_⟩
  · rw [← hMarginal x hx]
    exact (integrable_map_measure (polynomial_test_continuous f).measurable.aestronglyMeasurable
      (hY t).aemeasurable).mpr (hInt t)
  · simpa only [hEq] using hCont
  · simpa only [hEq] using hForward t ht

/-- The canonical diffusion satisfies the forward equation of Lemma 3.3
once its compact stopped Itô identities have been identified on a cofinal
exhaustion. All global moment inputs are consequences of those identities. -/
theorem ScalarTransitions.polynomialDynkinLaw_of_compact_stops
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hCompact : ∀ x ∈ I.carrier, ∃ τ : ℕ → ScalarSample → WithTop ℝ≥0,
      (∀ᵐ ω ∂(p.law x).law, Monotone (fun n => τ n ω) ∧
        ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, HasCompactStoppedPolynomialDynkin (p.law x) C₀ x (τ n)) : PolynomialDynkinLaw p := by
  refine p.polynomialDynkinLaw_of_compact_stops_of_marginals p.law (fun x hx t => ?_) hCompact
  have hStart : ∀ᵐ ω ∂(p.law x).law, (p.law x).path 0 ω 0 = x :=
    ((p.dynamics x hx).2).mono (fun _ hx' => hx'.1)
  exact (p.markov x hx).scalar_marginal p hx hStart t

end
end ExactSolIPS
