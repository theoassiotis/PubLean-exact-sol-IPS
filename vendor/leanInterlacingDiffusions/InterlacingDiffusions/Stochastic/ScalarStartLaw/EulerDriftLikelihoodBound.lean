module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The explicit Gaussian likelihood of a finite additive-noise Euler
trajectory has a deterministic lower bound in terms of its displacement,
sum of squared increments, and elapsed time. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem drift_primitive_increment_le {β F : ℝ → ℝ} {L : ℝ≥0}
    (hβ : LipschitzWith L β) (hF : ∀ x, HasDerivAt F (β x) x) (x y : ℝ) :
    F y - F x - β x * (y - x) ≤ (L : ℝ) * (y - x) ^ 2 := by
  have hContinuous : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz, hs⟩ := exists_hasDerivAt_eq_slope F β hxy hContinuous.continuousOn
      (fun z _ => hF z)
    have hSlope := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hs
    have hLip : |β z - β x| ≤ (L : ℝ) * |y - x| := by
      have h := hβ.dist_le_mul z x
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le), abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        exact sub_le_sub_right hz.2.le x) L.coe_nonneg)
    calc
      _ = (β z - β x) * (y - x) := by rw [← hSlope]; ring
      _ ≤ |(β z - β x) * (y - x)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, ← sq_abs (y - x), pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hLip (abs_nonneg _)
  · simp
  · obtain ⟨z, hz, hs⟩ := exists_hasDerivAt_eq_slope F β hyx hContinuous.continuousOn
      (fun z _ => hF z)
    have hSlope := (eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp hs
    have hLip : |β z - β x| ≤ (L : ℝ) * |y - x| := by
      have h := hβ.dist_le_mul z x
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2.le), abs_of_nonpos (sub_nonpos.mpr hyx.le)]
        linarith only [hz.1.le]) L.coe_nonneg)
    calc
      _ = (β z - β x) * (y - x) := by linear_combination hSlope
      _ ≤ |(β z - β x) * (y - x)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, ← sq_abs (y - x), pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hLip (abs_nonneg _)

/-- The exact likelihood factor of a scalar Gaussian step with Euler drift. -/
theorem gaussianPDFReal_euler_drift (x y β : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianPDFReal (x + β * (v : ℝ)) v y =
      Real.exp (β * (y - x) - β ^ 2 * (v : ℝ) / 2) * gaussianPDFReal x v y := by
  have hvR : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have hExp : -(y - (x + β * (v : ℝ))) ^ 2 / (2 * (v : ℝ)) =
      β * (y - x) - β ^ 2 * (v : ℝ) / 2 + (-(y - x) ^ 2 / (2 * (v : ℝ))) := by
    field_simp
    ring
  simp only [gaussianPDFReal_def, hExp, Real.exp_add]
  ac_rfl

/-- For a Lipschitz bounded drift, the finite Euler density dominates the
Brownian trajectory density by the displayed factor. Each variance is the
length of that Euler step. -/
theorem gaussian_euler_density_lower_bound {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (q : ℕ → ℝ) (v : ℕ → ℝ≥0) (N : ℕ) (hv : ∀ i < N, 0 < v i) :
    Real.exp (-(M : ℝ) * |q N - q 0| - (L : ℝ) *
        (∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2) - (M : ℝ) ^ 2 / 2 *
        (∑ i ∈ Finset.range N, (v i : ℝ))) *
      (∏ i ∈ Finset.range N, gaussianPDFReal (q i) (v i) (q (i + 1))) ≤
    ∏ i ∈ Finset.range N, gaussianPDFReal (q i + β (q i) * (v i : ℝ)) (v i) (q (i + 1)) := by
  let F (x : ℝ) := ∫ z in (0 : ℝ)..x, β z
  have hCont := hβ.continuous
  have hF (x : ℝ) : HasDerivAt F (β x) x :=
    intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
      hCont.stronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  have hMF : LipschitzWith M F :=
    lipschitzWith_of_nnnorm_deriv_le (fun x => (hF x).differentiableAt) fun x => by
      simpa only [(hF x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs] using hM x
  have hEnd : -(M : ℝ) * |q N - q 0| ≤ F (q N) - F (q 0) := by
    have h := hMF.dist_le_mul (q N) (q 0)
    rw [Real.dist_eq, Real.dist_eq] at h
    simpa only [neg_mul] using (abs_le.mp h).1
  let κ (i : ℕ) : ℝ := β (q i) * (q (i + 1) - q i) - β (q i) ^ 2 * (v i : ℝ) / 2
  have hStep (i : ℕ) : F (q (i + 1)) - F (q i) - (L : ℝ) * (q (i + 1) - q i) ^ 2 -
      (M : ℝ) ^ 2 / 2 * (v i : ℝ) ≤ κ i := by
    have hRem := drift_primitive_increment_le hβ hF (q i) (q (i + 1))
    have hSq : β (q i) ^ 2 ≤ (M : ℝ) ^ 2 := by
      rw [← sq_abs (β (q i))]
      exact (sq_le_sq₀ (abs_nonneg _) M.coe_nonneg).mpr (hM _)
    have hDrift := mul_le_mul_of_nonneg_right hSq (NNReal.coe_nonneg (v i))
    dsimp [κ]
    linarith only [hRem, hDrift]
  have hLog : -(M : ℝ) * |q N - q 0| - (L : ℝ) *
      (∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2) - (M : ℝ) ^ 2 / 2 *
      (∑ i ∈ Finset.range N, (v i : ℝ)) ≤ ∑ i ∈ Finset.range N, κ i := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hStep i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => F (q i))] at h
    linarith only [h, hEnd]
  have hEq : (∏ i ∈ Finset.range N,
      gaussianPDFReal (q i + β (q i) * (v i : ℝ)) (v i) (q (i + 1))) =
      Real.exp (∑ i ∈ Finset.range N, κ i) *
        (∏ i ∈ Finset.range N, gaussianPDFReal (q i) (v i) (q (i + 1))) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi =>
      gaussianPDFReal_euler_drift (q i) (q (i + 1)) (β (q i)) (hv _ (Finset.mem_range.mp hi))
  rw [hEq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLog)
    (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg (q i) (v i) (q (i + 1)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
