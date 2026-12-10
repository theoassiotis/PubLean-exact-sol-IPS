module

public import InfiniteDyson.FiniteStieltjesBrackets

/-! The deterministic stopped bracket bound in Assiotis–Li, Lemma 8.23,
arXiv:2609.26386v1. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace InfiniteDyson

noncomputable section

/-- The imaginary part of each real-pole resolvent is nonnegative on
the upper half-plane and has the exact quadratic-norm factor. -/
theorem im_resolvent_eq_im_mul_norm_sq (x : ℝ) (z : ℂ) :
    (resolvent x z).im = z.im * ‖resolvent x z‖ ^ 2 := by
  simp only [resolvent, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    Complex.normSq_eq_norm_sq, norm_inv, inv_pow, div_eq_mul_inv]

/-- The diagonal bracket density bound in Lemma 8.23. -/
theorem sum_norm_resolvent_pow_four_le (I : Finset ℤ) (x : ℤ → ℝ)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : η ≤ z.im) :
    (∑ i ∈ I, ‖resolvent (x i) z‖ ^ 4) ≤ η⁻¹ ^ 3 * (finiteStieltjes I x z).im := by
  have hH : z ∈ upperHalfPlane := hη.trans_le hz
  have hscale : η⁻¹ ^ 2 ≤ η⁻¹ ^ 3 * z.im := by
    calc
      _ = η⁻¹ ^ 3 * η := by field_simp [hη.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  unfold finiteStieltjes
  rw [Complex.im_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : ‖resolvent (x i) z‖ ≤ η⁻¹ :=
    (norm_resolvent_le_inv_im _ hH).trans ((inv_le_inv₀ (hη.trans_le hz) hη).2 hz)
  rw [im_resolvent_eq_im_mul_norm_sq, ← mul_assoc]
  calc
    _ = ‖resolvent (x i) z‖ ^ 2 * ‖resolvent (x i) z‖ ^ 2 := by ring
    _ ≤ η⁻¹ ^ 2 * ‖resolvent (x i) z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi' 2) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)

/-- Both mixed bracket densities have the same bound as the diagonal if
the two Stieltjes values are bounded on the same stopped prefix. -/
theorem norm_finite_covarianceDensity_le (I : Finset ℤ) (x : ℤ → ℝ)
    {η R : ℝ} (hη : 0 < η) {z w : ℂ} (hz : η ≤ z.im) (hw : η ≤ w.im)
    (hRz : ‖finiteStieltjes I x z‖ ≤ R) (hRw : ‖finiteStieltjes I x w‖ ≤ R) :
    ‖covarianceDensity (finiteStieltjes I x) z w‖ ≤ η⁻¹ ^ 3 * R ∧
    ‖covarianceDensity (finiteStieltjes I x) z (star w)‖ ≤ η⁻¹ ^ 3 * R := by
  have hz' : z ∈ upperHalfPlane := hη.trans_le hz
  have hw' : w ∈ upperHalfPlane := hη.trans_le hw
  have h4 (u : ℂ) (hu : η ≤ u.im) (hRu : ‖finiteStieltjes I x u‖ ≤ R) :
      (∑ i ∈ I, ‖resolvent (x i) u‖ ^ 4) ≤ η⁻¹ ^ 3 * R := by
    refine (sum_norm_resolvent_pow_four_le I x hη hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hRu)
  have hnorm (u : ℂ) (he : ∀ i, ‖resolvent (x i) u‖ = ‖resolvent (x i) w‖) :
      ‖∑ i ∈ I, resolvent (x i) z ^ 2 * resolvent (x i) u ^ 2‖ ≤ η⁻¹ ^ 3 * R := by
    calc
      _ ≤ ∑ i ∈ I, ‖resolvent (x i) z ^ 2 * resolvent (x i) u ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, (‖resolvent (x i) z‖ ^ 4 + ‖resolvent (x i) w‖ ^ 4) / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow, norm_pow, he]
        nlinarith [sq_nonneg (‖resolvent (x i) z‖ ^ 2 - ‖resolvent (x i) w‖ ^ 2)]
      _ = ((∑ i ∈ I, ‖resolvent (x i) z‖ ^ 4) + (∑ i ∈ I, ‖resolvent (x i) w‖ ^ 4)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ _ := by linarith [h4 z hz hRz, h4 w hw hRw]
  constructor
  · rw [covarianceDensity_finiteStieltjes I x
      (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz')
      (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hw')]
    exact hnorm w fun _ => rfl
  · rw [covarianceDensity_finiteStieltjes I x
      (fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz')
      (fun i _ => real_sub_star_ne_zero_of_mem_upperHalfPlane (x i) hw')]
    exact hnorm (star w) fun i => by simp only [resolvent_star, norm_star]

/-- The deterministic uniform bound for the two finite compensators
up to any prefix on which the Stieltjes fields are bounded. -/
theorem norm_finite_integratedCovariance_le (I : Finset ℤ) (q : Time → ℤ → ℝ)
    {T : Time} {η R : ℝ} (hη : 0 < η) {z w : ℂ} (hz : η ≤ z.im) (hw : η ≤ w.im)
    (hRz : ∀ t ≤ T, ‖finiteStieltjes I (q t) z‖ ≤ R)
    (hRw : ∀ t ≤ T, ‖finiteStieltjes I (q t) w‖ ≤ R) :
    (∀ t ≤ T, ‖∫ s in (0 : ℝ)..(t : ℝ),
      covarianceDensity (finiteStieltjes I (q s.toNNReal)) z w‖ ≤ η⁻¹ ^ 3 * R * (t : ℝ)) ∧
    (∀ t ≤ T, ‖∫ s in (0 : ℝ)..(t : ℝ),
      covarianceDensity (finiteStieltjes I (q s.toNNReal)) z (star w)‖ ≤ η⁻¹ ^ 3 * R * (t : ℝ)) := by
  have hlocal (t : Time) (ht : t ≤ T) {s : ℝ} (hs : s ∈ uIoc (0 : ℝ) (t : ℝ)) :
      ‖covarianceDensity (finiteStieltjes I (q s.toNNReal)) z w‖ ≤ η⁻¹ ^ 3 * R ∧
      ‖covarianceDensity (finiteStieltjes I (q s.toNNReal)) z (star w)‖ ≤ η⁻¹ ^ 3 * R := by
    rw [uIoc_of_le t.coe_nonneg] at hs
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    exact norm_finite_covarianceDensity_le I _ hη hz hw (hRz _ hsT) (hRw _ hsT)
  constructor <;> intro t ht
  · simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs => (hlocal t ht hs).1)
  · simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs => (hlocal t ht hs).2)

end
end InfiniteDyson
