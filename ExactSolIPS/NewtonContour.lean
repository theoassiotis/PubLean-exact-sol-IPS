module

public import ExactSolIPS.NewtonNumerator
public import ExactSolIPS.VandermondeFlow
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

open Polynomial MeasureTheory
open scoped BigOperators Interval

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The polynomial flow is additive in its polynomial input. -/
theorem polynomialFlow_add_polynomials (C₀ : Coefficients) (t : ℂ) (p q : Polynomial ℂ) :
    polynomialFlow C₀ t (p + q) = polynomialFlow C₀ t p + polynomialFlow C₀ t q := by
  let n := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ n := le_max_left _ _
  have hq : q.natDegree ≤ n := le_max_right _ _
  rw [polynomialFlow_eq_exp C₀ t n (p + q) (natDegree_add_le _ _),
    polynomialFlow_eq_exp C₀ t n p hp, polynomialFlow_eq_exp C₀ t n q hq]
  simp only [map_add]

/-- Scalar linearity in the polynomial input, valid for every complex time. -/
theorem polynomialFlow_smul (C₀ : Coefficients) (t c : ℂ) (p : Polynomial ℂ) :
    polynomialFlow C₀ t (c • p) = c • polynomialFlow C₀ t p := by
  rw [polynomialFlow_eq_exp C₀ t p.natDegree (c • p) (natDegree_smul_le _ _),
    polynomialFlow_eq_exp C₀ t p.natDegree p le_rfl]
  simp only [map_smul]

/-- Finite sums may be flowed term by term. -/
theorem polynomialFlow_finsetSum {α : Type*} (C₀ : Coefficients) (t : ℂ)
    (s : Finset α) (p : α → Polynomial ℂ) :
    polynomialFlow C₀ t (∑ i ∈ s, p i) = ∑ i ∈ s, polynomialFlow C₀ t (p i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, polynomialFlow_add_polynomials, ih]

/-- The prefix pole denominator in the `i+1`st scalar `Q` function in §5. -/
def newtonPrefixDenominator {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (x k : ℂ))

/-- The corrected numerator is a scalar linear combination of the monic Newton basis. -/
theorem newtonNumerator_eq_sum_smul {N : ℕ} (x : Fin N → ℝ) (z : ℂ) :
    newtonNumerator x z = ∑ i : Fin N,
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) •
        newtonTerminalPolynomial x i := by
  classical
  unfold newtonNumerator newtonTerminalPolynomial
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_C_mul, mul_comm]

/-- Flow of the corrected numerator retains exactly its Newton-basis coefficients. -/
theorem polynomialFlow_newtonNumerator {N : ℕ} (C₀ : Coefficients) (t : ℂ)
    (x : Fin N → ℝ) (z w : ℂ) :
    (polynomialFlow C₀ t (newtonNumerator x z)).eval w =
      ∑ i : Fin N,
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) *
          (polynomialFlow C₀ t (newtonTerminalPolynomial x i)).eval w := by
  rw [newtonNumerator_eq_sum_smul, polynomialFlow_finsetSum]
  simp only [polynomialFlow_smul, eval_finsetSum, eval_smul, smul_eq_mul]

/-- Cancelling the suffix against the root polynomial leaves the prefix pole. -/
theorem newtonSuffix_div_rootPolynomial {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (z : ℂ)
    (hz : (rootPolynomial x).eval z ≠ 0) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) /
      (rootPolynomial x).eval z = 1 / newtonPrefixDenominator x i z := by
  classical
  have hs : newtonPrefixDenominator x i z *
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) =
      (rootPolynomial x).eval z := by
    simpa [newtonPrefixDenominator, rootPolynomial, eval_prod] using
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => k ≤ i)
        (fun k => z - (x k : ℂ))
  have hn : newtonPrefixDenominator x i z *
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) ≠ 0 := by
    rwa [hs]
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
  rw [← hs]
  field_simp

/-- The flowed corrected numerator over the full root denominator reduces to
ordinary prefix-pole fractions, without requiring distinct starting nodes. -/
theorem polynomialFlow_newtonNumerator_div_root {N : ℕ} (C₀ : Coefficients) (t : ℂ)
    (x : Fin N → ℝ) (z w : ℂ) (hz : (rootPolynomial x).eval z ≠ 0) :
    (polynomialFlow C₀ t (newtonNumerator x z)).eval w / (rootPolynomial x).eval z =
      ∑ i : Fin N, (polynomialFlow C₀ t (newtonTerminalPolynomial x i)).eval w /
        newtonPrefixDenominator x i z := by
  rw [polynomialFlow_newtonNumerator, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h := newtonSuffix_div_rootPolynomial x i z hz
  calc
    _ = (polynomialFlow C₀ t (newtonTerminalPolynomial x i)).eval w *
        ((∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) /
          (rootPolynomial x).eval z) := by ring
    _ = _ := by rw [h]; ring

/-- Absolute integrability for the actual parametrized contour definition. -/
def ContourIntegrable (γ : Contour) (F : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun u => deriv γ.path u * F (γ.path u)) volume 0 1

/-- Contour integrals only depend on values along the given path. -/
theorem contourIntegral_congr_path (γ : Contour) (F G : ℂ → ℂ)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (γ.path u) = G (γ.path u)) :
    contourIntegral γ F = contourIntegral γ G := by
  unfold contourIntegral
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  change deriv γ.path u * F (γ.path u) = deriv γ.path u * G (γ.path u)
  rw [h u hu]

/-- Finite contour linearity with the exact required integrability hypotheses. -/
theorem contourIntegral_finsetSum {α : Type*} (γ : Contour) (s : Finset α)
    (F : α → ℂ → ℂ) (hF : ∀ i ∈ s, ContourIntegrable γ (F i)) :
    contourIntegral γ (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, contourIntegral γ (F i) := by
  unfold contourIntegral
  simp_rw [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum hF

/-- Complex constants can be factored out of the actual contour integral. -/
theorem contourIntegral_mul_const (γ : Contour) (F : ℂ → ℂ) (c : ℂ) :
    contourIntegral γ (fun z => F z * c) = contourIntegral γ F * c := by
  unfold contourIntegral
  simp only [← mul_assoc]
  exact intervalIntegral.integral_mul_const c _

/-- The normalized scalar prefix-pole contour integral used for `Q_{i+1}`. -/
def newtonPrefixPoleContour {N : ℕ} (x : Fin N → ℝ) (γ : Contour) (F : ℂ → ℂ)
    (i : Fin N) : ℂ :=
  contourIntegral γ (fun z => F z / newtonPrefixDenominator x i z) / contourNormalization

/-- The corrected contour numerator reduces to a finite Newton-basis sum.
No node distinctness or arbitrary-contour residue theorem is used. -/
theorem contourIntegral_newton_decomposition {N : ℕ} (C₀ : Coefficients) (τ : ℂ)
    (x : Fin N → ℝ) (γ : Contour) (F : ℂ → ℂ) (w : ℂ)
    (hroot : ∀ u ∈ Set.Icc (0 : ℝ) 1, (rootPolynomial x).eval (γ.path u) ≠ 0)
    (hint : ∀ i, ContourIntegrable γ (fun z => F z / newtonPrefixDenominator x i z)) :
    contourIntegral γ (fun z => F z * (polynomialFlow C₀ τ (newtonNumerator x z)).eval w /
      (rootPolynomial x).eval z) / contourNormalization =
      ∑ i : Fin N, newtonPrefixPoleContour x γ F i *
        (polynomialFlow C₀ τ (newtonTerminalPolynomial x i)).eval w := by
  classical
  have heq : contourIntegral γ
      (fun z => F z * (polynomialFlow C₀ τ (newtonNumerator x z)).eval w /
        (rootPolynomial x).eval z) =
      contourIntegral γ (fun z => ∑ i : Fin N,
        (F z / newtonPrefixDenominator x i z) *
          (polynomialFlow C₀ τ (newtonTerminalPolynomial x i)).eval w) := by
    apply contourIntegral_congr_path
    intro u hu
    have hp := polynomialFlow_newtonNumerator_div_root C₀ τ x (γ.path u) w (hroot u hu)
    calc
      _ = F (γ.path u) *
          ((polynomialFlow C₀ τ (newtonNumerator x (γ.path u))).eval w /
            (rootPolynomial x).eval (γ.path u)) := by ring
      _ = _ := by
        rw [hp, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [heq, contourIntegral_finsetSum]
  · simp_rw [contourIntegral_mul_const]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold newtonPrefixPoleContour
    ring
  · intro i _
    simpa only [ContourIntegrable, mul_assoc] using
      (hint i).mul_const ((polynomialFlow C₀ τ (newtonTerminalPolynomial x i)).eval w)

/-- Source contour admissibility excludes every root along the parametrized path,
including repeated starting nodes. -/
theorem rootPolynomial_ne_zero_on_admissibleContour {N : ℕ} (x : Fin N → ℝ)
    (U : Set ℂ) (γ : Contour) (hγ : AdmissibleContour x U γ) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, (rootPolynomial x).eval (γ.path u) ≠ 0 := by
  classical
  intro u hu
  simp only [rootPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro hi
  exact (hγ.2.2.1 i).1 ⟨u, hu, hi⟩

/-- The corrected kernel is the exact negative transition term plus
its finite normalized prefix-pole/terminal-Newton sum. The time ordering is
literally `t<s`, as in the source's extended kernel. -/
theorem contourKernel_newton_decomposition {I : Interval} {C₀ : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C₀} (pC : DensityExtension p) (x : Fin N → ℝ)
    (γ : Contour) (s y₁ t y₂ : ℝ)
    (hroot : ∀ u ∈ Set.Icc (0 : ℝ) 1, (rootPolynomial x).eval (γ.path u) ≠ 0)
    (hint : ∀ i, ContourIntegrable γ
      (fun z => pC.density s z y₁ / newtonPrefixDenominator x i z)) :
    contourKernel pC x (newtonNumerator x) γ s y₁ t y₂ =
      (if t < s then -(p.density (s - t) y₂ y₁ : ℂ) else 0) +
      ∑ i : Fin N, newtonPrefixPoleContour x γ (fun z => pC.density s z y₁) i *
        (polynomialFlow C₀ (-t : ℂ) (newtonTerminalPolynomial x i)).eval (y₂ : ℂ) := by
  unfold contourKernel
  rw [contourIntegral_newton_decomposition C₀ (-t : ℂ) x γ
    (fun z => pC.density s z y₁) (y₂ : ℂ) hroot hint]

/-- The same kernel reduction with the source's real backward-flow polynomials. -/
theorem contourKernel_newton_decomposition_real {I : Interval} {C₀ : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C₀} (pC : DensityExtension p) (x : Fin N → ℝ)
    (γ : Contour) (s y₁ t y₂ : ℝ) (U : Set ℂ) (hγ : AdmissibleContour x U γ)
    (hint : ∀ i, ContourIntegrable γ
      (fun z => pC.density s z y₁ / newtonPrefixDenominator x i z)) :
    contourKernel pC x (newtonNumerator x) γ s y₁ t y₂ =
      (if t < s then -(p.density (s - t) y₂ y₁ : ℂ) else 0) +
      ∑ i : Fin N, newtonPrefixPoleContour x γ (fun z => pC.density s z y₁) i *
        (realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x i) y₂ : ℂ) := by
  rw [contourKernel_newton_decomposition pC x γ s y₁ t y₂
    (rootPolynomial_ne_zero_on_admissibleContour x U γ hγ) hint]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  symm
  simpa only [Complex.ofReal_neg, map_realNewtonTerminalPolynomial] using
    ofReal_realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x i) y₂

/-- A fully coincident prefix has the exact higher-order pole denominator. -/
theorem newtonPrefixDenominator_of_coincident {N : ℕ} (x : Fin N → ℝ)
    (i : Fin N) (a : ℝ) (hnode : ∀ k ≤ i, x k = a) (z : ℂ) :
    newtonPrefixDenominator x i z = (z - (a : ℂ)) ^ (i.val + 1) := by
  classical
  have heq : newtonPrefixDenominator x i z =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (a : ℂ)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [hnode k (Finset.mem_filter.mp hk).2]
  have hs : Finset.univ.filter (fun k : Fin N => k ≤ i) = Finset.Iic i := by
    ext k
    simp
  rw [heq, Finset.prod_const, hs, Fin.card_Iic]

/-- A separate genuine circle Cauchy formula for a fully coincident prefix.
This uses Mathlib's circle integral, not an unproved residue theorem for the
project's arbitrary parametrized contours. -/
theorem circleIntegral_newtonPrefixPole_of_coincident {N : ℕ} (x : Fin N → ℝ)
    (i : Fin N) (a : ℝ) (hnode : ∀ k ≤ i, x k = a)
    (F : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall (a : ℂ) R)) :
    circleIntegral (fun z => F z / newtonPrefixDenominator x i z) (a : ℂ) R /
        contourNormalization = iteratedDeriv i.val F (a : ℂ) / (i.val.factorial : ℂ) := by
  have hfun : (fun z => F z / newtonPrefixDenominator x i z) =
      fun z => (1 / (z - (a : ℂ)) ^ (i.val + 1)) • F z := by
    funext z
    rw [newtonPrefixDenominator_of_coincident x i a hnode z]
    simp only [smul_eq_mul]
    ring
  rw [hfun, hF.circleIntegral_one_div_sub_center_pow_smul hR i.val]
  simp only [smul_eq_mul, contourNormalization]
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hf : (i.val.factorial : ℂ) ≠ 0 := by exact_mod_cast i.val.factorial_ne_zero
  field_simp

end
end ExactSolIPS
