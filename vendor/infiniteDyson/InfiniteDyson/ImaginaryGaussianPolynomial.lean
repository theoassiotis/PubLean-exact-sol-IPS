module

public import InfiniteDyson.FiniteLagrangeDeterminant
public import InterlacingDiffusions.Analysis.GaussianVandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Polynomial.Coeff

/-! A shared complex-linear polynomial transform for imaginary Gaussian
averaging. The leading-term argument works for any probability measure with
all real polynomial moments; Gaussian integrability is supplied by the pinned
InterlacingDiffusions GaussianVandermonde API. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped NNReal ENNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

def imaginaryMoment (μ : Measure ℝ) (k : ℕ) : ℂ :=
  ∫ y : ℝ, (Complex.I * (y : ℂ)) ^ k ∂μ

def imaginaryMomentPolynomial (μ : Measure ℝ) (j : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (j + 1), Polynomial.monomial k
    ((j.choose k : ℂ) * imaginaryMoment μ (j - k))

def imaginaryPolynomialTransform (μ : Measure ℝ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.lsum (fun j => LinearMap.toSpanSingleton ℂ ℂ[X] (imaginaryMomentPolynomial μ j))

theorem imaginaryPolynomialTransform_apply (μ : Measure ℝ) (p : ℂ[X]) :
    imaginaryPolynomialTransform μ p =
      ∑ j ∈ p.support, p.coeff j • imaginaryMomentPolynomial μ j := rfl

theorem imaginaryMoment_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    imaginaryMoment μ 0 = 1 := by simp [imaginaryMoment]

theorem imaginaryPolynomialTransform_monomial (μ : Measure ℝ) (j : ℕ) (a : ℂ) :
    imaginaryPolynomialTransform μ (Polynomial.monomial j a) =
      a • imaginaryMomentPolynomial μ j := by
  simp [imaginaryPolynomialTransform, Polynomial.lsum, Polynomial.sum_monomial_index]

theorem imaginaryPolynomialTransform_X_pow (μ : Measure ℝ) (j : ℕ) :
    imaginaryPolynomialTransform μ (X ^ j) = imaginaryMomentPolynomial μ j := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, imaginaryPolynomialTransform_monomial, one_smul]

theorem imaginaryMomentPolynomial_coeff (μ : Measure ℝ) (j k : ℕ) :
    (imaginaryMomentPolynomial μ j).coeff k =
      if k ≤ j then (j.choose k : ℂ) * imaginaryMoment μ (j - k) else 0 := by
  classical
  simp [imaginaryMomentPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

theorem imaginaryMomentPolynomial_natDegree (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    (imaginaryMomentPolynomial μ j).natDegree = j := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [imaginaryMomentPolynomial_coeff, not_le.mpr hk, ite_false]
  · simp [imaginaryMomentPolynomial_coeff, imaginaryMoment_zero]

theorem imaginaryMomentPolynomial_monic (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    (imaginaryMomentPolynomial μ j).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one j
  · exact (imaginaryMomentPolynomial_natDegree μ j).le
  · simp [imaginaryMomentPolynomial_coeff, imaginaryMoment_zero]

theorem imaginaryPolynomialTransform_X_pow_natDegree
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    (imaginaryPolynomialTransform μ (X ^ j)).natDegree = j := by
  rw [imaginaryPolynomialTransform_X_pow, imaginaryMomentPolynomial_natDegree]

theorem imaginaryPolynomialTransform_X_pow_monic
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    (imaginaryPolynomialTransform μ (X ^ j)).Monic := by
  rw [imaginaryPolynomialTransform_X_pow]
  exact imaginaryMomentPolynomial_monic μ j

theorem integrable_imaginary_pow {μ : Measure ℝ} {j : ℕ}
    (h : Integrable (fun y : ℝ => y ^ j) μ) :
    Integrable (fun y : ℝ => (Complex.I * (y : ℂ)) ^ j) μ := by
  convert (Complex.ofRealCLM.integrable_comp h).const_mul (Complex.I ^ j) using 1
  funext y
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, mul_pow]

theorem integrable_imaginary_shift_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ) (z : ℂ) (j : ℕ) :
    Integrable (fun y : ℝ => (z + Complex.I * (y : ℂ)) ^ j) μ := by
  simp_rw [add_pow]
  apply integrable_finsetSum
  intro k hk
  exact ((integrable_imaginary_pow (hmom (j - k))).const_mul (z ^ k)).mul_const (j.choose k : ℂ)

theorem integral_imaginary_shift_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ) (z : ℂ) (j : ℕ) :
    (∫ y : ℝ, (z + Complex.I * (y : ℂ)) ^ j ∂μ) =
      (imaginaryMomentPolynomial μ j).eval z := by
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · simp only [imaginaryMomentPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const, integral_const_mul]
    dsimp only [imaginaryMoment]
    ring
  · intro k hk
    exact ((integrable_imaginary_pow (hmom (j - k))).const_mul (z ^ k)).mul_const (j.choose k : ℂ)

theorem integrable_polynomial_imaginary_shift {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ) (p : ℂ[X]) (z : ℂ) :
    Integrable (fun y : ℝ => p.eval (z + Complex.I * (y : ℂ))) μ := by
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact integrable_finsetSum _ fun k hk => (integrable_imaginary_shift_pow hmom z k).const_mul _

/-- One shared complex-linear transform realizes imaginary averaging for every
polynomial, including each member of a finite Lagrange basis. -/
theorem integral_polynomial_imaginary_shift {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ) (p : ℂ[X]) (z : ℂ) :
    (∫ y : ℝ, p.eval (z + Complex.I * (y : ℂ)) ∂μ) =
      (imaginaryPolynomialTransform μ p).eval z := by
  conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_imaginary_shift_pow hmom]
    simp only [imaginaryPolynomialTransform_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul]
  · intro k hk
    exact (integrable_imaginary_shift_pow hmom z k).const_mul _

def imaginaryGaussianPolynomialTransform (v : ℝ≥0) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  imaginaryPolynomialTransform (gaussianReal 0 v)

theorem imaginaryGaussianPolynomialTransform_X_pow_natDegree (v : ℝ≥0) (j : ℕ) :
    (imaginaryGaussianPolynomialTransform v (X ^ j)).natDegree = j :=
  imaginaryPolynomialTransform_X_pow_natDegree (gaussianReal 0 v) j

theorem imaginaryGaussianPolynomialTransform_X_pow_monic (v : ℝ≥0) (j : ℕ) :
    (imaginaryGaussianPolynomialTransform v (X ^ j)).Monic :=
  imaginaryPolynomialTransform_X_pow_monic (gaussianReal 0 v) j

theorem integral_polynomial_imaginary_gaussian (v : ℝ≥0) (p : ℂ[X]) (z : ℂ) :
    (∫ y : ℝ, p.eval (z + Complex.I * (y : ℂ)) ∂gaussianReal 0 v) =
      (imaginaryGaussianPolynomialTransform v p).eval z :=
  integral_polynomial_imaginary_shift (InterlacingDiffusions.integrable_pow_gaussianReal 0 v) p z

theorem integral_finiteLagrange_imaginary_gaussian
    {n : ℕ} (v : ℝ≥0) (x : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    (∫ y : ℝ, (Lagrange.basis Finset.univ x i).eval (z + Complex.I * (y : ℂ))
      ∂gaussianReal 0 v) =
      (imaginaryGaussianPolynomialTransform v (Lagrange.basis Finset.univ x i)).eval z :=
  integral_polynomial_imaginary_gaussian v _ z

end
end InfiniteDyson
