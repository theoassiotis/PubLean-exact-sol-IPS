module

public import InfiniteDyson.FiniteComplexBrownianDeterminant
public import InterlacingDiffusions.Analysis.GaussianConvolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Moments.ComplexMGF

/-! Actual Gaussian duality for the finite heat/Lagrange families.
The heat parameter is the Brownian variance, and both real and imaginary
averages below are ordinary integrals against Mathlib's Gaussian laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal ENNReal BigOperators Polynomial Topology ContDiff

namespace InfiniteDyson
noncomputable section

/-- Actual Gaussian complex moments are derivatives of the scalar MGF. -/
theorem iteratedDeriv_complexMGF_gaussian_zero (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    iteratedDeriv k (complexMGF id (gaussianReal m v)) 0 =
      ∫ y : ℝ, (y : ℂ) ^ k ∂gaussianReal m v := by
  simpa only [id_eq, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_pow] using
    (iteratedDeriv_complexMGF (X := id) (μ := gaussianReal m v) (z := 0) (by simp) k)

/-- Real and imaginary Gaussian moments cancel exactly. This is the finite
Leibniz identity for exp(mz+vz²/2) exp(-vz²/2)=exp(mz). -/
theorem gaussian_real_imaginary_moment_cancellation (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    (∑ j ∈ range (k + 1), (k.choose j : ℂ) *
      (∫ y : ℝ, (y : ℂ) ^ j ∂gaussianReal m v) *
      (Complex.I ^ (k - j) * ∫ y : ℝ, (y : ℂ) ^ (k - j) ∂gaussianReal 0 v)) = (m : ℂ) ^ k := by
  let A := complexMGF id (gaussianReal m v)
  let B := fun z : ℂ => complexMGF id (gaussianReal 0 v) (Complex.I * z)
  have hA : ContDiff ℂ ∞ A := by
    have he : A = fun z : ℂ => Complex.exp (z * m + v * z ^ 2 / 2) := by
      funext z
      exact complexMGF_id_gaussianReal z
    rw [he]
    fun_prop
  have hM : ContDiff ℂ ∞ (complexMGF id (gaussianReal 0 v)) := by
    have he : complexMGF id (gaussianReal 0 v) =
        fun z : ℂ => Complex.exp (z * (0 : ℝ) + v * z ^ 2 / 2) := by
      funext z
      exact complexMGF_id_gaussianReal z
    rw [he]
    fun_prop
  have hB : ContDiff ℂ ∞ B := hM.comp (contDiff_const.mul contDiff_id)
  have he : A * B = fun z : ℂ => Complex.exp ((m : ℂ) * z) := by
    funext z
    dsimp only [A, B, Pi.mul_apply]
    rw [complexMGF_id_gaussianReal, complexMGF_id_gaussianReal, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_add, mul_pow, Complex.I_sq]
    ring
  have hleib := iteratedDeriv_mul (n := k) (x := (0 : ℂ))
    (hA.of_le (by simp)).contDiffAt (hB.of_le (by simp)).contDiffAt
  rw [he, iteratedDeriv_cexp_const_mul] at hleib
  simp only [mul_zero, Complex.exp_zero, mul_one] at hleib
  rw [hleib]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [A, B]
  rw [iteratedDeriv_comp_const_mul (hM.of_le (by simp)) Complex.I]
  simp only [mul_zero, iteratedDeriv_complexMGF_gaussian_zero]

/-- The genuine circular Gaussian polynomial moment has its initial value. -/
theorem integral_complex_gaussian_pair_pow (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    (∫ q : ℝ × ℝ, ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ^ k
      ∂(gaussianReal m v).prod (gaussianReal 0 v)) = (m : ℂ) ^ k := by
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · simp_rw [mul_pow, integral_mul_const]
    rw [← gaussian_real_imaginary_moment_cancellation m v k]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_prod_mul (fun a : ℝ => (a : ℂ) ^ j)
      (fun b : ℝ => Complex.I ^ (k - j) * (b : ℂ) ^ (k - j)), integral_const_mul]
    ring
  · intro j hj
    have ha : Integrable (fun y : ℝ => (y : ℂ) ^ j) (gaussianReal m v) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
        Complex.ofRealCLM.integrable_comp (InterlacingDiffusions.integrable_pow_gaussianReal m v j)
    have hb := integrable_imaginary_pow
      (InterlacingDiffusions.integrable_pow_gaussianReal 0 v (k - j))
    exact (ha.mul_prod hb).mul_const (k.choose j : ℂ)

/-- Exact polynomial harmonicity under a real/imaginary Gaussian pair. -/
theorem integral_polynomial_complex_gaussian_pair (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) :
    (∫ q : ℝ × ℝ, p.eval ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
      ∂(gaussianReal m v).prod (gaussianReal 0 v)) = p.eval (m : ℂ) := by
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_complex_gaussian_pair_pow]
  · intro k hk
    exact (integrable_complex_gaussian_pair_pow m v k).const_mul _

/-- The imaginary Gaussian polynomial transform is the exact inverse of
forward Gaussian averaging, including the zero-variance Dirac case. -/
theorem integral_imaginaryGaussianPolynomialTransform (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) :
    (∫ y : ℝ, (imaginaryGaussianPolynomialTransform v p).eval (y : ℂ)
      ∂gaussianReal m v) = p.eval (m : ℂ) := by
  have h := integral_prod (f := fun q : ℝ × ℝ =>
      p.eval ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
    (integrable_polynomial_complex_gaussian_pair p m v)
  simp_rw [integral_polynomial_imaginary_gaussian] at h
  exact h.symm.trans (integral_polynomial_complex_gaussian_pair p m v)

/-- All polynomial entries are genuinely integrable against a scalar Gaussian law. -/
theorem integrable_polynomial_gaussian (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ => p.eval (y : ℂ)) (gaussianReal m v) := by
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply integrable_finsetSum
  intro k hk
  apply Integrable.const_mul
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
    Complex.ofRealCLM.integrable_comp (InterlacingDiffusions.integrable_pow_gaussianReal m v k)

/-- Exact same-time duality: the imaginary heat transform of Lagrange index i
pairs with the Gaussian started at node j to give the Kronecker delta. -/
theorem integral_gaussian_lagrange_duality {n : ℕ} (v : ℝ≥0)
    {a : Fin n → ℝ} (ha : Function.Injective a) (i j : Fin n) :
    (∫ y : ℝ, (imaginaryGaussianPolynomialTransform v
      (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ)
      ∂gaussianReal (a j) v) = if i = j then 1 else 0 := by
  rw [integral_imaginaryGaussianPolynomialTransform]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    exact Lagrange.eval_basis_self
      (fun k hk l hl h => ha (Complex.ofReal_injective h)) (mem_univ i)
  · simp only [hij, ite_false]
    exact Lagrange.eval_basis_of_ne (v := fun k => (a k : ℂ)) hij (mem_univ j)

/-- Lebesgue integration of a Gaussian density against a polynomial equals
integration under its actual Gaussian law. -/
theorem integral_gaussianPDFReal_mul_polynomial (p : ℂ[X]) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : ℝ, (gaussianPDFReal m v y : ℂ) * p.eval (y : ℂ)) =
      ∫ y : ℝ, p.eval (y : ℂ) ∂gaussianReal m v := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [Complex.real_smul]

theorem integrable_gaussianPDFReal_mul_polynomial (p : ℂ[X]) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y : ℝ => (gaussianPDFReal m v y : ℂ) * p.eval (y : ℂ)) volume := by
  have hi := integrable_polynomial_gaussian p m v
  rw [gaussianReal_of_var_ne_zero m hv] at hi
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hi
  simpa only [toReal_gaussianPDF, Complex.real_smul] using h

/-- Actual heat-density/Lagrange pairing, in Lebesgue rather than Gaussian-law form. -/
theorem integral_gaussianPDFReal_lagrange_duality {n : ℕ}
    {v : ℝ≥0} (hv : v ≠ 0) {a : Fin n → ℝ} (ha : Function.Injective a) (i j : Fin n) :
    (∫ y : ℝ, (gaussianPDFReal (a j) v y : ℂ) *
      (imaginaryGaussianPolynomialTransform v
        (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ)) =
      if i = j then 1 else 0 := by
  rw [integral_gaussianPDFReal_mul_polynomial _ _ hv]
  exact integral_gaussian_lagrange_duality v ha i j

/-- The actual addition map realizes centered Gaussian convolution. -/
theorem measurePreserving_gaussian_add (s v : ℝ≥0) :
    MeasurePreserving (fun q : ℝ × ℝ => q.1 + q.2)
      ((gaussianReal 0 s).prod (gaussianReal 0 v)) (gaussianReal 0 (s + v)) := by
  refine ⟨by fun_prop, ?_⟩
  change (gaussianReal 0 s) ∗ (gaussianReal 0 v) = _
  simpa only [zero_add] using
    (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s) (v₂ := v))

/-- The imaginary heat polynomial transform has the genuine Gaussian
semigroup composition, including degenerate variance. -/
theorem imaginaryGaussianPolynomialTransform_add (s v : ℝ≥0) (p : ℂ[X]) :
    imaginaryGaussianPolynomialTransform (s + v) p =
      imaginaryGaussianPolynomialTransform s (imaginaryGaussianPolynomialTransform v p) := by
  apply Polynomial.funext
  intro z
  rw [← integral_polynomial_imaginary_gaussian, ← integral_polynomial_imaginary_gaussian]
  have hsum := measurePreserving_gaussian_add s v
  have hi := hsum.integrable_comp_of_integrable
    (integrable_polynomial_imaginary_shift
      (InterlacingDiffusions.integrable_pow_gaussianReal 0 (s + v)) p z)
  have he := integral_map (μ := (gaussianReal 0 s).prod (gaussianReal 0 v))
    hsum.measurable.aemeasurable
    (f := fun y : ℝ => p.eval (z + Complex.I * (y : ℂ))) (by fun_prop)
  rw [hsum.map_eq] at he
  rw [he]
  have hi' : Integrable (fun q : ℝ × ℝ => p.eval (z + Complex.I * ((q.1 + q.2 : ℝ) : ℂ)))
      ((gaussianReal 0 s).prod (gaussianReal 0 v)) := by
    convert! hi using 1
  rw [integral_prod _ hi']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    change (∫ w : ℝ, p.eval (z + Complex.I * ((u + w : ℝ) : ℂ)) ∂gaussianReal 0 v) =
      (imaginaryGaussianPolynomialTransform v p).eval (z + Complex.I * (u : ℂ))
    rw [← integral_polynomial_imaginary_gaussian]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      apply congrArg (fun a : ℂ => p.eval a)
      push_cast
      ring

/-- Forward real heat averaging propagates the dual polynomial family
backwards in its time parameter. -/
theorem integral_imaginaryGaussianPolynomialTransform_backward
    (s v : ℝ≥0) (p : ℂ[X]) (m : ℝ) :
    (∫ y : ℝ, (imaginaryGaussianPolynomialTransform (s + v) p).eval (y : ℂ)
      ∂gaussianReal m s) = (imaginaryGaussianPolynomialTransform v p).eval (m : ℂ) := by
  rw [imaginaryGaussianPolynomialTransform_add]
  exact integral_imaginaryGaussianPolynomialTransform _ m s

/-- Lebesgue heat-kernel form of the backward transfer of the dual family. -/
theorem integral_gaussianPDFReal_imaginary_transform_backward
    {s : ℝ≥0} (hs : s ≠ 0) (v : ℝ≥0) (p : ℂ[X]) (m : ℝ) :
    (∫ y : ℝ, (gaussianPDFReal m s y : ℂ) *
      (imaginaryGaussianPolynomialTransform (s + v) p).eval (y : ℂ)) =
      (imaginaryGaussianPolynomialTransform v p).eval (m : ℂ) := by
  rw [integral_gaussianPDFReal_mul_polynomial _ _ hs]
  exact integral_imaginaryGaussianPolynomialTransform_backward s v p m

/-- Forward transfer of the source heat family with the Brownian variance
convention. The source node is in the first heat factor. -/
theorem integral_gaussianPDFReal_forward {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (a y : ℝ) :
    (∫ z : ℝ, (gaussianPDFReal a s z : ℂ) * (gaussianPDFReal z t y : ℂ)) =
      (gaussianPDFReal a (s + t) y : ℂ) := by
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, InterlacingDiffusions.integral_gaussianPDFReal_comp a y hs ht]

end
end InfiniteDyson
