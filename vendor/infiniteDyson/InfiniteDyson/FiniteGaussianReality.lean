module

public import InfiniteDyson.FiniteGaussianBiorthogonality

/-! Real-axis reality of the actual finite imaginary-Gaussian Lagrange family. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped NNReal Polynomial ComplexConjugate

namespace InfiniteDyson
noncomputable section

/-- The actual Lagrange product with real nodes commutes with conjugation,
without any distinctness assumption being needed for this algebraic identity. -/
theorem conj_lagrange_eval_real_nodes {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    conj ((Lagrange.basis univ (fun k => (a k : ℂ)) i).eval z) =
      (Lagrange.basis univ (fun k => (a k : ℂ)) i).eval (conj z) := by
  simp [finiteLagrange_eval]

/-- Gaussian sign symmetry makes the imaginary heat transform of every
real-node Lagrange polynomial real on the real axis. -/
theorem conj_imaginaryGaussianLagrange_real {n : ℕ} (v : ℝ≥0)
    (a : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    conj ((imaginaryGaussianPolynomialTransform v
      (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ)) =
      (imaginaryGaussianPolynomialTransform v
        (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ) := by
  let p := Lagrange.basis univ (fun k => (a k : ℂ)) i
  rw [← integral_polynomial_imaginary_gaussian]
  rw [← integral_conj]
  have hm : (gaussianReal 0 v).map (fun u : ℝ => -u) = gaussianReal 0 v := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := v))
  have he := integral_map (μ := gaussianReal 0 v) (φ := fun u : ℝ => -u)
    (by fun_prop) (f := fun u : ℝ => p.eval ((y : ℂ) + Complex.I * (u : ℂ))) (by fun_prop)
  rw [hm] at he
  calc
    _ = ∫ u : ℝ, p.eval ((y : ℂ) + Complex.I * ((-u : ℝ) : ℂ)) ∂gaussianReal 0 v := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        change conj ((Lagrange.basis univ (fun k => (a k : ℂ)) i).eval
          ((y : ℂ) + Complex.I * (u : ℂ))) =
          p.eval ((y : ℂ) + Complex.I * ((-u : ℝ) : ℂ))
        rw [conj_lagrange_eval_real_nodes]
        apply congrArg (fun z : ℂ => p.eval z)
        simp
    _ = _ := he.symm

/-- Real-part coercion form for real finite-matrix and determinant consumers. -/
theorem ofReal_re_imaginaryGaussianLagrange_real {n : ℕ} (v : ℝ≥0)
    (a : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    (((imaginaryGaussianPolynomialTransform v
      (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ)).re : ℂ) =
      (imaginaryGaussianPolynomialTransform v
        (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y : ℂ) := by
  have h := conj_imaginaryGaussianLagrange_real v a i y
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

/-- The actual transformed terminal Lagrange determinant is exactly the
positively oriented real Vandermonde ratio, in every finite dimension. -/
theorem det_imaginaryGaussianLagrange_real_nodes {n : ℕ} (v : ℝ≥0)
    (a : Fin n → ℝ) (ha : Function.Injective a) (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => (imaginaryGaussianPolynomialTransform v
      (Lagrange.basis univ (fun k => (a k : ℂ)) i)).eval (y j : ℂ))).det =
      ((InterlacingDiffusions.vandermonde y / InterlacingDiffusions.vandermonde a : ℝ) : ℂ) := by
  have hac : Function.Injective (fun k => (a k : ℂ)) := fun i j h => ha (Complex.ofReal_injective h)
  rw [det_finiteLagrange_eval_of_monic_transform hac (fun j => (y j : ℂ))
    (imaginaryGaussianPolynomialTransform v)
    (fun i => imaginaryGaussianPolynomialTransform_X_pow_natDegree v i.val)
    (fun i => imaginaryGaussianPolynomialTransform_X_pow_monic v i.val),
    complex_vandermonde_ofReal, complex_vandermonde_ofReal, Complex.ofReal_div]

end
end InfiniteDyson
