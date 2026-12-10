module

public import ExactSolIPS.PolynomialFlow
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Flowed Vandermonde and Newton terminal determinants

Source: arXiv:2210.12450v2, equations (24), (32), (73)--(80). The exponent of
backward flow is negative. The sentence before (80) prints a positive leading
exponent; the checked coefficient evolution below gives the negative exponent
required by (75) and exact cancellation of the normalization in (78).

The polynomial determinant identities allow all repeated nodes. The ordinary
initial divided-difference row formula is interpreted literally at distinct
starts. Its totalized inverse expression at tied starts is not identified with
the continuously extended confluent divided difference or a transition law.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a degree-indexed polynomial basis differs from the Vandermonde
determinant by precisely the product of its leading coefficients. No separation
of the evaluation nodes is required. -/
theorem det_polynomial_evaluations {R : Type*} [CommRing R] {N : ℕ}
    (z : Fin N → R) (p : Fin N → Polynomial R)
    (hdegree : ∀ j, (p j).natDegree = j.val) :
    (Matrix.of (fun i j => (p j).eval (z i))).det =
      (∏ j, (p j).leadingCoeff) * (Matrix.vandermonde z).det := by
  classical
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials z p
    (fun j => (hdegree j).le), Matrix.det_mul,
    Matrix.det_of_isUpperTriangular
      (Matrix.matrixOfPolynomials_isUpperTriangular p (fun j => (hdegree j).le))]
  simp only [Matrix.of_apply, ← hdegree, coeff_natDegree]
  ring

/-- The sum of diagonal polynomial-generator eigenvalues is exactly the
Vandermonde eigenvalue printed in (24). -/
theorem sum_polynomialDegreeEigenvalue (C₀ : Coefficients) (N : ℕ) :
    (∑ j : Fin N, polynomialDegreeEigenvalue C₀ j) =
      (vandermondeEigenvalue C₀ N : ℂ) := by
  rw [Fin.sum_univ_eq_sum_range]
  have h (N : ℕ) :
      (∑ j ∈ Finset.range N, polynomialDegreeEigenvalue C₀ j) =
        (N : ℂ) * ((N : ℂ) - 1) *
          (2 * (C₀.a₂ : ℂ) * ((N : ℂ) - 2) + 3 * (C₀.b₁ : ℂ)) / 6 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [polynomialDegreeEigenvalue, Nat.cast_add, Nat.cast_one]
      ring
  rw [h]
  simp only [vandermondeEigenvalue, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]

/-- The real Vandermonde is the determinant of the complex evaluation
matrix after the canonical scalar embedding. -/
theorem det_vandermonde_complex_ofReal {N : ℕ} (y : Fin N → ℝ) :
    (Matrix.vandermonde (fun i => (y i : ℂ))).det = (vandermonde y : ℂ) := by
  classical
  have hset (i : Fin N) : Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i := by
    ext j
    simp
  simp only [Matrix.det_vandermonde, vandermonde, Complex.ofReal_prod,
    Complex.ofReal_sub, hset]

/-- Flow of any degree-indexed basis multiplies its determinant by `exp(t λ_N)`.
This works for all complex times, arbitrary bases, and repeated evaluation nodes. -/
theorem det_polynomialFlow_evaluations {N : ℕ} (C₀ : Coefficients) (t : ℂ)
    (z : Fin N → ℂ) (p : Fin N → Polynomial ℂ)
    (hdegree : ∀ j, (p j).natDegree = j.val) :
    (Matrix.of (fun i j => (polynomialFlow C₀ t (p j)).eval (z i))).det =
      Complex.exp (t * (vandermondeEigenvalue C₀ N : ℂ)) *
        (Matrix.of (fun i j => (p j).eval (z i))).det := by
  classical
  rw [det_polynomial_evaluations z _ (fun j => by simp [hdegree j]),
    det_polynomial_evaluations z p hdegree]
  simp_rw [polynomialFlow_leadingCoeff, hdegree]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum,
    sum_polynomialDegreeEigenvalue]
  ring

/-- Monomial specialization of the flowed Vandermonde determinant. -/
theorem det_polynomialFlow_monomials {N : ℕ} (C₀ : Coefficients) (t : ℂ)
    (z : Fin N → ℂ) :
    (Matrix.of (fun i j : Fin N => (polynomialFlow C₀ t (X ^ j.val)).eval (z i))).det =
      Complex.exp (t * (vandermondeEigenvalue C₀ N : ℂ)) * (Matrix.vandermonde z).det := by
  rw [det_polynomialFlow_evaluations C₀ t z (fun j : Fin N => X ^ j.val)
    (by intro j; simp)]
  simp only [eval_pow, eval_X]
  rfl

/-- The monic Newton terminal basis used in §5, indexed from degree zero. -/
def newtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : Polynomial ℂ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin N => k < j), (X - C (x k : ℂ))

theorem monic_newtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (newtonTerminalPolynomial x j).Monic := by
  apply monic_prod_of_monic
  intro k _
  exact monic_X_sub_C _

@[simp] theorem natDegree_newtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (newtonTerminalPolynomial x j).natDegree = j.val := by
  unfold newtonTerminalPolynomial
  rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hset : Finset.univ.filter (fun k : Fin N => k < j) = Finset.Iio j := by
    ext k
    simp
  rw [hset, Fin.card_Iio]

/-- The backward-flow Newton terminal determinant has precisely the §5
normalizer `exp(-t λ_N)`, even for repeated starting or terminal points. -/
theorem det_backwardFlow_newtonTerminalPolynomial {N : ℕ} (C₀ : Coefficients) (t : ℂ)
    (x : Fin N → ℝ) (z : Fin N → ℂ) :
    (Matrix.of (fun i j =>
      (polynomialFlow C₀ (-t) (newtonTerminalPolynomial x j)).eval (z i))).det =
        Complex.exp (-t * (vandermondeEigenvalue C₀ N : ℂ)) *
          (Matrix.vandermonde z).det := by
  rw [det_polynomialFlow_evaluations C₀ (-t) z (newtonTerminalPolynomial x)
    (fun j => natDegree_newtonTerminalPolynomial x j)]
  rw [det_polynomial_evaluations z (newtonTerminalPolynomial x)
    (fun j => natDegree_newtonTerminalPolynomial x j)]
  simp only [(monic_newtonTerminalPolynomial x _).leadingCoeff, Finset.prod_const_one, one_mul]

/-- Real generator coefficients remain fixed by complex conjugation. -/
theorem polynomialGenerator_coeff_conj (C₀ : Coefficients) (p : Polynomial ℂ)
    (hp : ∀ d, starRingEnd ℂ (p.coeff d) = p.coeff d) (d : ℕ) :
    starRingEnd ℂ ((polynomialGenerator C₀ p).coeff d) =
      (polynomialGenerator C₀ p).coeff d := by
  rw [polynomialGenerator_coeff]
  simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, map_one,
    Complex.conj_ofReal, hp]

/-- The coefficient series is real on real inputs at real times. -/
theorem polynomialFlow_coeff_conj (C₀ : Coefficients) (t : ℝ) (p : Polynomial ℝ) (d : ℕ) :
    starRingEnd ℂ ((polynomialFlow C₀ (t : ℂ) (p.map (algebraMap ℝ ℂ))).coeff d) =
      (polynomialFlow C₀ (t : ℂ) (p.map (algebraMap ℝ ℂ))).coeff d := by
  have hi (k : ℕ) : ∀ d,
      starRingEnd ℂ (((polynomialGenerator C₀)^[k] (p.map (algebraMap ℝ ℂ))).coeff d) =
        ((polynomialGenerator C₀)^[k] (p.map (algebraMap ℝ ℂ))).coeff d := by
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply']
      exact polynomialGenerator_coeff_conj C₀ _ ih d
  rw [polynomialFlow_coeff_eq_tsum, Complex.conj_tsum]
  apply tsum_congr
  intro k
  simp [hi]

/-- Taking real parts in the real flow loses no information. -/
theorem ofReal_realPolynomialFlow (C₀ : Coefficients) (t : ℝ) (p : Polynomial ℝ) (y : ℝ) :
    (realPolynomialFlow C₀ t p y : ℂ) =
      (polynomialFlow C₀ (t : ℂ) (p.map (algebraMap ℝ ℂ))).eval (y : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  rw [polynomialFlow_eval_eq_sum]
  simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [polynomialFlow_coeff_conj]

/-- The real Newton polynomial agrees exactly with the complex terminal basis. -/
def realNewtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : Polynomial ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin N => k < j), (X - C (x k))

@[simp] theorem map_realNewtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (realNewtonTerminalPolynomial x j).map (algebraMap ℝ ℂ) =
      newtonTerminalPolynomial x j := by
  simp [realNewtonTerminalPolynomial, newtonTerminalPolynomial, Polynomial.map_prod]

/-- The §5 backward-flow determinant evaluated at real terminal points. -/
theorem det_backwardFlow_newtonTerminalPolynomial_real {N : ℕ}
    (C₀ : Coefficients) (t : ℝ) (x y : Fin N → ℝ) :
    (Matrix.of (fun i j => realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i))).det =
      Real.exp (-t * vandermondeEigenvalue C₀ N) * vandermonde y := by
  apply Complex.ofReal_injective
  have he (i j : Fin N) :
      (realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i) : ℂ) =
        (polynomialFlow C₀ (-(t : ℂ)) (newtonTerminalPolynomial x j)).eval (y i : ℂ) := by
    simpa only [Complex.ofReal_neg, map_realNewtonTerminalPolynomial] using
      ofReal_realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i)
  have hm : (algebraMap ℝ ℂ).mapMatrix
      (Matrix.of (fun i j => realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i))) =
      Matrix.of (fun i j =>
        (polynomialFlow C₀ (-(t : ℂ)) (newtonTerminalPolynomial x j)).eval (y i : ℂ)) := by
    ext i j
    exact he i j
  have hd := (algebraMap ℝ ℂ).map_det
    (Matrix.of (fun i j => realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i)))
  rw [hm] at hd
  change ((Matrix.of (fun i j =>
    realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) (y i))).det : ℂ) = _ at hd
  rw [hd, det_backwardFlow_newtonTerminalPolynomial, det_vandermonde_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The exact exponential normalizer in §5 is cancelled by the terminal determinant. -/
theorem backwardNewton_normalizer_cancel {N : ℕ} (C₀ : Coefficients) (t : ℝ)
    (x y : Fin N → ℝ) :
    Real.exp (t * vandermondeEigenvalue C₀ N) *
      (Matrix.of (fun i j => realPolynomialFlow C₀ (-t)
        (realNewtonTerminalPolynomial x j) (y i))).det = vandermonde y := by
  rw [det_backwardFlow_newtonTerminalPolynomial_real, ← mul_assoc, ← Real.exp_add]
  simp [neg_mul]

/-- The ordered product of the Newton leading denominators is the Vandermonde. -/
theorem prod_newton_prefix_denominators {N : ℕ} (x : Fin N → ℝ) :
    (∏ i : Fin N, ∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (x i - x k)) =
      vandermonde x := by
  classical
  unfold vandermonde
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]

/-- The lower triangular row transformation from evaluations to ordinary Newton
divided differences. Its use as a confluent divided difference at tied initial
nodes is not asserted: inverses here have the field's totalized meaning. -/
def newtonDividedDifferenceWeights {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := fun i j =>
  if j ≤ i then
    (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ j), (x j - x k))⁻¹
  else 0

/-- The determinant of the divided-difference row transformation is `1/Δ(x)`. -/
theorem det_newtonDividedDifferenceWeights {N : ℕ} (x : Fin N → ℝ) :
    (newtonDividedDifferenceWeights x).det = (vandermonde x)⁻¹ := by
  classical
  have htri : (newtonDividedDifferenceWeights x).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    simp [newtonDividedDifferenceWeights, not_le.mpr hlt]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hdiag (i : Fin N) : newtonDividedDifferenceWeights x i i =
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (x i - x k))⁻¹ := by
    simp only [newtonDividedDifferenceWeights, le_refl, ite_true]
    congr 2
    ext k
    simp [lt_iff_le_and_ne]
  simp_rw [hdiag]
  rw [Finset.prod_inv_distrib, prod_newton_prefix_denominators]

/-- Ordinary distinct-node Newton divided-difference rows of an evaluation matrix. -/
def newtonDividedDifferenceRows {N : ℕ} (x : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  newtonDividedDifferenceWeights x * M

/-- The explicit row sum used for the `Q` functions in §5. -/
theorem newtonDividedDifferenceRows_apply {N : ℕ} (x : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    newtonDividedDifferenceRows x M i j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≤ i),
        M m j / ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m - x k) := by
  classical
  simp only [newtonDividedDifferenceRows, Matrix.mul_apply, newtonDividedDifferenceWeights,
    Finset.sum_filter, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp [mul_comm]

/-- Divided-difference row operations remove exactly the initial Vandermonde. -/
theorem det_newtonDividedDifferenceRows {N : ℕ} (x : Fin N → ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    (newtonDividedDifferenceRows x M).det = M.det / vandermonde x := by
  rw [newtonDividedDifferenceRows, Matrix.det_mul, det_newtonDividedDifferenceWeights]
  ring

/-- The one-time factorization underlying Proposition 5.3: the initial Newton
row determinant times the backward-flow terminal determinant equals the Doob density. For distinct starts, the initial rows are literal divided differences;
passing them to coincident starts by continuous extension is a separate theorem. -/

theorem doobDensity_eq_newton_transition_factorization {N : ℕ} (C₀ : Coefficients)
    (p : ScalarDensity) (t : ℝ) (x y : Fin N → ℝ) :
    doobDensity C₀ p t x y =
      (newtonDividedDifferenceRows x (Matrix.of (fun i j => p t (x i) (y j)))).det *
        (Matrix.of (fun i j => realPolynomialFlow C₀ (-t)
          (realNewtonTerminalPolynomial x j) (y i))).det := by
  rw [doobDensity, det_newtonDividedDifferenceRows,
    det_backwardFlow_newtonTerminalPolynomial_real]
  have hdet : (Matrix.of (fun i j : Fin N => p t (x i) (y j))).det =
      Matrix.det (fun i j : Fin N => p t (x i) (y j)) := rfl
  rw [hdet]
  ring

/-- At distinct starting locations all ordinary Newton row denominators are
nonzero, so the row-sum formula uses the literal divided differences from §5. -/
theorem newtonDividedDifference_denominator_ne_zero {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) (i m : Fin N) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m - x k)) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_filter.mp hk).2.2 (hx h).symm

/-- The initial Vandermonde is nonzero at distinct starting locations. -/
theorem vandermonde_ne_zero_of_injective {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) : vandermonde x ≠ 0 := by
  classical
  unfold vandermonde
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hj).2.ne (hx h).symm)

end
end ExactSolIPS
