module

public import ExactSolIPS.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Polynomial
open scoped BigOperators

namespace ExactSolIPS

noncomputable section

/-- The explicitly defined primitive is a right inverse of differentiation. -/
@[simp] theorem derivative_polynomialPrimitive (p : Polynomial ℝ) :
    derivative (polynomialPrimitive p) = p := by
  classical
  unfold polynomialPrimitive
  rw [derivative_sum]
  have h (m : ℕ) : derivative (monomial (m + 1) (p.coeff m / ((m : ℝ) + 1))) =
      monomial m (p.coeff m) := by
    rw [derivative_monomial_succ]
    congr 1
    exact div_mul_cancel₀ _ (by positivity)
  simp_rw [h]
  exact p.sum_monomial_eq

@[simp] theorem qPolynomial_zero (x : ℕ → ℝ) (n : ℕ) : qPolynomial x n 0 = 1 := rfl

@[simp] theorem derivative_qPolynomial_succ (x : ℕ → ℝ) (n k : ℕ) :
    derivative (qPolynomial x n (k + 1)) = -qPolynomial x (n - 1) k := by
  simp [qPolynomial]

@[simp] theorem eval_qPolynomial_succ (x : ℕ → ℝ) (n k : ℕ) :
    (qPolynomial x n (k + 1)).eval (x n) = 0 := by
  simp [qPolynomial]

theorem iterate_derivative_neg_real (p : Polynomial ℝ) (i : ℕ) :
    derivative^[i] (-p) = -(derivative^[i] p) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih]

/-- Triangular interpolation (7), including coincident nodes. -/
theorem qPolynomial_interpolation (x : ℕ → ℝ) (n k i : ℕ) :
    (derivative^[i] (qPolynomial x n k)).eval (x (n - i)) =
      if i = k then (-1 : ℝ) ^ k else 0 := by
  induction k generalizing n i with
  | zero =>
      cases i with
      | zero => simp
      | succ i => simp [iterate_derivative_one (Nat.succ_pos i)]
  | succ k ih =>
      cases i with
      | zero => simp
      | succ i =>
          rw [Function.iterate_succ_apply, derivative_qPolynomial_succ,
            iterate_derivative_neg_real, eval_neg]
          have hn : n - (i + 1) = (n - 1) - i := by omega
          rw [hn, ih]
          by_cases h : i = k <;> simp [h, pow_succ]

/-- The interpolation diagonal gives a nonzero highest derivative. -/
theorem qPolynomial_ne_zero (x : ℕ → ℝ) (n k : ℕ) : qPolynomial x n k ≠ 0 := by
  intro h
  have hi := qPolynomial_interpolation x n k k
  rw [h, iterate_derivative_zero, eval_zero, ite_eq_left rfl] at hi
  exact (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hi.symm

/-- The recursive construction has exactly the source degree. -/
@[simp] theorem natDegree_qPolynomial (x : ℕ → ℝ) (n k : ℕ) :
    (qPolynomial x n k).natDegree = k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have h := congrArg Polynomial.natDegree (derivative_qPolynomial_succ x n k)
      simp only [natDegree_derivative, natDegree_neg, ih] at h
      have hp : (qPolynomial x n (k + 1)).natDegree ≠ 0 := by
        intro hz
        have hd := derivative_of_natDegree_zero hz
        rw [derivative_qPolynomial_succ, neg_eq_zero] at hd
        exact qPolynomial_ne_zero x (n - 1) k hd
      omega

/-- Polynomial and analytic iterated derivatives agree pointwise. -/
theorem iteratedDeriv_polynomial_eval (p : Polynomial ℝ) (i : ℕ) :
    iteratedDeriv i (fun y => p.eval y) = fun y => (derivative^[i] p).eval y := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      simpa only [Function.iterate_succ_apply'] using (derivative^[i] p).deriv (x := y)

/-- Equation (7) expressed using ordinary iterated real derivatives. -/
theorem qPolynomial_iteratedDeriv_interpolation (x : ℕ → ℝ) (n k i : ℕ) :
    iteratedDeriv i (fun y => (qPolynomial x n k).eval y) (x (n - i)) =
      if i = k then (-1 : ℝ) ^ k else 0 := by
  rw [iteratedDeriv_polynomial_eval]
  exact qPolynomial_interpolation x n k i

/-- Triangular vanishing data determine the zero polynomial without distinct nodes. -/
theorem polynomial_eq_zero_of_triangular (x : ℕ → ℝ) (n k : ℕ)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ k)
    (hvan : ∀ i ≤ k, (derivative^[i] p).eval (x (n - i)) = 0) : p = 0 := by
  induction k generalizing n p with
  | zero =>
      have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      have hz := hvan 0 (by omega)
      rw [Function.iterate_zero_apply, Nat.sub_zero, hp, eval_C] at hz
      rw [hp, hz, map_zero]
  | succ k ih =>
      have hd : derivative p = 0 := by
        apply ih (n - 1) (derivative p)
        · exact (natDegree_derivative_le p).trans (by omega)
        · intro i hi
          have hh := hvan (i + 1) (by omega)
          simpa only [Function.iterate_succ_apply, Nat.sub_sub, Nat.add_comm 1 i]
            using hh
      have hp := eq_C_of_derivative_eq_zero hd
      have hz := hvan 0 (by omega)
      rw [Function.iterate_zero_apply, Nat.sub_zero, hp, eval_C] at hz
      rw [hp, hz, map_zero]

/-- Uniqueness in (7), already from the first `k+1` triangular conditions. -/
theorem qPolynomial_unique (x : ℕ → ℝ) (n k : ℕ) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ k)
    (hinterp : ∀ i ≤ k, (derivative^[i] p).eval (x (n - i)) =
      if i = k then (-1 : ℝ) ^ k else 0) : p = qPolynomial x n k := by
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_triangular x n k (p - qPolynomial x n k)
  · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
  · intro i hi
    rw [iterate_derivative_sub, eval_sub, hinterp i hi,
      qPolynomial_interpolation, sub_self]

/-- The source conditions for all `i<n` imply uniqueness when `k<n`. -/
theorem qPolynomial_unique_of_lt (x : ℕ → ℝ) (n k : ℕ) (hk : k < n)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ k)
    (hinterp : ∀ i < n, (derivative^[i] p).eval (x (n - i)) =
      if i = k then (-1 : ℝ) ^ k else 0) : p = qPolynomial x n k := by
  exact qPolynomial_unique x n k p hdeg (fun i hi => hinterp i (by omega))

/-- The leading coefficient has the source normalization. -/
theorem leadingCoeff_qPolynomial (x : ℕ → ℝ) (n k : ℕ) :
    (qPolynomial x n k).leadingCoeff = (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have h := congrArg Polynomial.leadingCoeff (derivative_qPolynomial_succ x n k)
      simp only [leadingCoeff_derivative, natDegree_qPolynomial, leadingCoeff_neg, ih] at h
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hf : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp at h ⊢
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm, mul_left_comm] using h

/-- Equality follows from matching derivatives and one matching value. -/
theorem polynomial_eq_of_derivative_eq_of_eval_eq (p q : Polynomial ℝ) (a : ℝ)
    (hd : derivative p = derivative q) (hv : p.eval a = q.eval a) : p = q := by
  apply sub_eq_zero.mp
  have hd0 : derivative (p - q) = 0 := by simp [hd]
  have hc := eq_C_of_derivative_eq_zero hd0
  have he : (p - q).eval a = 0 := by simp [hv]
  rw [hc, eval_C] at he
  rw [hc, he, map_zero]

/-- Differentiation rule for the normalized fully coincident polynomial. -/
theorem derivative_coincident_qPolynomial (a : ℝ) (k : ℕ) :
    derivative (C (1 / ((k + 1).factorial : ℝ)) * (C a - X) ^ (k + 1)) =
      -(C (1 / (k.factorial : ℝ)) * (C a - X) ^ k) := by
  have hscalar : (1 / ((k + 1).factorial : ℝ)) * ((k : ℝ) + 1) =
      1 / (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_pow_succ, derivative_sub, derivative_X, zero_sub]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, hscalar]
  ring

/-- Equation (9). Only the nodes actually relevant to this triangular polynomial
are required to coincide; no distinctness assumption is involved. -/
theorem qPolynomial_of_coincident (x : ℕ → ℝ) (n k : ℕ) (a : ℝ)
    (hnode : ∀ i < k, x (n - i) = a) :
    qPolynomial x n k = C (1 / (k.factorial : ℝ)) * (C a - X) ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      apply polynomial_eq_of_derivative_eq_of_eval_eq _ _ (x n)
      · rw [derivative_qPolynomial_succ, derivative_coincident_qPolynomial]
        rw [ih (n - 1) (by
          intro i hi
          have hh := hnode (i + 1) (by omega)
          simpa only [Nat.sub_sub, Nat.add_comm 1 i] using hh)]
      · rw [eval_qPolynomial_succ]
        have hn : x n = a := by simpa using hnode 0 (by omega)
        simp [hn]

/-- The fully coincident expression evaluated at a real variable. -/
theorem eval_qPolynomial_of_coincident (x : ℕ → ℝ) (n k : ℕ) (a y : ℝ)
    (hnode : ∀ i < k, x (n - i) = a) :
    (qPolynomial x n k).eval y = (a - y) ^ k / (k.factorial : ℝ) := by
  rw [qPolynomial_of_coincident x n k a hnode]
  simp [div_eq_mul_inv, mul_comm]

/-- Exact degree, using the degree convention that distinguishes the zero polynomial. -/
@[simp] theorem degree_qPolynomial (x : ℕ → ℝ) (n k : ℕ) :
    (qPolynomial x n k).degree = (k : WithBot ℕ) := by
  rw [degree_eq_natDegree (qPolynomial_ne_zero x n k), natDegree_qPolynomial]

/-- Analytic form of the uniqueness assertion in Definition 1.2. -/
theorem qPolynomial_unique_iteratedDeriv (x : ℕ → ℝ) (n k : ℕ) (hk : k < n)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ k)
    (hinterp : ∀ i < n, iteratedDeriv i (fun y => p.eval y) (x (n - i)) =
      if i = k then (-1 : ℝ) ^ k else 0) : p = qPolynomial x n k := by
  apply qPolynomial_unique_of_lt x n k hk p hdeg
  intro i hi
  simpa only [iteratedDeriv_polynomial_eval] using hinterp i hi

/-- Existence and uniqueness in Definition 1.2, equation (7), with exactly its
index range and ordinary iterated derivatives. The nodes may coincide. -/
theorem qPolynomial_existsUnique (x : ℕ → ℝ) (n k : ℕ) (hk : k < n) :
    ∃! p : Polynomial ℝ, p.degree = (k : WithBot ℕ) ∧
      ∀ i < n, iteratedDeriv i (fun y => p.eval y) (x (n - i)) =
        if i = k then (-1 : ℝ) ^ k else 0 := by
  refine ⟨qPolynomial x n k, ⟨degree_qPolynomial x n k, ?_⟩, ?_⟩
  · intro i _
    exact qPolynomial_iteratedDeriv_interpolation x n k i
  · intro p hp
    exact qPolynomial_unique_iteratedDeriv x n k hk p
      (natDegree_eq_of_degree_eq_some hp.1).le hp.2

end
end ExactSolIPS
