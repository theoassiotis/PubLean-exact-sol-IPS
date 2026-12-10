module

public import ExactSolIPS.PolynomialFlow

@[expose] public section

open Polynomial
open scoped BigOperators

namespace ExactSolIPS

noncomputable section

/-- The even polynomial test used for compact-time moment estimates. -/
def lyapunovPolynomial (m : ℕ) : Polynomial ℂ :=
  (1 + X ^ 2) ^ m

@[simp]
theorem eval_lyapunovPolynomial (m : ℕ) (x : ℝ) :
    (lyapunovPolynomial m).eval (x : ℂ) = ((1 + x ^ 2) ^ m : ℝ) := by
  simp [lyapunovPolynomial]

theorem lyapunovPolynomial_natDegree_le (m : ℕ) :
    (lyapunovPolynomial m).natDegree ≤ 2 * m := by
  unfold lyapunovPolynomial
  rw [Nat.mul_comm]
  apply natDegree_pow_le_of_le
  exact natDegree_add_le_of_degree_le (by simp) (by simp)

private theorem norm_ofReal_pow_le_lyapunov (x : ℝ) {i m : ℕ} (hi : i ≤ 2 * m) :
    ‖(x : ℂ)‖ ^ i ≤ (1 + x ^ 2) ^ m := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (one_le_pow₀ (by linarith [sq_nonneg x]))
  · calc
      |x| ^ i ≤ |x| ^ (2 * m) := pow_le_pow_right₀ (le_of_not_ge hx) hi
      _ = (x ^ 2) ^ m := by rw [pow_mul, sq_abs]
      _ ≤ (1 + x ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg _) (by linarith) _

/-- Every degree-`≤ 2m` polynomial is dominated on the real axis by the
same positive growth weight. The constant is the finite sum of coefficient norms. -/
theorem polynomial_norm_eval_le_lyapunov (f : Polynomial ℂ) (m : ℕ)
    (hf : f.natDegree ≤ 2 * m) (x : ℝ) :
    ‖f.eval (x : ℂ)‖ ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) * (1 + x ^ 2) ^ m := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i * (x : ℂ) ^ i‖ :=
      norm_sum_le ..
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ * (1 + x ^ 2) ^ m := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (norm_ofReal_pow_le_lyapunov x (hi'.trans hf)) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Generator Lyapunov bound for uniformly stopped even moments. It is global
in the spatial variable and independent of the compact chart or localization. -/
theorem polynomialGenerator_lyapunov_bound (C₀ : Coefficients) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      ‖(polynomialGenerator C₀ (lyapunovPolynomial m)).eval (x : ℂ)‖
        ≤ K * (1 + x ^ 2) ^ m := by
  let f := polynomialGenerator C₀ (lyapunovPolynomial m)
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  exact polynomial_norm_eval_le_lyapunov f m
    ((polynomialGenerator_natDegree_le _ _).trans (lyapunovPolynomial_natDegree_le m))

/-- The real generator bound used in the Grönwall comparison. -/
theorem polynomialGenerator_lyapunov_re_bound (C₀ : Coefficients) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      ((polynomialGenerator C₀ (lyapunovPolynomial m)).eval (x : ℂ)).re
        ≤ K * (1 + x ^ 2) ^ m := by
  obtain ⟨K, hK, h⟩ := polynomialGenerator_lyapunov_bound C₀ m
  exact ⟨K, hK, fun x => (Complex.re_le_norm _).trans (h x)⟩

end
end ExactSolIPS
