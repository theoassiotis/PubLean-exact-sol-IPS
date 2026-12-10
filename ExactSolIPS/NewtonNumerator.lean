module

public import ExactSolIPS.Kernels
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Polynomial
open scoped BigOperators

namespace ExactSolIPS

noncomputable section

/-- Multiplicative Newton telescoping as an identity of polynomials.
This remains valid for repeated starting points and on the diagonal. -/
theorem newtonNumerator_mul_X_sub_C {N : ℕ} (x : Fin N → ℝ) (z : ℂ) :
    (X - C z) * newtonNumerator x z =
      rootPolynomial x - C ((rootPolynomial x).eval z) := by
  classical
  have hadd (i : Fin N) :
      C (z - (x i : ℂ)) + (X - C z) = (X - C (x i : ℂ)) := by
    rw [map_sub]
    ring
  have h := Finset.prod_add_ordered (R := Polynomial ℂ) Finset.univ
    (fun i : Fin N => C (z - (x i : ℂ))) (fun _ => X - C z)
  simp_rw [hadd] at h
  simp only [← map_prod] at h
  unfold rootPolynomial newtonNumerator
  rw [Finset.mul_sum]
  have hs :
      (∑ i : Fin N, (X - C z) *
        ((∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (X - C (x k : ℂ))) *
          C (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))))) =
      ∑ i : Fin N, (X - C z) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (X - C (x k : ℂ))) *
          C (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  exact eq_sub_iff_add_eq.mpr (by simpa [rootPolynomial, eval_prod, add_comm] using h.symm)

/-- The corrected numerator is the divided difference of the root polynomial,
with the multiplicative form also covering `w=z`. -/
theorem newtonNumerator_eval_telescoping {N : ℕ} (x : Fin N → ℝ) (w z : ℂ) :
    (w - z) * (newtonNumerator x z).eval w =
      (rootPolynomial x).eval w - (rootPolynomial x).eval z := by
  have h := congrArg (Polynomial.eval w) (newtonNumerator_mul_X_sub_C x z)
  simpa only [eval_mul, eval_sub, eval_X, eval_C] using h

/-- Off the diagonal the numerator equals the ordinary divided difference. -/
theorem newtonNumerator_eval_dividedDifference {N : ℕ} (x : Fin N → ℝ) (w z : ℂ)
    (hwz : w ≠ z) :
    (newtonNumerator x z).eval w =
      ((rootPolynomial x).eval w - (rootPolynomial x).eval z) / (w - z) := by
  apply (eq_div_iff (sub_ne_zero.mpr hwz)).mpr
  simpa [mul_comm] using newtonNumerator_eval_telescoping x w z

/-- The removable diagonal value is the derivative of the root polynomial. -/
theorem newtonNumerator_eval_diagonal {N : ℕ} (x : Fin N → ℝ) (z : ℂ) :
    (newtonNumerator x z).eval z = (rootPolynomial x).derivative.eval z := by
  have h := congrArg (fun p : Polynomial ℂ => p.derivative.eval z)
    (newtonNumerator_mul_X_sub_C x z)
  simpa [derivative_mul, derivative_sub] using h

/-- The unreduced ordered sum at the end of §5 equals the corrected numerator
normalization. Only its genuine root denominator needs to be nonzero; the
identity also holds on the removable diagonal and for repeated nodes. -/
theorem newtonNumerator_eval_div_root_eq_unreduced {N : ℕ} (x : Fin N → ℝ)
    (w z : ℂ) (hz : (rootPolynomial x).eval z ≠ 0) :
    (newtonNumerator x z).eval w / (rootPolynomial x).eval z =
      ∑ i : Fin N,
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (w - (x k : ℂ))) /
          (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (x k : ℂ))) := by
  classical
  unfold newtonNumerator
  simp only [eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit :
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (x k : ℂ))) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) =
          (rootPolynomial x).eval z := by
    simpa [rootPolynomial, eval_prod] using
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => k ≤ i)
        (fun k => z - (x k : ℂ))
  have hab :
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (x k : ℂ))) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ))) ≠ 0 := by
    rwa [hsplit]
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
  rw [← hsplit]
  field_simp

/-- The first, valid divided-difference equality in the final display of §5. -/
theorem unreduced_eq_root_dividedDifference {N : ℕ} (x : Fin N → ℝ)
    (w z : ℂ) (hz : (rootPolynomial x).eval z ≠ 0) (hwz : w ≠ z) :
    (∑ i : Fin N,
      (∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (w - (x k : ℂ))) /
        (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i), (z - (x k : ℂ)))) =
      ((rootPolynomial x).eval w / (rootPolynomial x).eval z - 1) / (w - z) := by
  rw [← newtonNumerator_eval_div_root_eq_unreduced x w z hz,
    newtonNumerator_eval_dividedDifference x w z hwz]
  have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
  field_simp

end
end ExactSolIPS
