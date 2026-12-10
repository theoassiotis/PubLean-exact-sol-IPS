import ExactSolIPS.DoobTilt
import InfiniteDyson.DysonVandermondeCalculus

open ExactSolIPS
open scoped BigOperators

noncomputable section

/-- The IPS oriented product equals the actual determinant used in the
checked Vandermonde derivative result. -/
theorem ipsVandermonde_eq_upstream {n : ℕ} :
    (ExactSolIPS.vandermonde : (Fin n → ℝ) → ℝ) = InterlacingDiffusions.vandermonde := by
  funext x
  rw [InterlacingDiffusions.vandermonde_eq_prod]
  unfold ExactSolIPS.vandermonde
  have h (i : Fin n) : (Finset.univ.filter (fun j : Fin n => i < j)) = Finset.Ioi i := by
    ext j
    simp
  simp_rw [h]

/-- The logarithmic derivative of the IPS Vandermonde gives the exact
repulsion in each coordinate of (25), with coefficient `2a`. -/
theorem ipsRepulsiveDrift_eq_vandermonde_log_derivative {n : ℕ}
    (C : Coefficients) (x : Fin n → ℝ) (hx : StrictMono x) (i : Fin n) :
    repulsiveDrift C i x = C.b (x i) + 2 * C.a (x i) *
      (fderiv ℝ ExactSolIPS.vandermonde x (Pi.single i 1) / ExactSolIPS.vandermonde x) := by
  rw [ipsVandermonde_eq_upstream, InfiniteDyson.fderiv_dysonVandermonde_single_div hx i]
  simp only [repulsiveDrift, one_div]

#print axioms ipsRepulsiveDrift_eq_vandermonde_log_derivative
