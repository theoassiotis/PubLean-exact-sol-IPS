module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

/-! The finite Lagrange determinant in the Katori–Tanemura representation
used in Assiotis–Li, Theorem 4.5. The algebra allows a linear polynomial
transform preserving the leading terms of monomials. -/

@[expose] public section

open Finset Matrix Polynomial

namespace InfiniteDyson

theorem finiteLagrange_eval {F : Type*} [Field F] {n : ℕ} (x : Fin n → F)
    (i : Fin n) (z : F) :
    (Lagrange.basis Finset.univ x i).eval z =
      ∏ j ∈ Finset.univ.erase i, (z - x j) / (x i - x j) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

/-- Evaluating a leading-term-preserving transform of the Lagrange basis
gives the same Vandermonde ratio as evaluating the basis itself. -/
theorem det_finiteLagrange_eval_of_monic_transform {F : Type*} [Field F] {n : ℕ}
    {x : Fin n → F} (hx : Function.Injective x) (y : Fin n → F)
    (T : F[X] →ₗ[F] F[X])
    (hdeg : ∀ i : Fin n, (T (X ^ i.val)).natDegree = i.val)
    (hmonic : ∀ i : Fin n, (T (X ^ i.val)).Monic) :
    (Matrix.of (fun i j : Fin n => (T (Lagrange.basis Finset.univ x i)).eval (y j))).det =
      (Matrix.vandermonde y).det / (Matrix.vandermonde x).det := by
  let P (i : Fin n) := Lagrange.basis Finset.univ x i
  let C : Matrix (Fin n) (Fin n) F := Matrix.of (fun i j => (P j).coeff i)
  have hdegree (i : Fin n) : (P i).natDegree < n := by
    rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ i), Finset.card_fin]
    have := i.isLt
    omega
  have hExpansion (i : Fin n) :
      P i = ∑ j : Fin n, (P i).coeff j • (X ^ j.val : F[X]) := by
    have hp := (P i).as_sum_range_C_mul_X_pow' (hdegree i)
    rw [← Fin.sum_univ_eq_sum_range] at hp
    simpa only [← Polynomial.smul_eq_C_mul] using hp
  have hEval (v : Fin n → F) (A : F[X] →ₗ[F] F[X]) :
      Matrix.of (fun i j : Fin n => (A (P j)).eval (v i)) =
        (Matrix.of (fun i j : Fin n => (A (X ^ j.val)).eval (v i))) * C := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, hExpansion j, map_sum, Polynomial.eval_finsetSum]
    simp only [map_smul, Polynomial.eval_smul, smul_eq_mul, Matrix.of_apply, C]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hInterp : (Matrix.vandermonde x) * C = 1 := by
    have he := hEval x (LinearMap.id : F[X] →ₗ[F] F[X])
    simp only [LinearMap.id_apply, Polynomial.eval_pow, Polynomial.eval_X] at he
    unfold Matrix.vandermonde
    rw [← he]
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, P]
    by_cases hij : i = j
    · subst j
      simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
    · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
  have hDetC : (Matrix.vandermonde x).det * C.det = 1 := by
    rw [← Matrix.det_mul, hInterp, Matrix.det_one]
  have hTrans :
      (Matrix.of (fun i j : Fin n => (T (P i)).eval (y j))).det =
        (Matrix.of (fun i j : Fin n => (T (P j)).eval (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  change (Matrix.of (fun i j : Fin n => (T (P i)).eval (y j))).det = _
  rw [hTrans, hEval y T, Matrix.det_mul,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y _ hdeg hmonic]
  apply (eq_div_iff (Matrix.det_vandermonde_ne_zero_iff.mpr hx)).mpr
  rw [mul_assoc, mul_comm C.det, hDetC, mul_one]

end InfiniteDyson
