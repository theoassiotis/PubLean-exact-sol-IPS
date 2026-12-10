module

public import ExactSolIPS.PolynomialFlow
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

open Polynomial
open scoped BigOperators Topology

namespace ExactSolIPS

set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The actual finite partial sums of the defining series (10), evaluated at `(t,z)`. -/
def polynomialFlowPartialSum (C₀ : Coefficients) (p : Polynomial ℂ) (K : ℕ)
    (tz : ℂ × ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, (tz.1 ^ k / (k.factorial : ℂ)) *
    ((polynomialGenerator C₀)^[k] p).eval tz.2

/-- Finite evaluation with any upper bound on the polynomial degree. -/
theorem polynomial_eval_eq_sum_of_natDegree_le (n : ℕ) (p : Polynomial ℂ)
    (hp : p.natDegree ≤ n) (z : ℂ) :
    p.eval z = ∑ i : Fin (n + 1), p.coeff (i : ℕ) * z ^ (i : ℕ) := by
  have h := polynomialReconstruction_coordinates n p hp
  simpa [polynomialReconstruction, polynomialCoordinates, eval_finsetSum] using
    congrArg (fun q : Polynomial ℂ => q.eval z) h.symm

/-- A summable majorant, uniform on the closed complex bidisc of radii `R,S`. -/
def polynomialFlowSeriesMajorant (C₀ : Coefficients) (p : Polynomial ℂ)
    (R S : ℝ) (k : ℕ) : ℝ :=
  ∑ d : Fin (p.natDegree + 1),
    ‖((R : ℂ) ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).coeff (d : ℕ)‖ * S ^ (d : ℕ)

theorem polynomialFlowSeriesMajorant_summable (C₀ : Coefficients) (p : Polynomial ℂ)
    (R S : ℝ) : Summable (polynomialFlowSeriesMajorant C₀ p R S) := by
  classical
  have h : ∀ s : Finset (Fin (p.natDegree + 1)), Summable (fun k : ℕ =>
      ∑ d ∈ s, ‖((R : ℂ) ^ k / (k.factorial : ℂ)) *
        ((polynomialGenerator C₀)^[k] p).coeff (d : ℕ)‖ * S ^ (d : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      simpa only [Finset.sum_insert hd] using
        ((polynomialFlow_coeff_norm_summable C₀ (R : ℂ) p d).mul_right
          (S ^ (d : ℕ))).add ih
  exact h Finset.univ

private theorem norm_time_term_le (t : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (ht : ‖t‖ ≤ R) (k : ℕ) (a : ℂ) :
    ‖(t ^ k / (k.factorial : ℂ)) * a‖ ≤
      ‖((R : ℂ) ^ k / (k.factorial : ℂ)) * a‖ := by
  have hnorm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  simp only [norm_mul, norm_div, norm_pow, hnorm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht k)
      (norm_nonneg _)) (norm_nonneg a)

theorem polynomialFlowSeriesTerm_norm_le (C₀ : Coefficients) (p : Polynomial ℂ)
    (R S : ℝ) (hR : 0 ≤ R) (_hS : 0 ≤ S) (k : ℕ) (tz : ℂ × ℂ)
    (ht : ‖tz.1‖ ≤ R) (hz : ‖tz.2‖ ≤ S) :
    ‖(tz.1 ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).eval tz.2‖ ≤
      polynomialFlowSeriesMajorant C₀ p R S k := by
  rw [polynomial_eval_eq_sum_of_natDegree_le p.natDegree _
    (polynomialGenerator_iterate_natDegree_le C₀ p k) tz.2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_assoc, norm_mul, norm_pow]
  exact mul_le_mul (norm_time_term_le tz.1 R hR ht k _)
    (pow_le_pow_left₀ (norm_nonneg tz.2) hz (d : ℕ))
    (pow_nonneg (norm_nonneg tz.2) _) (norm_nonneg _)

/-- Proposition 3.1: the defining series converges uniformly on every closed bidisc,
jointly in complex time and the complex spatial variable. -/
theorem polynomialFlow_tendstoUniformlyOn_bidisc (C₀ : Coefficients) (p : Polynomial ℂ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    TendstoUniformlyOn (polynomialFlowPartialSum C₀ p)
      (fun tz : ℂ × ℂ => (polynomialFlow C₀ tz.1 p).eval tz.2)
      Filter.atTop {tz : ℂ × ℂ | ‖tz.1‖ ≤ R ∧ ‖tz.2‖ ≤ S} := by
  have h := tendstoUniformlyOn_tsum_nat
    (polynomialFlowSeriesMajorant_summable C₀ p R S)
    (fun k tz (htz : ‖tz.1‖ ≤ R ∧ ‖tz.2‖ ≤ S) =>
      polynomialFlowSeriesTerm_norm_le C₀ p R S hR hS k tz htz.1 htz.2)
  simpa only [polynomialFlowPartialSum,
    (polynomialFlow_eval_hasSum C₀ _ _ p).tsum_eq] using! h

/-- The locally uniform convergence assertion in Proposition 3.1, expressed on
arbitrary compact subsets of the joint complex `(t,z)` space. -/
theorem polynomialFlow_tendstoUniformlyOn_compact (C₀ : Coefficients) (p : Polynomial ℂ)
    (K : Set (ℂ × ℂ)) (hK : IsCompact K) :
    TendstoUniformlyOn (polynomialFlowPartialSum C₀ p)
      (fun tz : ℂ × ℂ => (polynomialFlow C₀ tz.1 p).eval tz.2) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  apply (polynomialFlow_tendstoUniformlyOn_bidisc C₀ p (max R 0) (max R 0)
    (le_max_right _ _) (le_max_right _ _)).mono
  intro tz htz
  exact ⟨(norm_fst_le tz).trans ((hR tz htz).trans (le_max_left _ _)),
    (norm_snd_le tz).trans ((hR tz htz).trans (le_max_left _ _))⟩

/-- The defining series (10) converges locally uniformly on all of `ℂ × ℂ`. -/
theorem polynomialFlow_tendstoLocallyUniformly (C₀ : Coefficients) (p : Polynomial ℂ) :
    TendstoLocallyUniformly (polynomialFlowPartialSum C₀ p)
      (fun tz : ℂ × ℂ => (polynomialFlow C₀ tz.1 p).eval tz.2) Filter.atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  exact polynomialFlow_tendstoUniformlyOn_compact C₀ p

end
end ExactSolIPS
