module

public import ExactSolIPS.VandermondeFlow
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open MeasureTheory Polynomial
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Consecutive nonzero scalar ratios telescope over a finite labelled chain. -/
theorem prod_adjacent_ratios {M : ℕ} (v : Fin (M + 2) → ℝ) (hv : ∀ i, v i ≠ 0) :
    (∏ i : Fin (M + 1), v i.succ / v i.castSucc) = v (Fin.last (M + 1)) / v 0 := by
  have h := congrArg (fun u : ℝˣ => (u : ℝ))
    (Fin.prod_Iic_div (Fin.last M) (fun i => Units.mk0 (v i) (hv i)))
  have hset : Finset.Iic (Fin.last M) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [hset] at h
  simpa using h

/-- Consecutive real time increments telescope on the same finite chain. -/
theorem sum_adjacent_time_increments {M : ℕ} (t : Fin (M + 2) → ℝ) :
    (∑ i : Fin (M + 1), (t i.succ - t i.castSucc)) = t (Fin.last (M + 1)) - t 0 := by
  have h := Fin.sum_Iic_sub (Fin.last M) t
  have hset : Finset.Iic (Fin.last M) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [hset] at h
  simpa using h

/-- A scalar transition determinant for one edge of a finite observation chain. -/
def scalarTransitionDeterminant {N : ℕ} (p : ScalarDensity) (s : ℝ)
    (x y : Fin N → ℝ) : ℝ := Matrix.det (fun i j => p s (x i) (y j))

/-- The entire product of Doob densities telescopes exactly, preserving
all transition determinants and the complete Vandermonde and exponential factors.
Only nonvanishing row Vandermondes is needed for this pointwise algebra. -/
theorem prod_doobDensity_telescoping {N M : ℕ} (C₀ : Coefficients) (p : ScalarDensity)
    (t : Fin (M + 2) → ℝ) (y : Fin (M + 2) → Fin N → ℝ)
    (hy : ∀ i, Function.Injective (y i)) :
    (∏ i : Fin (M + 1), doobDensity C₀ p (t i.succ - t i.castSucc)
      (y i.castSucc) (y i.succ)) =
        Real.exp (-(t (Fin.last (M + 1)) - t 0) * vandermondeEigenvalue C₀ N) *
          (vandermonde (y (Fin.last (M + 1))) / vandermonde (y 0)) *
            ∏ i : Fin (M + 1), scalarTransitionDeterminant p
              (t i.succ - t i.castSucc) (y i.castSucc) (y i.succ) := by
  classical
  have hv (i : Fin (M + 2)) : vandermonde (y i) ≠ 0 :=
    vandermonde_ne_zero_of_injective _ (hy i)
  have he (i : Fin (M + 1)) :
      doobDensity C₀ p (t i.succ - t i.castSucc) (y i.castSucc) (y i.succ) =
      Real.exp (-(t i.succ - t i.castSucc) * vandermondeEigenvalue C₀ N) *
        (vandermonde (y i.succ) / vandermonde (y i.castSucc)) *
          scalarTransitionDeterminant p (t i.succ - t i.castSucc) (y i.castSucc) (y i.succ) := by
    unfold doobDensity scalarTransitionDeterminant
    ring
  simp_rw [he, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, ← Finset.sum_mul]
  have ht : (∑ i : Fin (M + 1), -(t i.succ - t i.castSucc)) =
      -(t (Fin.last (M + 1)) - t 0) := by
    rw [Finset.sum_neg_distrib, sum_adjacent_time_increments]
  rw [ht, prod_adjacent_ratios (fun i => vandermonde (y i)) hv]

/-- Pointwise strict-start multitime factorization (73)/(78). There are `M+1`
observations after the initial row `y 0`, with complete times in `Fin (M+2)`.
The initial determinant consists of literal Newton divided-difference rows;
the terminal determinant is the backward-flow monic Newton basis. The proof
works for arbitrary time labels, hence in particular strictly increasing positive
observation times with `t 0=0`. -/
theorem strict_multitime_density_factorization {N M : ℕ} (C₀ : Coefficients)
    (p : ScalarDensity) (t : Fin (M + 2) → ℝ) (y : Fin (M + 2) → Fin N → ℝ)
    (hy : ∀ i, StrictMono (y i)) :
    (∏ i : Fin (M + 1), doobDensity C₀ p (t i.succ - t i.castSucc)
      (y i.castSucc) (y i.succ)) =
      (newtonDividedDifferenceRows (y 0)
        (Matrix.of (fun i j => p (t (Fin.succ 0) - t 0) (y 0 i) (y (Fin.succ 0) j)))).det *
      (∏ i : Fin M, scalarTransitionDeterminant p
        (t i.succ.succ - t i.succ.castSucc) (y i.succ.castSucc) (y i.succ.succ)) *
      (Matrix.of (fun i j => realPolynomialFlow C₀
        (-(t (Fin.last (M + 1)) - t 0)) (realNewtonTerminalPolynomial (y 0) j)
          (y (Fin.last (M + 1)) i))).det := by
  rw [prod_doobDensity_telescoping C₀ p t y (fun i => (hy i).injective),
    det_newtonDividedDifferenceRows, det_backwardFlow_newtonTerminalPolynomial_real,
    Fin.prod_univ_succ]
  have hm : (Matrix.of (fun i j : Fin N =>
      p (t (Fin.succ 0) - t 0) (y 0 i) (y (Fin.succ 0) j))).det =
        scalarTransitionDeterminant p (t (Fin.succ 0) - t 0) (y 0) (y (Fin.succ 0)) := rfl
  rw [hm]
  simp only [Fin.castSucc_zero]
  ring

/-- The exact ordered-chamber continuous Andréief input for the monomial basis.
The chamber integral is absolutely integrable; no factorial is lost, because
this is the ordered chamber rather than the full labelled product space. -/
def HasOrderedAndreiefMonomialIdentity {N : ℕ} (I : Interval) (p : ScalarDensity)
    (t : ℝ) (x : Fin N → ℝ) : Prop :=
  IntegrableOn (fun y => scalarTransitionDeterminant p t x y * vandermonde y)
      {y | strictChamber I y} (Measure.pi fun _ : Fin N => volume) ∧
    (∫ y in {y | strictChamber I y},
      (scalarTransitionDeterminant p t x y * vandermonde y : ℂ)
        ∂(Measure.pi fun _ : Fin N => volume)) =
      (Matrix.of (fun i j : Fin N =>
        ∫ u in I.carrier, (p t (x i) u : ℂ) * (u : ℂ) ^ j.val)).det

/-- Ordered Andréief and the monomial moments suffice for the Vandermonde
calculation, independently of how the scalar density is packaged. -/
theorem ordered_vandermonde_eigenrelation_of_monomial_moments {N : ℕ} (I : Interval)
    (C₀ : Coefficients) (p : ScalarDensity) (t : ℝ) (x : Fin N → ℝ)
    (hm : ∀ i j : Fin N,
      (∫ u in I.carrier, (p t (x i) u : ℂ) * (u : ℂ) ^ j.val) =
        (polynomialFlow C₀ (t : ℂ) (X ^ j.val)).eval (x i : ℂ))
    (handreief : HasOrderedAndreiefMonomialIdentity I p t x) :
    (∫ y in {y | strictChamber I y}, scalarTransitionDeterminant p t x y * vandermonde y
      ∂(Measure.pi fun _ : Fin N => volume)) =
        Real.exp (t * vandermondeEigenvalue C₀ N) * vandermonde x := by
  have h := handreief.2
  simp_rw [hm] at h
  rw [det_polynomialFlow_monomials, det_vandermonde_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rw [h]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]

/-- A scalar transition law with the source polynomial moments satisfies the
ordered Vandermonde eigenrelation once the Andréief identity is available. -/
theorem ordered_vandermonde_eigenrelation {N : ℕ} (I : Interval) (C₀ : Coefficients)
    (p : ScalarTransitions I C₀) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ I.carrier) (hmoment : PolynomialDensityAgreement I C₀ p)
    (handreief : HasOrderedAndreiefMonomialIdentity I p.density t x) :
    (∫ y in {y | strictChamber I y}, scalarTransitionDeterminant p.density t x y * vandermonde y
      ∂(Measure.pi fun _ : Fin N => volume)) =
        Real.exp (t * vandermondeEigenvalue C₀ N) * vandermonde x := by
  refine ordered_vandermonde_eigenrelation_of_monomial_moments I C₀ p.density t x (fun i j => ?_) handreief
  simpa only [eval_pow, eval_X] using (hmoment (X ^ j.val) t ht (x i) (hx i)).2.symm

/-- Normalization on the strict ordered chamber. This only uses the finitely
many scalar monomial moments needed for its Vandermonde determinant. -/
theorem doobDensity_integral_eq_one_of_monomial_moments {N : ℕ} (I : Interval)
    (C₀ : Coefficients) (p : ScalarDensity) (t : ℝ) (x : Fin N → ℝ)
    (hx : StrictMono x)
    (hm : ∀ i j : Fin N,
      (∫ u in I.carrier, (p t (x i) u : ℂ) * (u : ℂ) ^ j.val) =
        (polynomialFlow C₀ (t : ℂ) (X ^ j.val)).eval (x i : ℂ))
    (handreief : HasOrderedAndreiefMonomialIdentity I p t x) :
    IntegrableOn (doobDensity C₀ p t x) {y | strictChamber I y} (Measure.pi fun _ : Fin N => volume) ∧
      (∫ y in {y | strictChamber I y}, doobDensity C₀ p t x y
        ∂(Measure.pi fun _ : Fin N => volume)) = 1 := by
  have heq : doobDensity C₀ p t x = fun y =>
      (Real.exp (-t * vandermondeEigenvalue C₀ N) / vandermonde x) *
        (scalarTransitionDeterminant p t x y * vandermonde y) := by
    funext y
    unfold doobDensity scalarTransitionDeterminant
    ring
  rw [heq]
  refine ⟨handreief.1.const_mul _, ?_⟩
  rw [integral_const_mul, ordered_vandermonde_eigenrelation_of_monomial_moments I C₀ p t x hm handreief]
  have hv : vandermonde x ≠ 0 := vandermonde_ne_zero_of_injective x hx.injective
  have hexp : Real.exp (-t * vandermondeEigenvalue C₀ N) *
      Real.exp (t * vandermondeEigenvalue C₀ N) = 1 := by
    rw [← Real.exp_add]
    simp [neg_mul]
  calc
    _ = (Real.exp (-t * vandermondeEigenvalue C₀ N) *
        Real.exp (t * vandermondeEigenvalue C₀ N)) * (vandermonde x / vandermonde x) := by ring
    _ = 1 := by rw [hexp, div_self hv, mul_one]

/-- Normalization of the Doob density from scalar polynomial moments
and the ordered Andréief identity. -/
theorem doobDensity_integral_eq_one_of_orderedAndreief {N : ℕ} (I : Interval)
    (C₀ : Coefficients) (p : ScalarTransitions I C₀) (t : ℝ) (ht : 0 < t)
    (x : Fin N → ℝ) (hx : strictChamber I x)
    (hmoment : PolynomialDensityAgreement I C₀ p)
    (handreief : HasOrderedAndreiefMonomialIdentity I p.density t x) :
    IntegrableOn (doobDensity C₀ p.density t x) {y | strictChamber I y}
      (Measure.pi fun _ : Fin N => volume) ∧
      (∫ y in {y | strictChamber I y}, doobDensity C₀ p.density t x y
        ∂(Measure.pi fun _ : Fin N => volume)) = 1 := by
  refine doobDensity_integral_eq_one_of_monomial_moments I C₀ p.density t x hx.2 (fun i j => ?_) handreief
  simpa only [eval_pow, eval_X] using (hmoment (X ^ j.val) t ht (x i) (hx.1 i)).2.symm

end
end ExactSolIPS
