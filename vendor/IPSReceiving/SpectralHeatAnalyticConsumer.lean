import InterlacingDiffusions.Analysis.PositiveSemigroupDerivative
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Factorial bounds and multiplication for the logarithmic spectral
multipliers of a symmetric contraction heat semigroup. The positive-time
factor makes every multiplier continuous at the spectral point zero. -/

open Set
open scoped NNReal Topology
open InterlacingDiffusions.Analysis

noncomputable section
namespace ExactSolIPS

/-- The real spectral function for the `n`-th time derivative at positive time. -/
def logarithmicPower (t : ℝ) (n : ℕ) (x : ℝ) : ℝ := (Real.log x)^n * x^t

theorem logarithmicPower_continuousOn (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (logarithmicPower t n) (Ici 0) := by
  induction n generalizing t with
  | zero =>
    rw [show logarithmicPower t 0 = (fun x : ℝ => x^t) from
      funext fun x => by simp only [logarithmicPower, pow_zero, one_mul]]
    exact fun x _ => (Real.continuousAt_rpow_const x t (Or.inr ht.le)).continuousWithinAt
  | succ n ih =>
    have hh : 0 < t/2 := by positivity
    have h₁ : ContinuousOn (fun x : ℝ => Real.log x * x^(t/2)) (Ici 0) := by
      have hq := continuous_log_mul_rpow_pos_nnreal.comp
        (continuous_const.prodMk continuous_real_toNNReal :
          Continuous (fun x : ℝ => ((⟨t/2,hh⟩ : Ioi (0:ℝ)), x.toNNReal)))
      apply hq.continuousOn.congr
      intro x hx
      change _ = Real.log (x.toNNReal : ℝ) * (x.toNNReal : ℝ) ^ (t/2)
      rw [Real.coe_toNNReal _ hx]
    apply ((ih hh).mul h₁).congr
    intro x hx
    have hsplit : x^t = x^(t/2)*x^(t/2) := by
      rw [← Real.rpow_add_of_nonneg hx hh.le hh.le, add_halves]
    change (Real.log x)^(n+1)*x^t = ((Real.log x)^n*x^(t/2))*(Real.log x*x^(t/2))
    rw [hsplit,pow_succ]
    ring

theorem logarithmicPower_norm_le {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 0 < t) (n : ℕ) : ‖logarithmicPower t n x‖ ≤ (n.factorial : ℝ) / t^n := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [logarithmicPower,Real.zero_rpow ht.ne',div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _)]
  have hh : Real.log x ≤ 0 := Real.log_nonpos h.le hx'
  rw [logarithmicPower, norm_mul, norm_pow, Real.norm_eq_abs (Real.log x), abs_of_nonpos hh,
    Real.norm_eq_abs (x^t), abs_of_nonneg (Real.rpow_nonneg hx _), Real.rpow_def_of_pos h]
  have he := Real.pow_div_factorial_le_exp (t * -Real.log x) (mul_nonneg ht.le (neg_nonneg.mpr hh)) n
  apply (le_div_iff₀ (pow_pos ht _)).2
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  calc
    _ = (t * -Real.log x)^n * Real.exp (Real.log x*t) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (t * -Real.log x) * (n.factorial : ℝ)) * Real.exp (Real.log x*t) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac).mp he) (Real.exp_pos _).le
    _ = (n.factorial : ℝ) * (Real.exp (t * -Real.log x) * Real.exp (Real.log x*t)) := by ring
    _ = _ := by rw [← Real.exp_add, show t * -Real.log x + Real.log x * t = 0 by ring,
      Real.exp_zero, mul_one]

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded multiplier assembled by the same continuous functional
calculus as the actual reversible scalar semigroup. -/
def logarithmicOperator (A : H →L[ℂ] H) (t : ℝ) (n : ℕ) : H →L[ℂ] H :=
  cfc (logarithmicPower t n) A

theorem logarithmicOperator_zero_order (A : H →L[ℂ] H) (hA : 0 ≤ A) (t : ℝ) :
    logarithmicOperator A t 0 = CFC.rpow A t := by
  change logarithmicOperator A t 0 = A ^ t
  rw [CFC.rpow_eq_cfc_real hA, logarithmicOperator]
  congr 1
  funext x
  simp only [logarithmicPower, pow_zero, one_mul]

theorem logarithmicOperator_first_order (A : H →L[ℂ] H) (t : ℝ) :
    logarithmicOperator A t 1 = cfc (fun x : ℝ => Real.log x * x^t) A := by
  unfold logarithmicOperator
  congr 1
  funext x
  simp only [logarithmicPower, pow_one]

theorem logarithmicOperator_mul (A : H →L[ℂ] H) (hA : 0 ≤ A)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (m n : ℕ) :
    logarithmicOperator A s m * logarithmicOperator A t n =
      logarithmicOperator A (s+t) (m+n) := by
  have hpos (x : ℝ) (hx : x ∈ spectrum ℝ A) : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  unfold logarithmicOperator
  rw [← cfc_mul _ _ _ ((logarithmicPower_continuousOn m hs).mono hpos)
    ((logarithmicPower_continuousOn n ht).mono hpos)]
  apply cfc_congr
  intro x hx
  simp only [logarithmicPower, pow_add, Real.rpow_add_of_nonneg (hpos x hx) hs.le ht.le]
  ring

theorem logarithmicOperator_norm_le (A : H →L[ℂ] H)
    (hA : 0 ≤ A) (hNorm : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖logarithmicOperator A t n‖ ≤ (n.factorial : ℝ) / t^n := by
  rcases subsingleton_or_nontrivial H with h | h
  · rw [Subsingleton.elim (logarithmicOperator A t n) 0, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _)
  · apply norm_cfc_le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _))
    intro x hx
    exact logarithmicPower_norm_le (spectrum_nonneg_of_nonneg hA hx)
      ((Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hNorm)) ht n

end Operator

#print axioms logarithmicOperator_mul
#print axioms logarithmicOperator_norm_le

end ExactSolIPS
