module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Pathwise Euler approximation for an integral equation with additive
continuous forcing. The grid estimate uses only the local oscillation of
the true solution and the Lipschitz constant of its drift. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Compare an Euler scheme to an exact path driven by the same additive
forcing. The assumed cell-oscillation bound can be taken to zero using
uniform continuity of the solution on the observation interval. -/
theorem additiveEuler_grid_error {β : ℝ → ℝ} {L : ℝ≥0} (hβ : LipschitzWith L β)
    {Y W : ℝ → ℝ} (hY : Continuous Y) {t : ℕ → ℝ} (ht : Monotone t)
    {q : ℕ → ℝ} {N : ℕ} (hInit : q 0 = Y (t 0))
    (hPath : ∀ i < N, Y (t (i + 1)) - Y (t i) = W (t (i + 1)) - W (t i) +
      ∫ s in t i..t (i + 1), β (Y s))
    (hEuler : ∀ i < N, q (i + 1) - q i = W (t (i + 1)) - W (t i) +
      (t (i + 1) - t i) * β (q i))
    {η : ℝ} (hη : 0 ≤ η)
    (hOsc : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), |Y (t i) - Y s| ≤ η) :
    ∀ k ≤ N, |q k - Y (t k)| ≤ (Real.exp ((L : ℝ) * (t k - t 0)) - 1) * η := by
  let E (i : ℕ) := |q i - Y (t i)|
  have hRec (i : ℕ) (hi : i < N) :
      E (i + 1) ≤ E i + (L : ℝ) * (E i + η) * (t (i + 1) - t i) := by
    have htstep : t i ≤ t (i + 1) := ht i.le_succ
    have hBound (s : ℝ) (hs : s ∈ Ι (t i) (t (i + 1))) :
        ‖β (q i) - β (Y s)‖ ≤ (L : ℝ) * (E i + η) := by
      have hs' : s ∈ Icc (t i) (t (i + 1)) := by
        rw [uIoc_of_le htstep] at hs
        exact Ioc_subset_Icc_self hs
      have hDiff := abs_sub_le (q i) (Y (t i)) (Y s)
      have hLip := hβ.dist_le_mul (q i) (Y s)
      rw [Real.dist_eq, Real.dist_eq] at hLip
      rw [Real.norm_eq_abs]
      exact hLip.trans (mul_le_mul_of_nonneg_left
        (hDiff.trans (add_le_add_right (hOsc i hi s hs') _)) L.coe_nonneg)
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hBound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htstep)] at hInt
    have hEq : q (i + 1) - Y (t (i + 1)) = q i - Y (t i) +
        ∫ s in t i..t (i + 1), β (q i) - β (Y s) := by
      have hI : IntervalIntegrable (fun s => β (Y s)) volume (t i) (t (i + 1)) :=
        (hβ.continuous.comp hY).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := β (q i))) hI,
        intervalIntegral.integral_const, smul_eq_mul]
      linarith only [hPath i hi, hEuler i hi]
    change |q (i + 1) - Y (t (i + 1))| ≤ _
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add_right hInt _)
  have hMain (k : ℕ) (hk : k ≤ N) : E k + η ≤ Real.exp ((L : ℝ) * (t k - t 0)) * η := by
    induction k with
    | zero => simp [E, hInit]
    | succ i ih =>
      have hi : i < N := Nat.lt_of_succ_le hk
      have hNonneg : 0 ≤ E i + η := add_nonneg (abs_nonneg _) hη
      have hExp : (L : ℝ) * (t (i + 1) - t i) + 1 ≤
          Real.exp ((L : ℝ) * (t (i + 1) - t i)) := Real.add_one_le_exp _
      calc
        E (i + 1) + η ≤ ((L : ℝ) * (t (i + 1) - t i) + 1) * (E i + η) := by
          linarith only [hRec i hi]
        _ ≤ Real.exp ((L : ℝ) * (t (i + 1) - t i)) * (E i + η) :=
          mul_le_mul_of_nonneg_right hExp hNonneg
        _ ≤ Real.exp ((L : ℝ) * (t (i + 1) - t i)) *
            (Real.exp ((L : ℝ) * (t i - t 0)) * η) :=
          mul_le_mul_of_nonneg_left (ih hi.le) (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  intro k hk
  change E k ≤ _
  linarith only [hMain k hk]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
