module

public import InterlacingDiffusions.Reflection.IntervalPushPotential
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! The potential counts the genuine contact pushes through their
Stieltjes measures and bounds the finite-variation terms of the walls. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

theorem stieltjes_real_Icc_of_zero (k : StieltjesFunction ℝ≥0)
    (hk : Continuous k) (hk0 : k 0 = 0) (T : ℝ≥0) : k.measure.real (Icc 0 T) = k T := by
  rw [measureReal_def, StieltjesFunction.measure_Icc,
    hk.continuousAt.continuousWithinAt.leftLim_eq, hk0, sub_zero]
  exact ENNReal.toReal_ofReal (hk0 ▸ k.mono (show (0 : ℝ≥0) ≤ T from zero_le))

/-- The coefficient of the lower push is (+1) on its actual support
and the coefficient of the upper push is (-1) on its actual support. -/
theorem TwoWallSolution.intervalPushPotential_contact {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (hsep : ∀ t, l t < r t) (T : ℝ≥0) :
    let f (t : ℝ≥0) := deriv (fun x => intervalPushPotential (l t) x (r t)) (S.path t)
    (∫ t in Icc 0 T, f t ∂S.lowerPush.measure) -
      (∫ t in Icc 0 T, f t ∂S.upperPush.measure) =
        S.lowerPush T + S.upperPush T := by
  dsimp only
  have hL : (fun t => deriv (fun x => intervalPushPotential (l t) x (r t)) (S.path t))
      =ᵐ[S.lowerPush.measure.restrict (Icc 0 T)] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae S.ae_lower_contact] with t ht
    simp only [ht, (deriv_intervalPushPotential_wall_contacts (hsep t)).1]
  have hU : (fun t => deriv (fun x => intervalPushPotential (l t) x (r t)) (S.path t))
      =ᵐ[S.upperPush.measure.restrict (Icc 0 T)] (fun _ => (-1 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae S.ae_upper_contact] with t ht
    simp only [ht, (deriv_intervalPushPotential_wall_contacts (hsep t)).2]
  rw [integral_congr_ae hL, integral_congr_ae hU, setIntegral_const, setIntegral_const,
    stieltjes_real_Icc_of_zero S.lowerPush S.continuous_lower S.lower_zero,
    stieltjes_real_Icc_of_zero S.upperPush S.continuous_upper S.upper_zero, smul_eq_mul, smul_eq_mul]
  ring

private theorem intervalPushPotential_abs_integral_le (k : StieltjesFunction ℝ≥0)
    (hk : Continuous k) (hk0 : k 0 = 0) (T : ℝ≥0) (f : ℝ≥0 → ℝ)
    (hf : ∀ t, |f t| ≤ 1) :
    |∫ t in Icc 0 T, f t ∂k.measure| ≤ k T := by
  have hfin : k.measure (Icc 0 T) < ⊤ := by rw [k.measure_Icc]; exact ENNReal.ofReal_lt_top
  simpa only [Real.norm_eq_abs, one_mul, stieltjes_real_Icc_of_zero k hk hk0 T] using
    norm_setIntegral_le_of_norm_le_const (f := f) (C := 1) hfin (fun t _ => by
      simpa only [Real.norm_eq_abs] using hf t)

theorem TwoWallSolution.intervalPushPotential_wall_integrals {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (hsep : ∀ t, l t < r t) (T : ℝ≥0)
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (hk0 : k 0 = 0) :
    |∫ t in Icc 0 T, deriv (fun v => intervalPushPotential v (S.path t) (r t)) (l t)
        ∂k.measure| ≤ k T ∧
    |∫ t in Icc 0 T, deriv (fun v => intervalPushPotential (l t) (S.path t) v) (r t)
        ∂k.measure| ≤ k T := by
  constructor
  · apply intervalPushPotential_abs_integral_le k hk hk0 T
    exact fun t => (deriv_intervalPushPotential_abs_le_one
      (S.lower_bound t) (S.upper_bound t) (hsep t)).2.1
  · apply intervalPushPotential_abs_integral_le k hk hk0 T
    exact fun t => (deriv_intervalPushPotential_abs_le_one
      (S.lower_bound t) (S.upper_bound t) (hsep t)).2.2

end InterlacingDiffusions.Reflection
