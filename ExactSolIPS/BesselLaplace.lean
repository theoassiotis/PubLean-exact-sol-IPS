module

public import ExactSolIPS.BesselStanding
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace ExactSolIPS

noncomputable section

/-- The Laplace solution to the forward equation in remaining time for
the squared-Bessel generator `2x ∂² + δ ∂`. -/
def besselLaplace (δ rate s x : ℝ) : ℝ :=
  (1 + 2 * s * rate) ^ (-δ / 2) * Real.exp (-(rate / (1 + 2 * s * rate)) * x)

@[simp] theorem besselLaplace_time_zero (δ rate x : ℝ) :
    besselLaplace δ rate 0 x = Real.exp (-rate * x) := by
  simp [besselLaplace]

@[simp] theorem besselLaplace_parameter_zero (δ s x : ℝ) :
    besselLaplace δ 0 s x = 1 := by
  simp [besselLaplace]

theorem norm_besselLaplace_le_one {δ rate s x : ℝ} (hδ : 0 ≤ δ) (hrate : 0 ≤ rate)
    (hs : 0 ≤ s) (hx : 0 ≤ x) : ‖besselLaplace δ rate s x‖ ≤ 1 := by
  have hq : 1 ≤ 1 + 2 * s * rate := le_add_of_nonneg_right (by positivity)
  have hq0 : 0 < 1 + 2 * s * rate := zero_lt_one.trans_le hq
  have hf : (1 + 2 * s * rate) ^ (-δ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  have hg : Real.exp (-(rate / (1 + 2 * s * rate)) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hrate hq0.le)) hx)
  rw [besselLaplace, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hf (Real.exp_nonneg _)).trans (by simpa only [one_mul] using hg)

theorem hasDerivAt_besselLaplace_start (δ rate s x : ℝ) :
    HasDerivAt (besselLaplace δ rate s)
      (-(rate / (1 + 2 * s * rate)) * besselLaplace δ rate s x) x := by
  unfold besselLaplace
  have h := ((hasDerivAt_id x).const_mul (-(rate / (1 + 2 * s * rate)))).exp.const_mul
    ((1 + 2 * s * rate) ^ (-δ / 2))
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

theorem deriv_besselLaplace_start (δ rate s x : ℝ) :
    deriv (besselLaplace δ rate s) x = -(rate / (1 + 2 * s * rate)) * besselLaplace δ rate s x :=
  (hasDerivAt_besselLaplace_start δ rate s x).deriv

theorem iteratedDeriv_two_besselLaplace_start (δ rate s x : ℝ) :
    iteratedDeriv 2 (besselLaplace δ rate s) x =
      (rate / (1 + 2 * s * rate)) ^ 2 * besselLaplace δ rate s x := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (besselLaplace δ rate s) =
      fun y => -(rate / (1 + 2 * s * rate)) * besselLaplace δ rate s y :=
    funext (deriv_besselLaplace_start δ rate s)
  rw [he]
  rw [deriv_const_mul_field, deriv_besselLaplace_start]
  ring

theorem hasDerivAt_besselLaplace_time (δ rate s x : ℝ) (hs : 0 < 1 + 2 * s * rate) :
    HasDerivAt (fun r => besselLaplace δ rate r x)
      ((2 * x * (rate / (1 + 2 * s * rate)) ^ 2 - δ * (rate / (1 + 2 * s * rate))) *
        besselLaplace δ rate s x) s := by
  let q (r : ℝ) := 1 + 2 * r * rate
  have hq : HasDerivAt q (2 * rate) s := by
    simpa [q, Function.id_def] using (((hasDerivAt_id s).const_mul 2).mul_const rate).const_add 1
  have hq0 : 0 < q s := hs
  have hp := hq.rpow_const (p := -δ / 2) (Or.inl hq0.ne')
  have hκ := ((hasDerivAt_const s rate).div hq hq0.ne').neg.mul_const x
  have h := hp.mul hκ.exp
  simp only [Pi.div_apply, Pi.neg_apply, zero_mul, zero_sub] at h
  change HasDerivAt (fun r => (q r) ^ (-δ / 2) * Real.exp (-(rate / q r) * x)) _ s
  convert h using 1
  have hr : (q s) ^ (-δ / 2 - 1) = (q s) ^ (-δ / 2) / q s := by
    rw [Real.rpow_sub hq0, Real.rpow_one]
  change (2 * x * (rate / q s) ^ 2 - δ * (rate / q s)) *
      ((q s) ^ (-δ / 2) * Real.exp (-(rate / q s) * x)) = _
  rw [hr]
  field_simp [hq0.ne']
  ring

/-- The local generator equation, with the exact drift and diffusion of
the squared-Bessel specialization in (19). -/
theorem hasDerivAt_besselLaplace_generator (δ rate s x : ℝ) (hs : 0 < 1 + 2 * s * rate) :
    HasDerivAt (fun r => besselLaplace δ rate r x)
      ((bessel δ).a x * iteratedDeriv 2 (besselLaplace δ rate s) x +
        (bessel δ).b x * deriv (besselLaplace δ rate s) x) s := by
  rw [bessel_a, bessel_b, iteratedDeriv_two_besselLaplace_start, deriv_besselLaplace_start]
  convert hasDerivAt_besselLaplace_time δ rate s x hs using 1
  ring

end
end ExactSolIPS
