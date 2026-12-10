module

public import ExactSolIPS.PolynomialGrowth
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set
open scoped Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- A continuous Volterra inequality gives the exponential estimate used
in the stopped polynomial moment calculation. Apply the differential
Grönwall theorem to the integral majorant. -/
theorem le_exp_of_continuous_volterra
    {f : ℝ → ℝ} (hf : Continuous f) {A K T : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hNonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hMajor : ∀ t ∈ Icc 0 T, f t ≤ A + K * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 T, f t ≤ A * Real.exp (K * t) := by
  let g := fun t : ℝ => A + K * ∫ s in (0 : ℝ)..t, f s
  have hDeriv (t : ℝ) : HasDerivAt g (K * f t) t :=
    (((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul K).const_add A)
  have hCont : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hDeriv t).continuousAt)
  have hBound : ∀ s ∈ Ico 0 T, ‖K * f s‖ ≤ K * ‖g s‖ + 0 := by
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hsf := hNonneg s hs'
    have hsg : f s ≤ g s := hMajor s hs'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hsf),
      add_zero, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hsg.trans (le_abs_self _)) hK
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun t => K * f t) (a := 0) (b := T) (δ := A) (K := K) (ε := 0)
    hCont.continuousOn (fun s _ => (hDeriv s).hasDerivWithinAt)
    (by simp [g, Real.norm_eq_abs, abs_of_nonneg hA]) hBound
  intro t ht
  have hg : f t ≤ g t := hMajor t ht
  have hgt : g t ≤ ‖g t‖ := le_abs_self _
  simpa only [gronwallBound_ε0, sub_zero] using hg.trans (hgt.trans (h t ht))

/-- The even moment of a scalar process frozen at a chosen stopping time. -/
def stoppedLyapunovMoment {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (τ : Ω → WithTop ℝ≥0) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (1 + (stoppedProcess P.path τ t.toNNReal ω 0) ^ 2) ^ m ∂P.law

/-- The generator contribution to the stopped Dynkin formula. The strict
stopping cutoff is integrated against Lebesgue time. -/
def stoppedLyapunovRate {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (C₀ : Coefficients) (τ : Ω → WithTop ℝ≥0) (m : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  if (t.toNNReal : WithTop ℝ≥0) < τ ω then
    ((polynomialGenerator C₀ (lyapunovPolynomial m)).eval (P.path t.toNNReal ω 0 : ℂ)).re
  else 0

/-- The stopped Dynkin identity, the local integrability facts of a compact
chart, and the generator bound imply an even moment estimate whose
constant is independent of the stopping time and compact chart. -/
theorem stoppedLyapunovMoment_le_exp
    {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) (C₀ : Coefficients)
    (τ : Ω → WithTop ℝ≥0) (m : ℕ) (x : ℝ) {K T : ℝ} (hK : 0 ≤ K)
    (hGen : ∀ y : ℝ, ((polynomialGenerator C₀ (lyapunovPolynomial m)).eval (y : ℂ)).re
      ≤ K * (1 + y ^ 2) ^ m)
    (hCont : Continuous (stoppedLyapunovMoment P τ m))
    (hStateInt : ∀ t ∈ Icc 0 T,
      Integrable (fun ω => (1 + (stoppedProcess P.path τ t.toNNReal ω 0)^2)^m) P.law)
    (hRateInt : ∀ t ∈ Icc 0 T, Integrable (stoppedLyapunovRate P C₀ τ m t) P.law)
    (hTimeInt : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => ∫ ω, stoppedLyapunovRate P C₀ τ m s ω ∂P.law) volume 0 t)
    (hDynkin : ∀ t ∈ Icc 0 T, stoppedLyapunovMoment P τ m t =
      (1 + x ^ 2) ^ m + ∫ s in (0 : ℝ)..t, ∫ ω, stoppedLyapunovRate P C₀ τ m s ω ∂P.law) :
    ∀ t ∈ Icc 0 T, stoppedLyapunovMoment P τ m t ≤ (1 + x ^ 2) ^ m * Real.exp (K * t) := by
  have hNonneg (t : ℝ) : 0 ≤ stoppedLyapunovMoment P τ m t :=
    integral_nonneg (fun _ => by positivity)
  apply le_exp_of_continuous_volterra hCont (by positivity) hK (fun t _ => hNonneg t)
  intro t ht
  rw [← intervalIntegral.integral_const_mul, hDynkin t ht]
  apply add_le_add le_rfl
  apply intervalIntegral.integral_mono_on ht.1 (hTimeInt t ht)
    (hCont.intervalIntegrable 0 t |>.const_mul K)
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [stoppedLyapunovMoment, ← integral_const_mul]
  apply integral_mono (hRateInt s hs') ((hStateInt s hs').const_mul K)
  intro ω
  unfold stoppedLyapunovRate
  split_ifs with h
  · change _ ≤ K * (1 + (stoppedProcess P.path τ s.toNNReal ω 0) ^ 2) ^ m
    rw [stoppedProcess_eq_of_le h.le]
    exact hGen _
  · positivity

end
end ExactSolIPS
