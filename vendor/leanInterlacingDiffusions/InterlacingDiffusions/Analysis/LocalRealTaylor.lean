module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic

/-! Relate the convergent scalar Taylor series in Lemma 6.2 of
*Interlacing Diffusions* to the Mathlib calculus of local power series. -/

@[expose] public section
noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions

/-- A convergent Taylor expansion in the scalar starting variable. -/
def HasLocalRealTaylor (f : ℝ → ℝ) (a : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, HasSum (fun n => a n * (y - x) ^ n) (f y)

theorem HasLocalRealTaylor.hasFPowerSeriesAt {f : ℝ → ℝ} {a : ℕ → ℝ} {x : ℝ}
    (h : HasLocalRealTaylor f a x) : HasFPowerSeriesAt f (.ofScalars ℝ a) x := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h
  let d : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hd : (0 : ℝ) < d := by exact half_pos hr
  have hdr : (d : ℝ) < r := by exact half_lt_self hr
  have hsum := hs (y := x + d) (by simpa [Real.dist_eq, abs_of_pos hd] using hdr)
  have hsummable : Summable (fun n => a n * (d : ℝ) ^ n) := by
    simpa only [add_sub_cancel_left] using hsum.summable
  have ht := hsummable.tendsto_atTop_zero
  have hb : ∀ᶠ n in atTop, ‖a n * (d : ℝ) ^ n‖ < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with n hn
    simpa only [dist_zero_right] using hn
  have hradius : (d : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    refine FormalMultilinearSeries.le_radius_of_eventually_le _ 1 (hb.mono fun n hn => ?_)
    have hdnorm : ‖(d : ℝ)‖ = (d : ℝ) := Real.norm_of_nonneg (le_of_lt hd)
    rw [norm_mul, norm_pow, hdnorm] at hn
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hn.le
  refine ⟨d, ⟨hradius, by exact_mod_cast hd, ?_⟩⟩
  intro y hy
  have hy' : ‖y‖ < (d : ℝ) := by simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  have hxy : dist (x + y) x < r := by
    simpa only [Real.dist_eq, add_sub_cancel_left, Real.norm_eq_abs] using hy'.trans hdr
  simpa only [add_sub_cancel_left, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using hs hxy

theorem HasLocalRealTaylor.analyticAt {f : ℝ → ℝ} {a : ℕ → ℝ} {x : ℝ}
    (h : HasLocalRealTaylor f a x) : AnalyticAt ℝ f x :=
  h.hasFPowerSeriesAt.analyticAt

/-- Scalar Taylor coefficients are the derivatives divided by factorials. -/
theorem HasLocalRealTaylor.coeff_eq_iteratedDeriv_div_factorial {f : ℝ → ℝ}
    {a : ℕ → ℝ} {x : ℝ} (h : HasLocalRealTaylor f a x) (n : ℕ) :
    a n = iteratedDeriv n f x / (n.factorial : ℝ) := by
  have he := h.hasFPowerSeriesAt.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) he

end InterlacingDiffusions
