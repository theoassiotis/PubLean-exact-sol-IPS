module

public import ExactSolIPS.Model
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace ExactSolIPS

/-- The expectation of a localized martingale is constant on any horizon
on which its path has an integrable absolute envelope. This discharges the
dominated removal of localization in the polynomial Dynkin calculation. -/
theorem IsLocalMartingale.integral_eq_of_pathBound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale μ F M)
    (T : ℝ≥0) {G : Ω → ℝ} (hG : Integrable G μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖M t ω‖ ≤ G ω) :
    ∫ ω, M T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  obtain ⟨τ, _, hCofinal, hMart⟩ := hM
  have hBoundStop (n : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedProcess M (τ n) T ω‖ ≤ G ω := by
    filter_upwards [hBound] with ω hω
    exact hω ((min (T : WithTop ℝ≥0) (τ n ω)).untopA)
      (WithTop.untopA_le (min_le_left _ _))
  have hStopLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => stoppedProcess M (τ n) T ω) atTop (𝓝 (M T ω)) := by
    filter_upwards [hCofinal] with ω hω
    obtain ⟨n, hn⟩ := hω.2 T
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (stoppedProcess_eq_of_le (hn.le.trans (hω.1 hk))).symm
  have hLimit := tendsto_integral_of_dominated_convergence G
    (fun n => ((hMart n).integrable T).1) hG hBoundStop hStopLimit
  have hZero (n : ℕ) (ω : Ω) : stoppedProcess M (τ n) 0 ω = M 0 ω :=
    stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le)
  have hEq (n : ℕ) : ∫ ω, stoppedProcess M (τ n) T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
    calc
      _ = ∫ ω, condExp (F 0) μ (stoppedProcess M (τ n) T) ω ∂μ :=
        (integral_condExp (F.le 0)).symm
      _ = ∫ ω, stoppedProcess M (τ n) 0 ω ∂μ :=
        integral_congr_ae ((hMart n).condExp_ae_eq (show 0 ≤ T from zero_le))
      _ = _ := integral_congr_ae (ae_of_all _ (hZero n))
  exact tendsto_nhds_unique hLimit (tendsto_const_nhds.congr (fun n => (hEq n).symm))

end ExactSolIPS
