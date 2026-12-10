module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! Localized polynomial residuals can be passed to a true martingale using a
uniform second-moment bound on the stopped residuals. The Hölder estimate and
uniform-integrability argument follow `InfiniteDyson.StieltjesMartingaleLimit`, in particular
`InfiniteDyson.uniformIntegrable_one_of_eLpNorm_two_le` and
`InfiniteDyson.martingale_of_ae_tendsto_of_uniformIntegrable`. Here the
martingale identity passes to the limit on each earlier event. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ExactSolIPS

noncomputable section

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem uniformIntegrable_one_of_uniform_L2 {ι : Type*} {X : ι → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (C : ℝ≥0) (hC : ∀ i, eLpNorm (X i) 2 μ ≤ C) :
    UniformIntegrable X 1 μ := by
  have hsmall (i : ι) (A : Set Ω) :
      eLpNorm (X i) 1 (μ.restrict A) ≤ (C : ℝ≥0∞) * μ A ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ.restrict A) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hX i).restrict
    rw [Measure.restrict_apply_univ] at h
    norm_num at h
    exact h.trans (mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hC i)) le_rfl)
  refine ⟨?_, ⟨C, fun i => ?_⟩⟩
  · unfold UnifIntegrable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := (C : ℝ≥0∞))
        ENNReal.coe_ne_top (by norm_num : 0 < (1 / 2 : ℝ))) (fun _ => bot_le) ?_
    intro ε
    exact iSup_le fun i => iSup_le fun A => iSup_le fun hA =>
      (hsmall i A).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hA (by norm_num)))
  · simpa only [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] using hsmall i univ

variable [NormedSpace ℝ E]

/-- A uniform second-moment bound upgrades almost-sure convergence to
convergence of expectations on every event, including the full space. -/
theorem integrable_and_tendsto_setIntegral_of_uniform_L2 {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (C : ℝ≥0) (hC : ∀ n, eLpNorm (X n) 2 μ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Integrable Y μ ∧ ∀ A : Set Ω,
      Tendsto (fun n => ∫ ω in A, X n ω ∂μ) atTop (𝓝 (∫ ω in A, Y ω ∂μ)) := by
  have hUI := uniformIntegrable_one_of_uniform_L2 hX C hC
  have hY := hUI.integrable_of_ae_tendsto hlim
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hX
    (memLp_one_iff_integrable.mpr hY) hUI.unifIntegrable hlim
  exact ⟨hY, tendsto_setIntegral_of_L1' Y
    (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (hUI.memLp n)) hL1⟩

variable [CompleteSpace E]

/-- If the stopped processes are true martingales and their second moments
are uniform in the cutoff at each fixed time, the process is a true martingale
in the same filtration. -/
theorem martingale_of_exhausted_stops_uniform_L2
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) (hM : StronglyAdapted F M)
    (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧ ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n ω)
    (hstop : ∀ n, Martingale (stoppedProcess M (τ n)) F μ)
    (hbound : ∀ t, ∃ C : ℝ≥0, ∀ n, eLpNorm (stoppedProcess M (τ n) t) 2 μ ≤ C) :
    Martingale M F μ := by
  have hlim (t : ℝ≥0) : Integrable (M t) μ ∧ ∀ A : Set Ω,
      Tendsto (fun n => ∫ ω in A, stoppedProcess M (τ n) t ω ∂μ) atTop (𝓝 (∫ ω in A, M t ω ∂μ)) := by
    obtain ⟨C, hC⟩ := hbound t
    apply integrable_and_tendsto_setIntegral_of_uniform_L2
      (fun n => ((hstop n).integrable t).aestronglyMeasurable) C hC
    filter_upwards [hτ] with ω hω
    obtain ⟨k, hk⟩ := hω.2 t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (stoppedProcess_eq_of_le (hk.le.trans (hω.1 hn))).symm
  refine ⟨hM, fun s t hst => Filter.EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hlim t).1
    (fun _ _ _ => (hlim s).1.integrableOn) _ (hM s).aestronglyMeasurable
  intro A hA _
  exact tendsto_nhds_unique ((hlim s).2 A)
    (((hlim t).2 A).congr fun n => ((hstop n).setIntegral_eq hst hA).symm)

end
end ExactSolIPS
