import ExactSolIPS.Model
import LaguerreEvolution.Internal.CountableStoppingApproximation

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- Continuous martingales remain martingales after stopping at any stopping
time. The optional stopping times used for each observation are bounded by
that deterministic observation horizon. -/
theorem Martingale.stoppedProcess_of_continuous_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hc : ∀ ω, Continuous (fun t => M t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess M τ) F μ := by
  classical
  have hAdapt := hM.stronglyAdapted.stoppedProcess hc hτ
  have hInt (t : ℝ≥0) : Integrable (stoppedProcess M τ t) μ := by
    exact (continuous_martingale_bounded_stopped_mean F M hM (Eventually.of_forall hc)
      (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ((isStoppingTime_const F t).min hτ) t
      (fun _ => min_le_left _ _)).1
  refine ⟨hAdapt, fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hInt t)
    (fun _ _ _ => (hInt s).integrableOn) ?_ (hAdapt s).aestronglyMeasurable
  intro A hA _
  let η : Ω → WithTop ℝ≥0 := A.piecewise (fun _ => (t : WithTop ℝ≥0))
    (fun _ => (s : WithTop ℝ≥0))
  have hη : IsStoppingTime F η :=
    (isStoppingTime_const F t).piecewise_of_le (isStoppingTime_const F s)
      (fun _ => by exact_mod_cast hst) (fun _ => le_rfl) hA
  have hηt (ω : Ω) : min (η ω) (τ ω) ≤ (t : WithTop ℝ≥0) := by
    apply (min_le_left _ _).trans
    by_cases hω : ω ∈ A
    · simpa only [η, Set.piecewise, ite_eq_left hω] using (le_rfl : (t : WithTop ℝ≥0) ≤ t)
    · simpa only [η, Set.piecewise, ite_eq_right hω] using WithTop.coe_le_coe.mpr hst
  have hMean := (continuous_martingale_bounded_stopped_mean F M hM (Eventually.of_forall hc)
    (fun ω => min (η ω) (τ ω)) (hη.min hτ) t hηt).2
  have hMeanS := (continuous_martingale_bounded_stopped_mean F M hM (Eventually.of_forall hc)
    (fun ω => min (s : WithTop ℝ≥0) (τ ω)) ((isStoppingTime_const F s).min hτ) s
    (fun _ => min_le_left _ _)).2
  have hObs : stoppedValue M (fun ω => min (η ω) (τ ω)) =
      A.piecewise (stoppedProcess M τ t) (stoppedProcess M τ s) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [stoppedValue, stoppedProcess, η, Set.piecewise, hω]
  have hAm : MeasurableSet A := F.le s A hA
  rw [hObs, integral_piecewise hAm (hInt t).integrableOn (hInt s).integrableOn] at hMean
  change (∫ ω, stoppedProcess M τ s ω ∂μ) = _ at hMeanS
  have hSplit := integral_add_compl hAm (hInt s)
  linarith only [hMean, hMeanS, hSplit]

/-- Stopping preserves strong adaptation for almost-everywhere continuous
processes when every ambient null set belongs to the time-zero filtration. -/
theorem StronglyAdapted.stoppedProcess_of_ae_continuous_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : StronglyAdapted F M) (hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[F 0] N)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    StronglyAdapted F (stoppedProcess M τ) := by
  classical
  let N := {ω | ¬Continuous (fun t => M t ω)}
  have hNμ : μ N = 0 := ae_iff.mp hc
  have hN : MeasurableSet[F 0] N := hNull N hNμ
  let M' (t : ℝ≥0) : Ω → ℝ := N.piecewise (fun _ => 0) (M t)
  have hAdapt' : StronglyAdapted F M' := fun t =>
    stronglyMeasurable_const.piecewise (F.mono bot_le _ hN) (hM t)
  have hCont' (ω : Ω) : Continuous (fun t => M' t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [M', Set.piecewise, ite_eq_left hω] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [M', Set.piecewise, ite_eq_right hω] using
        (show Continuous (fun t => M t ω) from not_not.mp hω)
  have hStopped' := hAdapt'.stoppedProcess hCont' hτ
  have hOff (t : ℝ≥0) (ω : Ω) (hω : ω ∉ N) :
      stoppedProcess M' τ t ω = stoppedProcess M τ t ω := by
    simp only [stoppedProcess, M', Set.piecewise, ite_eq_right hω]
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  have hAt : MeasurableSet[F t] N := F.mono bot_le _ hN
  have hBad : MeasurableSet[F t] ((stoppedProcess M τ t ⁻¹' A) ∩ N) :=
    F.mono bot_le _ (hNull _ (measure_mono_null inter_subset_right hNμ))
  have hSet : stoppedProcess M τ t ⁻¹' A =
      ((stoppedProcess M' τ t ⁻¹' A) \ N) ∪ ((stoppedProcess M τ t ⁻¹' A) ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp only [mem_preimage, mem_union, Set.mem_sdiff, mem_inter_iff, hω, not_true_eq_false,
        and_false, false_or, and_true]
    · simp only [mem_preimage, mem_union, Set.mem_sdiff, mem_inter_iff, hω, not_false_eq_true,
        and_true, and_false, or_false, hOff t ω hω]
  rw [hSet]
  exact ((hStopped' t).measurable hA).diff hAt |>.union hBad

/-- Under null completeness at time zero, almost-everywhere continuous
martingales retain the martingale property after any stopping time in the
original filtration. -/
theorem Martingale.stoppedProcess_of_ae_continuous_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[F 0] N)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess M τ) F μ := by
  classical
  let N := {ω | ¬Continuous (fun t => M t ω)}
  have hNμ : μ N = 0 := ae_iff.mp hc
  have hN : MeasurableSet[F 0] N := hNull N hNμ
  let M' (t : ℝ≥0) : Ω → ℝ := N.piecewise (fun _ => 0) (M t)
  have hAdapt' : StronglyAdapted F M' := fun t =>
    stronglyMeasurable_const.piecewise (F.mono bot_le _ hN) (hM.stronglyAdapted t)
  have hCont' (ω : Ω) : Continuous (fun t => M' t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [M', Set.piecewise, ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [M', Set.piecewise, ite_eq_right hω] using (show Continuous (fun t => M t ω) from not_not.mp hω)
  have hAE (t : ℝ≥0) : M t =ᵐ[μ] M' t := by
    filter_upwards [hc] with ω hω
    simp only [M', Set.piecewise, ite_eq_right (show ω ∉ N from not_not.mpr hω)]
  have hM' : Martingale M' F μ := hM.congr hAdapt' hAE
  have hStopped' := Martingale.stoppedProcess_of_continuous_paths hM' hCont' hτ
  have hOff (t : ℝ≥0) (ω : Ω) (hω : ω ∉ N) :
      stoppedProcess M' τ t ω = stoppedProcess M τ t ω := by
    simp only [stoppedProcess, M', Set.piecewise, ite_eq_right hω]
  have hStoppedAE (t : ℝ≥0) : stoppedProcess M' τ t =ᵐ[μ] stoppedProcess M τ t := by
    filter_upwards [hc] with ω hω
    exact hOff t ω (not_not.mpr hω)
  exact hStopped'.congr
    (StronglyAdapted.stoppedProcess_of_ae_continuous_paths hM.stronglyAdapted hc hNull hτ)
    hStoppedAE

end ExactSolIPS

#print axioms ExactSolIPS.Martingale.stoppedProcess_of_continuous_paths
#print axioms ExactSolIPS.Martingale.stoppedProcess_of_ae_continuous_paths

#print axioms ExactSolIPS.StronglyAdapted.stoppedProcess_of_ae_continuous_paths
