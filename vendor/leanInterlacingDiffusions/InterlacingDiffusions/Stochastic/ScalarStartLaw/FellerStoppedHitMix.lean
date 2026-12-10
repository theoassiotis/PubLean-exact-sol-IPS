module

public import InterlacingDiffusions.Stochastic.FellerCompactHitRestart
import Mathlib.Tactic

/-! Exact restriction of the surviving law to an actual finite stopped
anchor hit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {r₀ : ℝ} {E : ScalarInteriorExhaustion I r₀}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- On a measurable finite stopped event where the actual path hits the
interior anchor alive, the surviving terminal law is the mixture of its
actual killed rows at the remaining time. -/
theorem measure_alive_terminal_inter_stoppedHit_eq_elapsed_mix
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x q : I) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {D : Set Ω} (hD : MeasurableSet[hr.measurableSpace] D)
    (hCap : ∀ ω, r ω ≤ t)
    (hHit : ∀ᵐ ω ∂P, ω ∈ D → (r ω : WithTop ℝ≥0) < (F.interior x).lifetime ω ∧
      (F.interior x).path (r ω) ω = q.val) :
    P ({ω | (F.interior x).path t ω ∈ A ∧ (t : WithTop ℝ≥0) < (F.interior x).lifetime ω} ∩ D)
      = ∫⁻ ω in D, F.kernel R (q,t-r ω) A ∂P := by
  let X := F.interior x
  let s (ω : Ω) := t-r ω
  let Evt := {ω | X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω}
  let K := F.realStartKernel R
  have hs : Measurable[hr.measurableSpace] s := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub (stopping_time_nnreal_stopped_measurable hr)
  have hsum (ω : Ω) : r ω+s ω=t := add_tsub_cancel_of_le (hCap ω)
  have hD₀ := hr.measurableSpace_le _ hD
  have hLive : D ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω} =ᵐ[P] D := by
    filter_upwards [hHit] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h,(hω h).1⟩⟩
  have hLaw := F.restart_of_finite_stoppingTime_elapsed R hNull x hr s hs hD
  simp only [hsum] at hLaw
  rw [Measure.restrict_congr_set hLive] at hLaw
  let Z (ω : Ω) := (X.path (r ω) ω,s ω)
  have hZm : Measurable Z :=
    (X.path_joint_measurable.comp ((stopping_time_nnreal_measurable hr).prodMk measurable_id)).prodMk
      (hs.mono hr.measurableSpace_le le_rfl)
  have hYm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  calc
    P (Evt ∩ D) =
        (Measure.map (X.path t) (P.restrict (D ∩ {ω | (t : WithTop ℝ≥0) < X.lifetime ω}))) A := by
      rw [Measure.map_apply hYm hA, Measure.restrict_apply (hYm hA)]
      congr 1
      ext ω
      change (X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω) ∧ ω ∈ D ↔
        X.path t ω ∈ A ∧ ω ∈ D ∧ (t : WithTop ℝ≥0) < X.lifetime ω
      tauto
    _ = ∫⁻ ω in D, K (Z ω) A ∂P := by
      rw [hLaw, Measure.bind_apply hA K.measurable.aemeasurable]
      exact lintegral_map (K.measurable_coe hA) hZm
    _ = _ := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' hD₀).mpr
      filter_upwards [hHit] with ω hω hw
      change F.realStartKernel R (X.path (r ω) ω,s ω) A = F.kernel R (q,t-r ω) A
      rw [(hω hw).2, F.realStartKernel_apply_of_mem R _ q.property]
      rfl

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
