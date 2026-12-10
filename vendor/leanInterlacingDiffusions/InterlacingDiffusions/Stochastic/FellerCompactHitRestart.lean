module

public import InterlacingDiffusions.Stochastic.CompactExitScaleBoundaryTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeElapsedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHit
import Mathlib.Tactic

/-! Actual capped compact hits at source interior points and the resulting
bound via random-elapsed restart on the lifetime diffusion. -/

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

namespace ScalarCompactHorizonFamily

variable {l u : ℝ} (Q : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- A finite capped stopping time and a stopped-measurable event identify
the actual physical compact exit through an assigned wall by time T. -/
theorem exists_capped_exit_wall_event
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    {q : ℝ} (hq : q = l ∨ q = u) (T : ℝ≥0) :
    ∃ (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (D : Set Ω),
      MeasurableSet[hr.measurableSpace] D ∧ (∀ ω, r ω ≤ T) ∧
      (∀ᵐ ω ∂P, (ω ∈ D ↔ Q.exitNNReal ω ≤ T ∧ Q.exitLocation ω = q) ∧
        (ω ∈ D → r ω = Q.exitNNReal ω)) := by
  obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers T
  let S := Q.prefix_data j
  let r (ω : Ω) := min (Q.clock j ω) T
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) := by
    have h := S.exit_isStoppingTime.min (isStoppingTime_const ℱ T)
    simpa only [r, S, clock, WithTop.coe_min] using h
  let D : Set Ω := {ω | S.path (r ω) ω = q}
  have hD : MeasurableSet[hr.measurableSpace] D := by
    have hm := measurable_stoppedValue (S.adapted.isStronglyProgressive_of_continuous S.continuous_path) hr
    have h := hm (measurableSet_singleton q)
    simpa only [D, Set.preimage, mem_singleton_iff, stoppedValue, WithTop.untopA, WithTop.untopD_coe] using h
  refine ⟨r, hr, D, hD, fun _ => min_le_right _ _, ?_⟩
  have hseg := R.ordConnected.out hl hu
  filter_upwards [Q.exitTime_lt_top_ae R hlx hxu hc hk hl hu, Q.path_original_prefix R hlx hxu hseg,
    Q.before_exit_positive R hlx hxu hseg] with ω hfin hPath hBefore
  have hτ : (Q.exitNNReal ω : WithTop ℝ≥0) = Q.exitTime ω := ENNReal.coe_toNNReal hfin.ne
  have hClockLe : Q.clock j ω ≤ Q.exitNNReal ω := WithTop.coe_le_coe.mp <| hτ.symm ▸
    le_iSup (fun i => (Q.clock i ω : WithTop ℝ≥0)) j
  have hCapExact : r ω = min (Q.exitNNReal ω) T := by
    apply le_antisymm (min_le_min hClockLe le_rfl)
    apply le_min _ (min_le_right _ _)
    by_contra! hc'
    have hcτ : Q.clock j ω < Q.exitNNReal ω := hc'.trans_le (min_le_left _ _)
    have hcT : Q.clock j ω < T := hc'.trans_le (min_le_right _ _)
    have hPos := hBefore (Q.clock j ω) ((WithTop.coe_lt_coe.mpr hcτ).trans_eq hτ)
    have hTouch := boundedClosedExitTime_touch (scalarInteriorSensor S.path l u)
      (scalarInteriorHorizon j) ω (scalarInteriorSensor_continuous _ _ _ ω (S.continuous_path ω))
      (show Q.clock j ω < scalarInteriorHorizon j from hcT.trans hj)
    unfold scalarInteriorSensor at hPos hTouch
    rw [← hPath j _ le_rfl] at hPos
    exact (not_le_of_gt hPos) hTouch
  have hQ (hw : ω ∈ D) : Q.path (r ω) ω = q :=
    (hPath j _ (min_le_left _ _)).symm.trans hw
  have hEarlier (hw : ω ∈ D) : Q.exitNNReal ω ≤ T := by
    by_contra! hlt
    have hrt : r ω = T := hCapExact.trans (min_eq_right hlt.le)
    have hPos := hBefore T ((WithTop.coe_lt_coe.mpr hlt).trans_eq hτ)
    unfold scalarInteriorSensor at hPos
    rw [show Q.path T ω = q from hrt ▸ hQ hw] at hPos
    rcases hq with rfl | rfl
    · exact (lt_irrefl (0 : ℝ)) ((lt_min_iff.mp hPos).1.trans_eq (sub_self _))
    · exact (lt_irrefl (0 : ℝ)) ((lt_min_iff.mp hPos).2.trans_eq (sub_self _))
  have hR : ω ∈ D → r ω = Q.exitNNReal ω :=
    fun hw => hCapExact.trans (min_eq_left (hEarlier hw))
  refine ⟨⟨fun hw => ⟨hEarlier hw, ?_⟩, fun hw => ?_⟩, hR⟩
  · change Q.path (Q.exitNNReal ω) ω = q
    rw [← hR hw]
    exact hQ hw
  · change S.path (r ω) ω = q
    calc
      S.path (r ω) ω = Q.path (r ω) ω := hPath j _ (min_le_left _ _)
      _ = Q.path (Q.exitNNReal ω) ω := congrArg (fun s => Q.path s ω)
        (hCapExact.trans (min_eq_left hw.1))
      _ = q := hw.2

end ScalarCompactHorizonFamily

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {r₀ : ℝ} {E : ScalarInteriorExhaustion I r₀}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The surviving observation in a terminal set, restricted to a stopped
hit of an interior anchor, has mass bounded by the local envelope for
the anchor's actual elapsed rows times the stopped event mass. -/
theorem measure_alive_terminal_inter_stoppedHit_le
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x q : I) (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.kernel R (q,s) A ≤ C)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {D : Set Ω} (hD : MeasurableSet[hr.measurableSpace] D)
    (hCap : ∀ ω, r ω ≤ t)
    (hHit : ∀ᵐ ω ∂P, ω ∈ D → (r ω : WithTop ℝ≥0) < (F.interior x).lifetime ω ∧
      (F.interior x).path (r ω) ω = q.val) :
    P ({ω | (F.interior x).path t ω ∈ A ∧ (t : WithTop ℝ≥0) < (F.interior x).lifetime ω} ∩ D)
      ≤ C * P D := by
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
    _ ≤ C * P D := by
      have hh : ∀ᵐ ω ∂P.restrict D, K (Z ω) A ≤ C := by
        apply (ae_restrict_iff' hD₀).mpr
        filter_upwards [hHit] with ω hω hw
        have hEq := (hω hw).2
        change F.realStartKernel R (X.path (r ω) ω,s ω) A ≤ C
        rw [hEq, F.realStartKernel_apply_of_mem R _ q.property]
        exact hBnd _ (tsub_le_self)
      exact (lintegral_mono_ae hh).trans_eq (by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter])

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
