module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup

/-! Exhaustion of the actual random-start compact restart laws of the
scalar bottom row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

include R in
private theorem selectedStageLaw_monotone :
    Monotone (fun n => extendStartKernel measurableSet_Ioo (F.stages n).kernel) := by
  intro n m hnm q
  change extendStartKernel measurableSet_Ioo (F.stages n).kernel q ≤
    extendStartKernel measurableSet_Ioo (F.stages m).kernel q
  by_cases hq : q.1 ∈ Ioo (E.lower n) (E.upper n)
  · have hqm := stage_inside hnm hq
    rw [extendStartKernel_apply_of_mem measurableSet_Ioo _ q hq,
      extendStartKernel_apply_of_mem measurableSet_Ioo _ q hqm,
      CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
    exact killedLaw_mono_of_nested R (E.lower_antitone hnm) hq.2 hq.1
      (E.upper_monotone hnm) (E.inside m) (scalarInteriorHorizon_pos n)
      (scalarInteriorHorizon_pos m) (scalarInteriorHorizon_monotone hnm)
      ((F.stages n).stopped ⟨q.1,hq⟩) ((F.stages m).stopped ⟨q.1,hqm⟩)
      ((F.stages n).cap ⟨q.1,hq⟩) ((F.stages m).cap ⟨q.1,hqm⟩)
      ((F.stages n).bounded ⟨q.1,hq⟩) ((F.stages m).bounded ⟨q.1,hqm⟩) q.2
  · rw [extendStartKernel_apply_of_notMem measurableSet_Ioo _ q hq]
    exact bot_le

private theorem realStartKernel_eq_iSup_selectedStageLaw
    (q : ℝ × ℝ≥0) {D : Set ℝ} (hD : MeasurableSet D) :
    F.realStartKernel R q D =
      ⨆ n, extendStartKernel measurableSet_Ioo (F.stages n).kernel q D := by
  classical
  by_cases hq : q.1 ∈ I
  · rw [F.realStartKernel_apply_of_mem R q hq]
    let x : I := ⟨q.1,hq⟩
    rw [killedLaw_eq_iSup_stageLaw E F.stages R x _ (mem_startingStage E x) (F.interior x) q.2 hD]
    apply iSup_congr
    intro n
    by_cases hn : q.1 ∈ Ioo (E.lower n) (E.upper n)
    · rw [extendStartKernel_apply_of_mem measurableSet_Ioo _ q hn]
      simp [stageLaw, x, hn]
    · rw [extendStartKernel_apply_of_notMem measurableSet_Ioo _ q hn]
      simp [stageLaw, x, hn]
  · rw [F.realStartKernel_apply_of_notMem R q hq]
    have hstage (n : ℕ) : extendStartKernel measurableSet_Ioo (F.stages n).kernel q = 0 :=
      extendStartKernel_apply_of_notMem measurableSet_Ioo _ q
        (fun hn => hq (E.inside n ⟨hn.1.le,hn.2.le⟩))
    simp [hstage]

/-- Actual scalar strict-survival restart law from any initially measurable
start in the first compact chart. Neither a moment condition nor (YW)
is needed. -/
theorem exists_randomInitialInteriorFamily_restart
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ ω, ξ ω ∈ Ioo (E.lower 0) (E.upper 0)) :
    ∃ X : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ,
      ∀ s t : ℝ≥0, ∀ D : Set Ω, MeasurableSet[ℱ s] D →
        Measure.map (X.path (s+t)) (P.restrict (D ∩ {ω |
          ((s+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
        (Measure.map (X.path s) (P.restrict (D ∩ {ω |
          (s : WithTop ℝ≥0) < X.lifetime ω}))).bind (fun y => F.realStartKernel R (y,t)) := by
  have hin (n : ℕ) (ω : Ω) : ξ ω ∈ Ioo (E.lower n) (E.upper n) :=
    stage_inside (Nat.zero_le n) (hξ ω)
  have hc : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hlt (n : ℕ) := (E.lower_initial n).trans (E.upper_initial n)
  have hex (n : ℕ) : Nonempty (RandomInitialCompactRestart P ℱ hB hBa hind a b
      (E.lower n) (E.upper n) (scalarInteriorHorizon n) ξ (F.stages n)) := by
    obtain ⟨A,C,hA,hC,hI⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_randomInitialCompactRestart R hnull hA (hlt n) hC hI hc
      (scalarInteriorHorizon_pos n) ξ hξa (hin n) (F.stages n)
  let S := fun n => (hex n).some
  let X : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ := ⟨hξ, (fun n => (S n).stage), by
    intro n m hnm
    exact (S n).stage.nested_consistent_of_regular R (E.lower_antitone hnm) (hlt n)
      (E.upper_monotone hnm) (hin n) (E.inside m) (scalarInteriorHorizon_pos n)
      (scalarInteriorHorizon_pos m) (scalarInteriorHorizon_monotone hnm) (S m).stage⟩
  refine ⟨X,?_⟩
  intro s t D hD
  let V (r : ℝ≥0) (n : ℕ) : Set Ω :=
    if s+t < scalarInteriorHorizon n then D ∩ {ω | r < X.clock n ω} else ∅
  let W (r : ℝ≥0) : Set Ω := D ∩ {ω | (r : WithTop ℝ≥0) < X.lifetime ω}
  have hDm : MeasurableSet D := ℱ.le s _ hD
  have hX (r : ℝ≥0) : Measurable (X.path r) := ((X.path_adapted r).mono (ℱ.le r)).measurable
  have hVm (r : ℝ≥0) (n : ℕ) : MeasurableSet (V r n) := by
    by_cases h : s+t < scalarInteriorHorizon n
    · rw [show V r n = D ∩ {ω | r < X.clock n ω} from ite_eq_left h]
      refine hDm.inter (ℱ.le r _ ?_)
      simpa only [compl_ofPred,not_le,WithTop.coe_lt_coe] using (X.clock_isStoppingTime n r).compl
    · simp [V,h]
  have hWm (r : ℝ≥0) : MeasurableSet (W r) :=
    hDm.inter (measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable')
  have hEvent (r : ℝ≥0) : ∀ᵐ ω ∂P,
      (ω ∈ W r ↔ ∃ n, ω ∈ V r n) ∧ Monotone (fun n => ω ∈ V r n) := by
    filter_upwards [X.consistency_event] with ω hω
    constructor
    · constructor
      · intro h
        obtain ⟨n,hn⟩ := (X.clock_lt_lifetime_coverage ω r).mp h.2
        obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers (s+t)
        let j := max n m
        refine ⟨j,?_⟩
        rw [show V r j = D ∩ {ω | r < X.clock j ω} from
          ite_eq_left (hm.trans_le (scalarInteriorHorizon_monotone (le_max_right n m)))]
        exact ⟨h.1,hn.trans_le (hω n j (le_max_left n m)).1⟩
      · rintro ⟨n,hn⟩
        by_cases hcap : s+t < scalarInteriorHorizon n
        · rw [show V r n = D ∩ {ω | r < X.clock n ω} from ite_eq_left hcap] at hn
          exact ⟨hn.1,(X.clock_lt_lifetime_coverage ω r).mpr ⟨n,hn.2⟩⟩
        · simp only [V,ite_eq_right hcap,mem_empty_iff_false] at hn
    · intro i j hij hi
      by_cases hcap : s+t < scalarInteriorHorizon i
      · rw [show V r i = D ∩ {ω | r < X.clock i ω} from ite_eq_left hcap] at hi
        rw [show V r j = D ∩ {ω | r < X.clock j ω} from
          ite_eq_left (hcap.trans_le (scalarInteriorHorizon_monotone hij))]
        exact ⟨hi.1,hi.2.trans_le (hω i j hij).1⟩
      · simp [V,hcap] at hi
  let κ (n : ℕ) (y : ℝ) := extendStartKernel measurableSet_Ioo (F.stages n).kernel (y,t)
  have hκ (n : ℕ) : Measurable (κ n) :=
    (extendStartKernel measurableSet_Ioo (F.stages n).kernel).measurable.comp
      (measurable_id.prodMk measurable_const)
  refine map_restrict_eq_bind_of_killed_exhaustion P (X.path s) (X.path (s+t))
    (hX s) (hX (s+t)) (V s) (V (s+t)) (W s) (W (s+t)) (hVm s) (hVm (s+t)) (hWm s) (hWm (s+t))
    (hEvent s) (hEvent (s+t)) κ (fun y => F.realStartKernel R (y,t)) hκ
    ((F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const))
    (fun _ _ h y => selectedStageLaw_monotone F R h (y,t))
    (fun y _ h => realStartKernel_eq_iSup_selectedStageLaw F R (y,t) h) ?_
  intro n
  by_cases hcap : s+t < scalarInteriorHorizon n
  · have hReplace (r : ℝ≥0) :
        Measure.map ((S n).stage.path r) (P.restrict (D ∩ {ω | r < X.clock n ω})) =
          Measure.map (X.path r) (P.restrict (V r n)) := by
      have hV : V r n = D ∩ {ω | r < X.clock n ω} := ite_eq_left hcap
      rw [hV]
      apply Measure.map_congr
      apply (ae_restrict_iff' (hV ▸ hVm r n)).mpr
      filter_upwards [X.path_prefix] with ω hp he
      exact (hp n r he.2.le).symm
    have hh := (S n).restart s t hcap D hD
    change Measure.map ((S n).stage.path (s+t)) (P.restrict (D ∩{ω | s+t < X.clock n ω})) =
      (Measure.map ((S n).stage.path s) (P.restrict (D ∩{ω | s < X.clock n ω}))).bind (κ n) at hh
    rwa [hReplace (s+t),hReplace s] at hh
  · simp [V,hcap]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
