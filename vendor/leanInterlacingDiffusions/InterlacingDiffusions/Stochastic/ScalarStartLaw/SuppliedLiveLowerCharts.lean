module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedReflectedChartLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts

/-! Compact ranked wall charts read directly from a supplied live lower row.
The lower process is used only as a continuous adapted path. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.SuppliedLiveLowerCharts

open ScalarStartLaw

variable {ι : Type*} {n : ℕ}

/-- The time-zero conditions for using an actual lower history on a chart. -/
def Fits (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
    (l u : ℝ) (z : Fin (n+1) → ℝ) : Prop :=
  StrictMono z ∧ (∀ k, z k ∈ Ioo l u) ∧
    (∀ i k, w.lower i = some k → z k ≤ x i) ∧
    (∀ i k, w.upper i = some k → x i ≤ z k)

theorem measurableSet_fits [Finite ι] (w : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → ℝ) (l u : ℝ) : MeasurableSet {z | Fits w x l u z} := by
  have hs : MeasurableSet {z : Fin (n+1) → ℝ | StrictMono z} := by
    have he : {z : Fin (n+1) → ℝ | StrictMono z} =
        ⋂ k : Fin n, {z | z k.castSucc < z k.succ} := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter,Fin.strictMono_iff_lt_succ]
    rw [he]
    exact MeasurableSet.iInter fun k =>
      measurableSet_lt (measurable_pi_apply k.castSucc) (measurable_pi_apply k.succ)
  have hp : MeasurableSet {z : Fin (n+1) → ℝ | ∀ k, z k ∈ Ioo l u} := by
    rw [show {z : Fin (n+1) → ℝ | ∀ k, z k ∈ Ioo l u} = ⋂ k, (fun z => z k) ⁻¹' Ioo l u by
      ext z; simp]
    exact MeasurableSet.iInter fun k => measurableSet_Ioo.preimage (measurable_pi_apply k)
  have hl : MeasurableSet {z : Fin (n+1) → ℝ |
      ∀ i k, w.lower i = some k → z k ≤ x i} := by
    rw [show {z : Fin (n+1) → ℝ | ∀ i k, w.lower i = some k → z k ≤ x i} =
        ⋂ i, ⋂ k, {z | w.lower i = some k → z k ≤ x i} by
      ext z; simp]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
    by_cases hk : w.lower i = some k
    · simpa only [hk,true_implies] using measurableSet_le (measurable_pi_apply k)
        (measurable_const (a := x i))
    · simp [hk]
  have hu : MeasurableSet {z : Fin (n+1) → ℝ |
      ∀ i k, w.upper i = some k → x i ≤ z k} := by
    rw [show {z : Fin (n+1) → ℝ | ∀ i k, w.upper i = some k → x i ≤ z k} =
        ⋂ i, ⋂ k, {z | w.upper i = some k → x i ≤ z k} by
      ext z; simp]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
    by_cases hk : w.upper i = some k
    · simpa only [hk,true_implies] using measurableSet_le (measurable_const (a := x i))
        (measurable_pi_apply k)
    · simp [hk]
  exact hs.inter (hp.inter (hl.inter hu))

/-- Lower, inner, and padded charts for a supplied live path. A single
strict incident fallback is enough even when the actual initial fibre
has no common compact support. -/
structure Charts {I : Set ℝ} {c : ℝ}
    (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ) where
  dual : ScalarInteriorExhaustion I c
  inner : ScalarInteriorExhaustion I c
  outer : ScalarInteriorExhaustion I c
  fallback : Fin (n+1) → ℝ
  fallback_fits : ∀ j, Fits w x (dual.lower j) (dual.upper j) fallback
  x_inside : ∀ j i, x i ∈ Ioo (inner.lower j) (inner.upper j)
  dual_padding : ∀ j, inner.lower j < dual.lower j ∧ dual.upper j < inner.upper j
  outer_padding : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j

variable {I : Set ℝ} {c : ℝ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → ℝ} {z : Fin (n+1) → ℝ}

theorem exists_charts [Finite ι] (E : ScalarInteriorExhaustion I c)
    (hx : ∀ i, x i ∈ I) (hz : ∀ k, z k ∈ I) (hStrict : StrictMono z)
    (hl : ∀ i k, w.lower i = some k → z k ≤ x i)
    (hu : ∀ i k, w.upper i = some k → x i ≤ z k) :
    Nonempty (Charts (I := I) (c := c) w x) := by
  let A := range x ∪ range z
  have hA : IsCompact A := ((Set.finite_range x).union (Set.finite_range z)).isCompact
  have hAI : A ⊆ I := union_subset (range_subset_iff.mpr hx) (range_subset_iff.mpr hz)
  obtain ⟨dual,hDual⟩ := E.exists_with_initial_compact hA hAI
  obtain ⟨inner,hInner⟩ := dual.exists_strictly_padded
  obtain ⟨outer,hOuter⟩ := inner.exists_strictly_padded
  have hDual' (j : ℕ) : A ⊆ Ioo (dual.lower j) (dual.upper j) :=
    hDual.trans (Ioo_subset_Ioo (dual.lower_antitone (Nat.zero_le j))
      (dual.upper_monotone (Nat.zero_le j)))
  refine ⟨⟨dual,inner,outer,z,fun j => ⟨hStrict,fun k => hDual' j (Or.inr (mem_range_self k)),hl,hu⟩,
    ?_,hInner,hOuter⟩⟩
  intro j i
  exact Ioo_subset_Ioo (hInner j).1.le (hInner j).2.le (hDual' j (Or.inl (mem_range_self i)))

namespace Charts

variable (D : Charts (I := I) (c := c) w x)
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)

abbrev History (n : ℕ) := ℝ≥0 → Fin (n+1) → ℝ

/-- The chart uses the entire actual history on the initial event and a
constant fallback elsewhere. This choice depends only on the value at zero. -/
def branchHistory (j : ℕ) (v : History n) : History n := by
  classical
  exact if Fits w x (D.dual.lower j) (D.dual.upper j) (v 0) then v else fun _ => D.fallback

theorem branchHistory_measurable [Finite ι] (j : ℕ) : Measurable (D.branchHistory j) :=
  Measurable.ite
    ((measurableSet_fits w x (D.dual.lower j) (D.dual.upper j)).preimage (measurable_pi_apply 0))
    measurable_id measurable_const

def branch (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  D.branchHistory j (fun t => Y t ω) t

theorem branch_eq (j : ℕ) (t : ℝ≥0) (ω : Ω)
    (h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)) :
    D.branch Y j t ω = Y t ω := by
  simp only [branch,branchHistory,ite_eq_left h]

theorem branch_initial_fits (j : ℕ) (ω : Ω) :
    Fits w x (D.dual.lower j) (D.dual.upper j) (D.branch Y j 0 ω) := by
  by_cases h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)
  · simpa only [branch,branchHistory,ite_eq_left h] using h
  · simpa only [branch,branchHistory,ite_eq_right h] using D.fallback_fits j

theorem branch_continuous (j : ℕ) (ω : Ω) (hY : Continuous (fun t => Y t ω)) :
    Continuous (fun t => D.branch Y j t ω) := by
  by_cases h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)
  · simpa only [branch,branchHistory,ite_eq_left h] using hY
  · simp only [branch,branchHistory,ite_eq_right h,continuous_const]

theorem branch_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y) (j : ℕ) :
    StronglyAdapted ℱ (D.branch Y j) := by
  classical
  intro t
  let : MeasurableSpace Ω := ℱ t
  have h0 : Measurable (Y 0) := (hY 0).measurable.mono (ℱ.mono zero_le) le_rfl
  apply Measurable.stronglyMeasurable
  have he : D.branch Y j t = fun ω => if Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)
      then Y t ω else D.fallback := by
    funext ω
    by_cases h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) <;>
      simp only [branch,branchHistory,h,ite_true,ite_false]
  rw [he]
  exact Measurable.ite ((measurableSet_fits w x _ _).preimage h0) (hY t).measurable measurable_const

/-- The literal sensor, formed from the compact spatial margin and the
initial-gap-scaled separation margin of the branch. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (compactVectorSensor (D.dual.lower j) (D.dual.upper j) (D.branch Y j t ω))
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter (D.branch Y j 0) j)
      (D.branch Y j) t ω)

theorem sensor_continuous (j : ℕ) (ω : Ω) (hY : Continuous (fun t => Y t ω)) :
    Continuous (fun t => D.sensor Y j t ω) :=
  ((compactVectorSensor_continuous _ _).comp (D.branch_continuous Y j ω hY)).min
    (RandomInitialWalls.gapSensor_continuous _ _ (D.branch_continuous Y j ω hY))

theorem sensor_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y) (j : ℕ) :
    StronglyAdapted ℱ (D.sensor Y j) := by
  have hB := D.branch_adapted Y ℱ hY j
  have hδ := @RandomInitialWalls.measurable_gapParameter Ω (ℱ 0) n _ (hB 0).measurable j
  have hg := RandomInitialWalls.gapSensor_adapted ℱ _ hδ _ hB
  intro t
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((compactVectorSensor_continuous _ _).comp_stronglyMeasurable (hB t)).prodMk (hg t))

def clock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (D.sensor Y j) (scalarInteriorHorizon j) ω

theorem clock_le_horizon (j : ℕ) (ω : Ω) : D.clock Y j ω ≤ scalarInteriorHorizon j :=
  boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, Continuous (fun t => Y t ω)) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (D.clock Y j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (D.sensor_adapted Y ℱ hY j)
    (fun ω => D.sensor_continuous Y j ω (hc ω)) (scalarInteriorHorizon j)

theorem sensor_initial_pos (j : ℕ) (ω : Ω) : 0 < D.sensor Y j 0 ω := by
  have h := D.branch_initial_fits Y j ω
  have hδ := RandomInitialWalls.gapParameter_pos h.1 j
  have hG := RandomInitialWalls.gapSensor_initial _ (D.branch Y j) ω hδ
    (RandomInitialWalls.two_mul_gapParameter_le_gap h.1 j)
  unfold sensor
  rw [hG]
  exact lt_min (compactVectorSensor_pos_iff.mpr h.2.1) zero_lt_one

theorem clock_pos (j : ℕ) (ω : Ω) (hc : Continuous (fun t => Y t ω)) :
    0 < D.clock Y j ω :=
  boundedClosedExitTime_pos_of_positive_initial _ _ _ (D.sensor_continuous Y j ω hc)
    (D.sensor_initial_pos Y j ω) (scalarInteriorHorizon_pos j)

/-- The lower vector frozen at the closed chart exit. -/
def frozen (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  D.branch Y j (min t (D.clock Y j ω)) ω

theorem frozen_initial (j : ℕ) (ω : Ω) : D.frozen Y j 0 ω = D.branch Y j 0 ω := by
  simp only [frozen, min_eq_left (show (0 : ℝ≥0) ≤ D.clock Y j ω from bot_le)]

theorem frozen_eq (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ D.clock Y j ω)
    (h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω)) :
    D.frozen Y j t ω = Y t ω := by
  simpa only [frozen,min_eq_left ht] using D.branch_eq Y j t ω h

theorem frozen_continuous (j : ℕ) (ω : Ω) (hc : Continuous (fun t => Y t ω)) :
    Continuous (fun t => D.frozen Y j t ω) :=
  (D.branch_continuous Y j ω hc).comp (continuous_id.min continuous_const)

theorem frozen_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, Continuous (fun t => Y t ω)) (j : ℕ) :
    StronglyAdapted ℱ (D.frozen Y j) := by
  have he : stoppedProcess (D.branch Y j) (fun ω => (D.clock Y j ω : WithTop ℝ≥0)) =
      D.frozen Y j := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← he]
  exact (D.branch_adapted Y ℱ hY j).stoppedProcess
    (fun ω => D.branch_continuous Y j ω (hc ω)) (D.clock_isStoppingTime Y ℱ hY hc j)

theorem frozen_bounds_strict (j : ℕ) (ω : Ω) (hc : Continuous (fun t => Y t ω)) (t : ℝ≥0) :
    (∀ k, D.frozen Y j t ω k ∈ Icc (D.dual.lower j) (D.dual.upper j)) ∧
      StrictMono (D.frozen Y j t ω) := by
  have hb := closedExit_sensor_nonneg_through (D.sensor Y j) (scalarInteriorHorizon j) ω
    (D.sensor_continuous Y j ω hc) (D.sensor_initial_pos Y j ω).le
    (min t (D.clock Y j ω)) (min_le_right _ _)
  exact ⟨compactVectorSensor_nonneg_iff.mp (le_min_iff.mp hb).1,
    RandomInitialWalls.strictMono_of_nonneg_gapSensor
      (RandomInitialWalls.gapParameter_pos (D.branch_initial_fits Y j ω).1 j)
      (le_min_iff.mp hb).2⟩


/-- The same chart is read measurably on a common product path history, even
before placing probability measures on the two underlying spaces. -/
def readout (j : ℕ) (v : History n) : ℝ≥0 × History n :=
  lowerStageReadout (D.dual.lower j) (D.dual.upper j) j (scalarInteriorHorizon j)
    (D.branchHistory j v)

theorem readout_measurable [Finite ι] (j : ℕ) : Measurable (D.readout j) :=
  (lowerStageReadout_measurable _ _ _ _).comp (D.branchHistory_measurable j)

theorem readout_eq (j : ℕ) (ω : Ω) (hc : Continuous (fun t => Y t ω)) :
    D.readout j (fun t => Y t ω) = (D.clock Y j ω, fun t => D.frozen Y j t ω) := by
  have hq : (fun t => lowerStageSensorFromCoordinates (D.dual.lower j) (D.dual.upper j) j
      (D.branchHistory j (fun t => Y t ω)) t) = fun t => D.sensor Y j t ω := rfl
  have hClock : closedExitFromSensorHistory (scalarInteriorHorizon j) (fun t => D.sensor Y j t ω) =
      D.clock Y j ω := by
    rw [closedExitFromSensorHistory_eq _ _ (D.sensor_continuous Y j ω hc)]
    rfl
  unfold readout lowerStageReadout
  simp only [hq,hClock]
  refine Prod.ext rfl (funext fun t => funext fun k => ?_)
  exact measurablePathEvaluation_eq _ ((continuous_apply k).comp (D.branch_continuous Y j ω hc)) _

def wallPath (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (k : Fin (n+1)) (ω : Ω) :
    C(ℝ≥0,ℝ) :=
  ⟨fun t => D.frozen Y j t ω k, (continuous_apply k).comp (D.frozen_continuous Y j ω (hc ω))⟩

theorem wallPath_apply (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (k : Fin (n+1))
    (ω : Ω) (t : ℝ≥0) : D.wallPath Y j hc k ω t = D.frozen Y j t ω k := rfl

theorem wallPath_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (k : Fin (n+1)) :
    Adapted ℱ (fun t ω => D.wallPath Y j hc k ω t) := fun t =>
  ((continuous_apply k).comp_stronglyMeasurable (D.frozen_adapted Y ℱ hY hc j t)).measurable

def lower (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (D.wallPath Y j hc) (D.outer.lower j) w.lower

def upper (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (D.wallPath Y j hc) (D.outer.upper j) w.upper

theorem lower_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (i : ι) :
    Adapted ℱ (fun t ω => D.lower Y j hc i ω t) :=
  InterlacingWallIndices.wall_adapted ℱ _ _ _ i (D.wallPath_adapted Y ℱ hY j hc)

theorem upper_adapted [Finite ι] (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (i : ι) :
    Adapted ℱ (fun t ω => D.upper Y j hc i ω t) :=
  InterlacingWallIndices.wall_adapted ℱ _ _ _ i (D.wallPath_adapted Y ℱ hY j hc)

theorem lower_eq_actual (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ D.clock Y j ω)
    (h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω))
    {i : ι} {k : Fin (n+1)} (hk : w.lower i = some k) :
    D.lower Y j hc i ω t = Y t ω k := by
  change (InterlacingWallIndices.wall (D.wallPath Y j hc) (D.outer.lower j) w.lower i ω) t = _
  simpa only [InterlacingWallIndices.wall,hk,wallPath_apply]
    using congrFun (D.frozen_eq Y j ω ht h) k

theorem upper_eq_actual (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ D.clock Y j ω)
    (h : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω))
    {i : ι} {k : Fin (n+1)} (hk : w.upper i = some k) :
    D.upper Y j hc i ω t = Y t ω k := by
  change (InterlacingWallIndices.wall (D.wallPath Y j hc) (D.outer.upper j) w.upper i ω) t = _
  simpa only [InterlacingWallIndices.wall,hk,wallPath_apply]
    using congrFun (D.frozen_eq Y j ω ht h) k

theorem frozen_mem_inner (j : ℕ) (ω : Ω) (hc : Continuous (fun t => Y t ω))
    (t : ℝ≥0) (k : Fin (n+1)) :
    D.frozen Y j t ω k ∈ Ioo (D.inner.lower j) (D.inner.upper j) :=
  ⟨(D.dual_padding j).1.trans_le ((D.frozen_bounds_strict Y j ω hc t).1 k).1,
    ((D.frozen_bounds_strict Y j ω hc t).1 k).2.trans_lt (D.dual_padding j).2⟩

theorem lower_lt_upper (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (i : ι)
    (ω : Ω) (t : ℝ≥0) :
    D.lower Y j hc i ω t < D.upper Y j hc i ω t := by
  have hInner (k : Fin (n+1)) := D.frozen_mem_inner Y j ω (hc ω) t k
  have hOut : D.outer.lower j < D.outer.upper j :=
    (D.outer.lower_initial j).trans (D.outer.upper_initial j)
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply] using hOut
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      wallPath_apply] using (D.outer_padding j).1.trans (hInner k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      wallPath_apply] using (hInner k).2.trans (D.outer_padding j).2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,wallPath_apply]
      using (D.frozen_bounds_strict Y j ω (hc ω) t).2 (w.ordered i k k' hl hu)

theorem outer_bounds (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (i : ι)
    (ω : Ω) (t : ℝ≥0) :
    D.outer.lower j ≤ D.lower Y j hc i ω t ∧
      D.upper Y j hc i ω t ≤ D.outer.upper j := by
  constructor
  · cases hl : w.lower i with
    | none => simp only [lower,InterlacingWallIndices.wall,hl,ContinuousMap.const_apply,le_refl]
    | some k =>
      simpa only [lower,InterlacingWallIndices.wall,hl,wallPath_apply] using
        ((D.outer_padding j).1.trans (D.frozen_mem_inner Y j ω (hc ω) t k).1).le
  · cases hu : w.upper i with
    | none => simp only [upper,InterlacingWallIndices.wall,hu,ContinuousMap.const_apply,le_refl]
    | some k =>
      simpa only [upper,InterlacingWallIndices.wall,hu,wallPath_apply] using
        ((D.frozen_mem_inner Y j ω (hc ω) t k).2.trans (D.outer_padding j).2).le

theorem initial_incidence (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω)) (i : ι)
    (ω : Ω) : D.lower Y j hc i ω 0 ≤ x i ∧ x i ≤ D.upper Y j hc i ω 0 := by
  have hf := D.branch_initial_fits Y j ω
  constructor
  · cases hl : w.lower i with
    | none => simpa only [lower,InterlacingWallIndices.wall,hl,ContinuousMap.const_apply] using
        ((D.outer_padding j).1.trans (D.x_inside j i).1).le
    | some k =>
      simpa only [lower,InterlacingWallIndices.wall,hl,wallPath_apply,frozen_initial]
        using hf.2.2.1 i k hl
  · cases hu : w.upper i with
    | none => simpa only [upper,InterlacingWallIndices.wall,hu,ContinuousMap.const_apply] using
        ((D.x_inside j i).2.trans (D.outer_padding j).2).le
    | some k =>
      simpa only [upper,InterlacingWallIndices.wall,hu,wallPath_apply,frozen_initial]
        using hf.2.2.2 i k hu

theorem rankedStageInputFromHistory_eq (j : ℕ) (hc : ∀ ω, Continuous (fun t => Y t ω))
    (i : ι) (ω : Ω) :
    rankedStageInputFromLower w (D.outer.lower j) (D.outer.upper j) (x i)
      (scalarInteriorHorizon j) i (D.readout j (fun t => Y t ω)).2 =
      ((fun t => D.lower Y j hc i ω (min t (scalarInteriorHorizon j))),
        (fun t => D.upper Y j hc i ω (min t (scalarInteriorHorizon j))),x i) := by
  rw [D.readout_eq Y j ω (hc ω)]
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) rfl)
  · cases h : w.lower i <;>
      simp only [rankedStageInputFromLower,lower,InterlacingWallIndices.wall,h,
        Option.elim,ContinuousMap.const_apply,wallPath_apply]
  · cases h : w.upper i <;>
      simp only [rankedStageInputFromLower,upper,InterlacingWallIndices.wall,h,
        Option.elim,ContinuousMap.const_apply,wallPath_apply]


/-- A common law of the genuine supplied lower histories determines the
literal charts on two bases, while keeping the input histories. -/
theorem joint_identDistrib_of_history [Finite ι]
    {Ω' A : Type*} [mΩ' : MeasurableSpace Ω'] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure Ω'}
    (Z : ℝ≥0 → Ω' → Fin (n+1) → ℝ) (W : Ω → A) (W' : Ω' → A) (j : ℕ)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hZc : ∀ᵐ ω ∂Q, Continuous (fun t => Z t ω))
    (h : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Z t ω)) P Q) :
    IdentDistrib
      (fun ω => (W ω,(fun t => Y t ω),D.clock Y j ω,fun t => D.frozen Y j t ω))
      (fun ω => (W' ω,(fun t => Z t ω),D.clock Z j ω,fun t => D.frozen Z j t ω)) P Q := by
  let f : A × History n → A × History n × ℝ≥0 × History n :=
    fun v => (v.1,v.2,D.readout j v.2)
  have hm : Measurable f :=
    measurable_fst.prodMk (measurable_snd.prodMk ((D.readout_measurable j).comp measurable_snd))
  have hId := h.comp hm
  apply (IdentDistrib.of_ae_eq hId.aemeasurable_fst ?_).symm.trans
    (hId.trans (IdentDistrib.of_ae_eq hId.aemeasurable_snd ?_))
  · filter_upwards [hYc] with ω hc
    exact congrArg (fun z => (W ω,(fun t => Y t ω),z)) (D.readout_eq Y j ω hc)
  · filter_upwards [hZc] with ω hc
    exact congrArg (fun z => (W' ω,(fun t => Z t ω),z)) (D.readout_eq Z j ω hc)

/-- Solve the checked compact coordinate equations with the supplied live
lower row as the actual moving walls. The lower row requires no SDE. -/
theorem exists_prefixes_of_continuousNoise [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, Continuous (fun t => Y t ω))
    {σ b : ℝ → ℝ} (hσ : ContinuousOn σ I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (σ s-σ r)^2 ≤ (K : ℝ)*ρ |s-r|)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P B hB ℱ hBa hind
      σ b (D.outer.lower j) (D.outer.upper j) (scalarInteriorHorizon j)
      (D.lower Y j hc) (D.upper Y j hc) (fun i _ => x i)) := by
  have hSep (j : ℕ) : D.outer.lower j ≤ D.outer.upper j :=
    ((D.outer.lower_initial j).trans (D.outer.upper_initial j)).le
  have hExists (j : ℕ) := exists_compact_coordinate_prefix_family B hB ℱ hBa hind hNull
    b σ (D.outer.lower j) (D.outer.upper j) (hSep j) L
    (hb.mono (D.outer.inside j))
    (hσ.mono (D.outer.inside j))
    hρ K (fun _ ht _ hs => hnoise _ (D.outer.inside j ht) _ (D.outer.inside j hs))
    (fun i _ => x i) (fun _ => stronglyMeasurable_const) (D.lower Y j hc) (D.upper Y j hc)
    (D.lower_adapted Y ℱ hY j hc) (D.upper_adapted Y ℱ hY j hc) (scalarInteriorHorizon j)
    (fun i ω t _ => D.lower_lt_upper Y j hc i ω t)
    (fun i ω => (D.initial_incidence Y j hc i ω).1)
    (fun i ω => (D.initial_incidence Y j hc i ω).2)
    (fun i ω t _ => D.outer_bounds Y j hc i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

/-- Solve the checked compact coordinate equations with the supplied live
lower row as the actual moving walls. The lower row requires no SDE. -/
theorem exists_prefixes [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, Continuous (fun t => Y t ω))
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b (D.outer.lower j) (D.outer.upper j) (scalarInteriorHorizon j)
      (D.lower Y j hc) (D.upper Y j hc) (fun i _ => x i)) :=
  D.exists_prefixes_of_continuousNoise Y ℱ hY hc (continuousOn_const.mul R.diffusion.continuousOn).sqrt
    L K hb hρ hnoise B hB hBa hind hNull

/-- Transport the constructed compact upper caps on two bases, keeping the
actual lower paths and the upper driver histories. -/
theorem cappedUpper_joint_identDistrib_of_history [Fintype ι]
    {Ω' δ : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (driver : ι → ℝ≥0 → δ) (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = B' i t ω)
    (Z : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hY : StronglyAdapted ℱ Y) (hZ : StronglyAdapted 𝒢 Z)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hZc : ∀ ω, Continuous (fun t => Z t ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (j : ℕ) {σ b : ℝ → ℝ}
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Icc (D.outer.lower j) (D.outer.upper j)))
    (hσ : ContinuousOn σ (Icc (D.outer.lower j) (D.outer.upper j)))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ s ∈ Icc (D.outer.lower j) (D.outer.upper j),
      ∀ r ∈ Icc (D.outer.lower j) (D.outer.upper j), s ≠ r → (σ s - σ r)^2 ≤ (K : ℝ)*ρ |s-r|)
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b
      (D.outer.lower j) (D.outer.upper j) (scalarInteriorHorizon j)
      (D.lower Y j hYc) (D.upper Y j hYc) (fun i _ => x i))
    (S' : CompactCoordinatePrefixFamily Q B' hB' 𝒢 hB'a hind' σ b
      (D.outer.lower j) (D.outer.upper j) (scalarInteriorHorizon j)
      (D.lower Z j hZc) (D.upper Z j hZc) (fun i _ => x i))
    (h : IdentDistrib (fun ω => (W ω,fun t => Y t ω)) (fun ω => (W' ω,fun t => Z t ω)) P Q) :
    IdentDistrib
      (fun ω => (W ω,D.clock Y j ω,(fun t => Y t ω),
        fun t i => (S.equation i).path (min t (scalarInteriorHorizon j)) ω))
      (fun ω => (W' ω,D.clock Z j ω,(fun t => Z t ω),
        fun t i => (S'.equation i).path (min t (scalarInteriorHorizon j)) ω)) P Q := by
  let F := δ ⊕ (ℝ≥0 × Fin (n+1))
  let encode (v : (δ → ℝ) × History n) : F → ℝ :=
    Sum.elim v.1 (fun r => v.2 r.1 r.2)
  have hEnc : Measurable encode := by
    apply Measurable.of_eval
    rintro (k | ⟨t,i⟩)
    · exact (measurable_pi_apply k).comp measurable_fst
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_snd)
  have hChart := D.joint_identDistrib_of_history Y Z W W' j
    (Eventually.of_forall hYc) (Eventually.of_forall hZc) h
  let reencode (v : (δ → ℝ) × History n × ℝ≥0 × History n) : (F → ℝ) × ℝ≥0 × History n :=
    (encode (v.1,v.2.1),v.2.2)
  have hRe : Measurable reencode :=
    (hEnc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  let A (ω : Ω) := encode (W ω,fun t => Y t ω)
  let A' (ω : Ω') := encode (W' ω,fun t => Z t ω)
  have hA : IdentDistrib (fun ω => (A ω,D.clock Y j ω,fun t => D.frozen Y j t ω))
      (fun ω => (A' ω,D.clock Z j ω,fun t => D.frozen Z j t ω)) P Q := hChart.comp hRe
  have hSep := ((D.outer.lower_initial j).trans (D.outer.upper_initial j)).le
  have hRanks (i : ι) : ∀ᵐ ω ∂P, rankedStageInputFromLower w (D.outer.lower j) (D.outer.upper j)
      (x i) (scalarInteriorHorizon j) i (fun t => D.frozen Y j t ω) =
        ((fun t => D.lower Y j hYc i ω (min t (scalarInteriorHorizon j))),
          (fun t => D.upper Y j hYc i ω (min t (scalarInteriorHorizon j))),x i) :=
    Eventually.of_forall fun ω => by
      simpa only [D.readout_eq Y j ω (hYc ω)] using D.rankedStageInputFromHistory_eq Y j hYc i ω
  have hRanks' (i : ι) : ∀ᵐ ω ∂Q, rankedStageInputFromLower w (D.outer.lower j) (D.outer.upper j)
      (x i) (scalarInteriorHorizon j) i (fun t => D.frozen Z j t ω) =
        ((fun t => D.lower Z j hZc i ω (min t (scalarInteriorHorizon j))),
          (fun t => D.upper Z j hZc i ω (min t (scalarInteriorHorizon j))),x i) :=
    Eventually.of_forall fun ω => by
      simpa only [D.readout_eq Z j ω (hZc ω)] using D.rankedStageInputFromHistory_eq Z j hZc i ω
  have hCap := rankedCappedUpper_joint_identDistrib_on_Icc hB hBa hind hB' hB'a hind'
    (fun i t => Sum.inl (driver i t)) A A' hW hW' (D.clock Y j) (D.clock Z j)
    (D.frozen Y j) (D.frozen Z j) hNull hNull' hSep L hb hσ hρ K hnoise w S S'
    (D.lower_adapted Y ℱ hY j hYc) (D.upper_adapted Y ℱ hY j hYc)
    (D.lower_adapted Z 𝒢 hZ j hZc) (D.upper_adapted Z 𝒢 hZ j hZc)
    (fun i ω t _ => D.lower_lt_upper Y j hYc i ω t) (fun i ω t _ => D.lower_lt_upper Z j hZc i ω t)
    (fun i ω t _ => D.outer_bounds Y j hYc i ω t) (fun i ω t _ => D.outer_bounds Z j hZc i ω t)
    hRanks hRanks' hA
  let decode (v : (F → ℝ) × ℝ≥0 × History n × (ℝ≥0 → ι → ℝ)) :
      (δ → ℝ) × ℝ≥0 × History n × (ℝ≥0 → ι → ℝ) :=
    (fun k => v.1 (Sum.inl k),v.2.1,fun t i => v.1 (Sum.inr (t,i)),v.2.2.2)
  have hm : Measurable decode :=
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
          (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact hCap.comp hm

private theorem eventually_mem_exhaustion {κ : Type*} [Finite κ]
    (E : ScalarInteriorExhaustion I c) (v : ℝ≥0 → κ → ℝ)
    (hv : Continuous v) (T : ℝ≥0) (hI : ∀ t ≤ T, ∀ i, v t i ∈ I) :
    ∀ᶠ j : ℕ in atTop, ∀ t ≤ T, ∀ i, v t i ∈ Ioo (E.lower j) (E.upper j) := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i, ∀ t ≤ T, v t i ∈ Ioo (E.lower j) (E.upper j) := by
    apply Filter.eventually_all.mpr
    intro i
    let K := (fun t => v t i) '' Icc (0 : ℝ≥0) T
    have hK : IsCompact K := isCompact_Icc.image ((continuous_apply i).comp hv)
    have hKI : K ⊆ I := by
      rintro _ ⟨t,ht,rfl⟩
      exact hI t ht.2 i
    obtain ⟨J,hJ⟩ := E.eventually_contains_compact hK hKI
    exact eventually_atTop.mpr ⟨J,fun j hj t ht => hJ j hj ⟨t,⟨zero_le,ht⟩,rfl⟩⟩
  exact h.mono fun _ hj t ht i => hj i t ht

private theorem eventually_gap_bounds (ω : Ω) (T : ℝ≥0)
    (hc : Continuous (fun t => Y t ω)) (hs : ∀ t ≤ T, StrictMono (Y t ω)) :
    ∀ᶠ j : ℕ in atTop, ∀ t ≤ T, ∀ k : Fin n,
      2 * RandomInitialWalls.gapParameter (Y 0) j ω ≤ Y t ω k.succ - Y t ω k.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ k : Fin n, ∀ t ≤ T,
      2 * RandomInitialWalls.gapParameter (Y 0) j ω ≤ Y t ω k.succ - Y t ω k.castSucc := by
    apply Filter.eventually_all.mpr
    intro k
    let d (t : ℝ≥0) := Y t ω k.succ - Y t ω k.castSucc
    have hd : Continuous d :=
      ((continuous_apply k.succ).comp hc).sub ((continuous_apply k.castSucc).comp hc)
    obtain ⟨s,hsT,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hd.continuousOn
    have hspos : 0 < d s := sub_pos.mpr (hs s hsT.2 k.castSucc_lt_succ)
    have hh : ∀ᶠ j in atTop, RandomInitialWalls.gapParameter (Y 0) j ω < d s / 2 :=
      (RandomInitialWalls.gapParameter_tendsto (Y 0) ω).eventually
        (Iio_mem_nhds (by positivity))
    filter_upwards [hh] with j hj t ht
    exact (show 2 * RandomInitialWalls.gapParameter (Y 0) j ω ≤ d s by linarith).trans
      (hmin ⟨zero_le,ht⟩)
  exact h.mono fun _ hj t ht k => hj k t ht

/-- A finite piece of a supplied live strict lower path eventually fits
strictly inside its lower charts, with its own time-zero branch active. -/
theorem eventually_sensor_positive (ω : Ω) (T : ℝ≥0)
    (hc : Continuous (fun t => Y t ω)) (hs : ∀ t ≤ T, StrictMono (Y t ω))
    (hI : ∀ t ≤ T, ∀ k, Y t ω k ∈ I)
    (hl : ∀ i k, w.lower i = some k → Y 0 ω k ≤ x i)
    (hu : ∀ i k, w.upper i = some k → x i ≤ Y 0 ω k) :
    ∀ᶠ j : ℕ in atTop, Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) ∧
      ∀ t ≤ T, 0 < D.sensor Y j t ω := by
  filter_upwards [eventually_mem_exhaustion D.dual (fun t => Y t ω) hc T hI,
    eventually_gap_bounds Y ω T hc hs] with j hD hG
  have hFit : Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) :=
    ⟨hs 0 zero_le,hD 0 zero_le,hl,hu⟩
  refine ⟨hFit,fun t ht => ?_⟩
  have hδ := RandomInitialWalls.gapParameter_pos (y := Y 0) hFit.1 j
  have hGap := (adjacentGapControl_properties _ hδ (Y t ω)).2.1 (hG t ht)
  have hδEq : RandomInitialWalls.gapParameter (D.branch Y j 0) j ω =
      RandomInitialWalls.gapParameter (Y 0) j ω := by
    unfold RandomInitialWalls.gapParameter
    rw [D.branch_eq Y j 0 ω hFit]
  simp only [sensor,RandomInitialWalls.gapSensor,hδEq,D.branch_eq Y j t ω hFit,hGap,sub_zero]
  exact lt_min (compactVectorSensor_pos_iff.mpr (hD t ht)) zero_lt_one

/-- The actual lower-dependent compact cutoff, including the supplied upper
path's own spatial exit in the smaller chart. -/
def jointClock [Fintype ι] [Nonempty ι] (X : ℝ≥0 → Ω → ι → ℝ) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  compactReflectedClock (D.sensor Y j) (scalarInteriorHorizon j)
    (D.inner.lower j) (D.inner.upper j) X ω

theorem jointClock_le_clock [Fintype ι] [Nonempty ι] (X : ℝ≥0 → Ω → ι → ℝ) (j : ℕ) (ω : Ω) :
    D.jointClock Y X j ω ≤ D.clock Y j ω :=
  compactReflectedClock_le_wall _ _ _ _ _ _

/-- Both physical rows on any fixed finite interval are eventually strictly
inside the actual compact chart, including the lower separation cutoff.
The assertion is pathwise and can be applied on a single all-time live event. -/
theorem eventually_lt_jointClock [Fintype ι] [Nonempty ι]
    (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) (T : ℝ≥0)
    (hYc : Continuous (fun t => Y t ω)) (hXc : Continuous (fun t => X t ω))
    (hs : ∀ t ≤ T, StrictMono (Y t ω)) (hYI : ∀ t ≤ T, ∀ k, Y t ω k ∈ I)
    (hXI : ∀ t ≤ T, ∀ i, X t ω i ∈ I)
    (hl : ∀ i k, w.lower i = some k → Y 0 ω k ≤ x i)
    (hu : ∀ i k, w.upper i = some k → x i ≤ Y 0 ω k) :
    ∀ᶠ j : ℕ in atTop, Fits w x (D.dual.lower j) (D.dual.upper j) (Y 0 ω) ∧
      T < D.jointClock Y X j ω := by
  obtain ⟨J,hJ⟩ := scalarInteriorHorizon_covers T
  have hH : ∀ᶠ j : ℕ in atTop, T < scalarInteriorHorizon j :=
    eventually_atTop.mpr ⟨J,fun j hj => hJ.trans_le (scalarInteriorHorizon_monotone hj)⟩
  filter_upwards [D.eventually_sensor_positive Y ω T hYc hs hYI hl hu,
    eventually_mem_exhaustion D.inner (fun t => X t ω) hXc T hXI,hH] with j hY hX hT
  refine ⟨hY.1,lt_of_not_ge fun h => ?_⟩
  let f t v := min (D.sensor Y j t v)
    (compactVectorSensor (D.inner.lower j) (D.inner.upper j) (X t v))
  have hc : Continuous (fun t => f t ω) := (D.sensor_continuous Y j ω hYc).min
    ((compactVectorSensor_continuous _ _).comp hXc)
  have hTouch := boundedClosedExitTime_touch f (scalarInteriorHorizon j) ω hc (h.trans_lt hT)
  exact (not_le_of_gt (lt_min (hY.2 _ h) (compactVectorSensor_pos_iff.mpr (hX _ h)))) hTouch

end Charts

/-- Adapted paths with almost sure continuity have an everywhere continuous
version under the usual inclusion of measurable null events at time zero. -/
theorem exists_continuous_adapted_version
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (fallback : Fin (n+1) → ℝ) :
    ∃ Z : ℝ≥0 → Ω → Fin (n+1) → ℝ, StronglyAdapted ℱ Z ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧ ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  classical
  obtain ⟨N,hSub,hN,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let Z := fun t ω => if ω ∈ N then fallback else Y t ω
  refine ⟨Z,?_ ,?_ ,?_⟩
  · intro t
    let : MeasurableSpace Ω := ℱ t
    have hNt : MeasurableSet N := ℱ.mono zero_le N (hNull N hN hN0)
    exact (Measurable.ite hNt measurable_const (hY t).measurable).stronglyMeasurable
  · intro ω
    by_cases h : ω ∈ N
    · simp only [Z,ite_eq_left h,continuous_const]
    · have hC : Continuous (fun t => Y t ω) := by
        by_contra hn
        exact h (hSub hn)
      simpa only [Z,ite_eq_right h] using hC
  · have hGood : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hN0
    exact hGood.mono fun _ h _ => ite_eq_right h

end InterlacingDiffusions.Stochastic.SuppliedLiveLowerCharts
