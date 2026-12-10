module

public import InterlacingDiffusions.Stochastic.StoppedInterlacingWalls
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime
public import InterlacingDiffusions.Analysis.ScalarDiffusionPrefixCanonical

/-! Common compact stages of the autonomous Y row. Actual scalar prefix
paths are frozen at the minimum of their spatial/time exits and the
positive-gap stop. These frozen paths give moving walls on one basis. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (x i)}
  (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))

/-- The actual autonomous row at its compact stage, before any freezing. -/
def raw (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ((F i).prefix_data j).path t ω

/-- The actual Y row glued from the coordinatewise interior lifetimes. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (F i).path t ω

theorem raw_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => raw F j t ω) :=
  continuous_pi fun i => ((F i).prefix_data j).continuous_path ω

theorem raw_adapted (j : ℕ) : StronglyAdapted ℱ (raw F j) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (((F i).prefix_data j).adapted t).measurable).stronglyMeasurable

theorem path_adapted : StronglyAdapted ℱ (path F) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => ((F i).path_adapted t).measurable).stronglyMeasurable

theorem raw_initial (j : ℕ) (ω : Ω) : raw F j 0 ω = x :=
  funext fun i => ((F i).prefix_data j).initial ω

theorem path_initial (ω : Ω) : path F 0 ω = x :=
  funext fun i => (F i).path_initial ω

/-- First among the genuine scalar compact-stage exit clocks. -/
def physicalClock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (F i).clock j ω)

theorem le_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t ≤ physicalClock F j ω ↔ ∀ i, t ≤ (F i).clock j ω := by
  simp [physicalClock, Finset.le_inf'_iff]

theorem lt_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t < physicalClock F j ω ↔ ∀ i, t < (F i).clock j ω := by
  simp [physicalClock, Finset.lt_inf'_iff]

theorem physicalClock_le (j : ℕ) (ω : Ω) (i : Fin (n+1)) :
    physicalClock F j ω ≤ (F i).clock j ω :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem physicalClock_pos (j : ℕ) (ω : Ω) : 0 < physicalClock F j ω :=
  (lt_physicalClock_iff F j ω 0).mpr fun i => (F i).clock_pos j ω

theorem physicalClock_le_horizon (j : ℕ) (ω : Ω) :
    physicalClock F j ω ≤ scalarInteriorHorizon j :=
  (physicalClock_le F j ω 0).trans (boundedClosedExitTime_le _ _ _)

theorem physicalClock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (physicalClock F j ω : WithTop ℝ≥0)) := by
  intro t
  have heq : {ω | (physicalClock F j ω : WithTop ℝ≥0) ≤ t} =
      ⋃ i, {ω | ((F i).clock j ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, WithTop.coe_le_coe, physicalClock,
      Finset.inf'_le_iff, Finset.mem_univ, true_and]
  rw [heq]
  exact MeasurableSet.iUnion fun i => (F i).clock_isStoppingTime j t

/-- The common compact exit is the closed exit of the minimum coordinate
interior sensor. -/
def physicalSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => scalarInteriorSensor (fun r v => raw F j r v i)
      ((E i).lower j) ((E i).upper j) t ω)

theorem physicalClock_eq_boundedClosedExitTime (j : ℕ) (ω : Ω) :
    physicalClock F j ω = boundedClosedExitTime (physicalSensor F j) (scalarInteriorHorizon j) ω := by
  apply le_antisymm
  · apply le_csInf ⟨scalarInteriorHorizon j, Or.inr (mem_singleton _)⟩
    intro r hr
    rcases hr with ⟨hrT,hr⟩ | hr
    · obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hr
      apply (physicalClock_le F j ω i).trans
      apply csInf_le ⟨0,fun _ _ => bot_le⟩
      exact Or.inl ⟨hrT,hi⟩
    · exact (mem_singleton_iff.mp hr).symm ▸ physicalClock_le_horizon F j ω
  · apply (le_physicalClock_iff F j ω _).mpr
    intro i
    exact yw_closed_exit_antitone_sensor _ _ _ ω
      (fun r => Finset.inf'_le _ (Finset.mem_univ i))

/-- A positive-gap stage stops no later than the original compact exits. -/
def stageClock (δ : ℝ) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  min (physicalClock F j ω) (interlacingGapExit δ (raw F j) (scalarInteriorHorizon j) ω)

theorem stageClock_le_physical (δ : ℝ) (j : ℕ) (ω : Ω) :
    stageClock F δ j ω ≤ physicalClock F j ω := min_le_left _ _

theorem stageClock_le_coordinate (δ : ℝ) (j : ℕ) (ω : Ω) (i : Fin (n+1)) :
    stageClock F δ j ω ≤ (F i).clock j ω :=
  (stageClock_le_physical F δ j ω).trans (physicalClock_le F j ω i)

theorem stageClock_le_horizon (δ : ℝ) (j : ℕ) (ω : Ω) :
    stageClock F δ j ω ≤ scalarInteriorHorizon j :=
  (stageClock_le_physical F δ j ω).trans (physicalClock_le_horizon F j ω)

theorem stageClock_isStoppingTime (δ : ℝ) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (stageClock F δ j ω : WithTop ℝ≥0)) := by
  simpa only [stageClock, ← WithTop.coe_inf] using
    (physicalClock_isStoppingTime F j).min
      (interlacingGapExit_isStoppingTime ℱ δ (raw F j) (raw_adapted F j)
        (raw_continuous F j) (scalarInteriorHorizon j))

/-- The exact common sensor can be combined with further X cutoffs. -/
def stageSensor (δ : ℝ) (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (physicalSensor F j t ω) (interlacingGapSensor δ (raw F j) t ω)

theorem stageClock_eq_boundedClosedExitTime (δ : ℝ) (j : ℕ) (ω : Ω) :
    stageClock F δ j ω = boundedClosedExitTime (stageSensor F δ j) (scalarInteriorHorizon j) ω := by
  unfold stageClock stageSensor interlacingGapExit
  rw [physicalClock_eq_boundedClosedExitTime, ← boundedClosedExitTime_min_sensor_horizon, min_self]

private theorem physicalSensor_state_continuous (j : ℕ) :
    Continuous (fun z : Fin (n+1) → ℝ => Finset.univ.inf' Finset.univ_nonempty
      (fun i => min (z i - (E i).lower j) ((E i).upper j - z i))) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  exact ((continuous_apply i).sub continuous_const).min
    (continuous_const.sub (continuous_apply i))

theorem stageSensor_continuous (δ : ℝ) (j : ℕ) (ω : Ω) :
    Continuous (fun s => stageSensor F δ j s ω) :=
  ((physicalSensor_state_continuous (E := E) j).comp (raw_continuous F j ω)).min
    (((interlacingGapControl_process ℱ δ _ (raw_adapted F j)
      (raw_continuous F j)).2.2.2) ω)

theorem stageSensor_adapted (δ : ℝ) (j : ℕ) : StronglyAdapted ℱ (stageSensor F δ j) := by
  intro t
  have hphys := (physicalSensor_state_continuous (E := E) j).comp_stronglyMeasurable (raw_adapted F j t)
  have hgap := (interlacingGapControl_process ℱ δ _ (raw_adapted F j) (raw_continuous F j)).2.2.1 t
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable (hphys.prodMk hgap)

/-- The moving walls freeze at a genuine common stopping time. -/
def walls (δ : ℝ) (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  raw F j (min t (stageClock F δ j ω)) ω

theorem walls_initial (δ : ℝ) (j : ℕ) (ω : Ω) : walls F δ j 0 ω = x := by
  simp [walls, raw_initial]

theorem walls_continuous (δ : ℝ) (j : ℕ) (ω : Ω) :
    Continuous (fun t => walls F δ j t ω) :=
  (raw_continuous F j ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (δ : ℝ) (j : ℕ) : StronglyAdapted ℱ (walls F δ j) := by
  have heq : stoppedProcess (raw F j) (fun ω => (stageClock F δ j ω : WithTop ℝ≥0)) =
      walls F δ j := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← heq]
  exact (raw_adapted F j).stoppedProcess (raw_continuous F j)
    (stageClock_isStoppingTime F δ j)

theorem walls_eq_raw (δ : ℝ) (j : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ stageClock F δ j ω) : walls F δ j t ω = raw F j t ω :=
  congrArg (fun s => raw F j s ω) (min_eq_left ht)

theorem walls_bounds (δ : ℝ) (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    walls F δ j t ω i ∈ Icc ((E i).lower j) ((E i).upper j) :=
  ((F i).prefix_data j).prefix_bounds (scalarInteriorHorizon_pos j)
    ((E i).lower_initial j) ((E i).upper_initial j) ω
    ((min_le_right t _).trans (stageClock_le_coordinate F δ j ω i))

theorem walls_strictMono {δ : ℝ} (hδ : 0 < δ)
    (hinit : ∀ i : Fin n, 2*δ ≤ x i.succ - x i.castSucc)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) : StrictMono (walls F δ j t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ (raw F j) (raw_continuous F j)
    (fun ω i => by rw [raw_initial]; exact hinit i) (scalarInteriorHorizon j) ω
    (min t (stageClock F δ j ω)) ((min_le_right _ _).trans (min_le_right _ _)) i
  exact sub_pos.mp (hδ.trans_le hg)

theorem stageClock_pos {δ : ℝ} (hδ : 0 < δ)
    (hinit : ∀ i : Fin n, 2*δ ≤ x i.succ - x i.castSucc)
    (j : ℕ) (ω : Ω) : 0 < stageClock F δ j ω := by
  apply lt_min (physicalClock_pos F j ω)
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _
    ((interlacingGapControl_process ℱ δ (raw F j) (raw_adapted F j)
      (raw_continuous F j)).2.2.2 ω) _ (scalarInteriorHorizon_pos j)
  change 0 < 1 - adjacentGapControl δ (raw F j 0 ω)
  rw [raw_initial,(adjacentGapControl_properties δ hδ x).2.1 hinit,sub_zero]
  exact zero_lt_one

/-- Canonical autonomous Y equations on their actual common prefix. Their paths
are the raw scalar prefix continuations and agree with the frozen walls up to
the genuine cutoff. -/
def equations (δ : ℝ) (j : ℕ) (i : Fin (n+1)) :
    UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) b (stageClock F δ j) :=
  (((F i).prefix_data j).toUnreflected ((F i).noise_cap j) ((F i).noise_bound j)).scalarRestrict
    (stageClock F δ j) (Eventually.of_forall fun ω => stageClock_le_coordinate F δ j ω i)

theorem equations_path (δ : ℝ) (j : ℕ) (i : Fin (n+1)) :
    (equations F δ j i).path = fun t ω => raw F j t ω i := rfl

theorem path_eq_raw_on_common_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ physicalClock F j ω → path F t ω = raw F j t ω := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).path_prefix] with ω hω j t ht
  exact funext fun i => hω i j t ((le_physicalClock_iff F j ω t).mp ht i)

end InterlacingDiffusions.Stochastic.DualInterlacingClock
