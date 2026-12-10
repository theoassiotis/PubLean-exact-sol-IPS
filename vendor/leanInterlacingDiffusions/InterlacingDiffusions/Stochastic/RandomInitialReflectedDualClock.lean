module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedGap
public import InterlacingDiffusions.Stochastic.RandomInitialDualPrefix
public import InterlacingDiffusions.Stochastic.CompactReflectedClock
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime

/-! Common compact cutoff for actual autonomous scalar prefixes with a strictly
ordered random initial row. The stopping time retains both the original
physical exit sensors and the sample's time-zero gap scale. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialDualClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)),
    RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) b (E.lower j) (E.upper j) (fun ω => y ω i)
      (scalarInteriorHorizon j))

def raw (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (F j i).path t ω

theorem raw_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => raw F j t ω) :=
  continuous_pi fun i => (F j i).continuous_path ω

theorem raw_adapted (j : ℕ) : StronglyAdapted ℱ (raw F j) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => ((F j i).adapted t).measurable).stronglyMeasurable

theorem raw_initial (j : ℕ) (ω : Ω) : raw F j 0 ω = y ω :=
  funext fun i => (F j i).initial ω

include F in
theorem initial_measurable : Measurable[ℱ 0] y := by
  have heq : raw F 0 0 = y := funext (raw_initial F 0)
  rw [← heq]
  exact (raw_adapted F 0 0).measurable

/-- The literal minimum of all original coordinate spatial sensors. -/
def physicalSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  compactVectorSensor (E.lower j) (E.upper j) (raw F j t ω)

def physicalClock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (physicalSensor F j) (scalarInteriorHorizon j) ω

def coordinateClock (j : ℕ) (i : Fin (n+1)) (ω : Ω) : ℝ≥0 :=
  scalarInteriorExit (F j i).path (E.lower j) (E.upper j) (scalarInteriorHorizon j) ω

theorem physicalClock_le_coordinate (j : ℕ) (i : Fin (n+1)) (ω : Ω) :
    physicalClock F j ω ≤ coordinateClock F j i ω :=
  yw_closed_exit_antitone_sensor _ _ _ ω
    (fun _ => Finset.inf'_le _ (Finset.mem_univ i))

theorem physicalClock_le_horizon (j : ℕ) (ω : Ω) :
    physicalClock F j ω ≤ scalarInteriorHorizon j :=
  boundedClosedExitTime_le _ _ _

theorem physicalClock_eq_inf (j : ℕ) (ω : Ω) :
    physicalClock F j ω =
      Finset.univ.inf' Finset.univ_nonempty (fun i => coordinateClock F j i ω) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun i _ => physicalClock_le_coordinate F j i ω)
  · apply le_csInf ⟨scalarInteriorHorizon j, Or.inr (mem_singleton _)⟩
    intro r hr
    rcases hr with ⟨hrt,hr⟩ | hr
    · change Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (n+1) => min (raw F j r ω i-E.lower j) (E.upper j-raw F j r ω i)) ≤ 0 at hr
      obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hr
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans <|
        csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hrt,hi⟩)
    · have h_i : coordinateClock F j 0 ω ≤ scalarInteriorHorizon j :=
        boundedClosedExitTime_le _ _ _
      rw [mem_singleton_iff.mp hr]
      exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n+1)))).trans h_i

theorem le_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t ≤ physicalClock F j ω ↔ ∀ i, t ≤ coordinateClock F j i ω := by
  rw [physicalClock_eq_inf]
  simp [Finset.le_inf'_iff]

theorem lt_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t < physicalClock F j ω ↔ ∀ i, t < coordinateClock F j i ω := by
  rw [physicalClock_eq_inf]
  simp [Finset.lt_inf'_iff]

/-- The gap sensor starts from the actual time-zero random row. -/
def gapExit (j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) (raw F j))
    (scalarInteriorHorizon j) ω

def stageSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (physicalSensor F j t ω)
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) (raw F j) t ω)

def stageClock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (stageSensor F j) (scalarInteriorHorizon j) ω

theorem stageClock_eq_min (j : ℕ) (ω : Ω) :
    stageClock F j ω = min (physicalClock F j ω) (gapExit F j ω) := by
  unfold stageClock physicalClock gapExit stageSensor
  simpa only [min_self] using
    boundedClosedExitTime_min_sensor_horizon (physicalSensor F j)
      (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) (raw F j))
      (scalarInteriorHorizon j) (scalarInteriorHorizon j) ω

theorem stageClock_le_physical (j : ℕ) (ω : Ω) : stageClock F j ω ≤ physicalClock F j ω := by
  rw [stageClock_eq_min]
  exact min_le_left _ _

theorem stageClock_le_coordinate (j : ℕ) (i : Fin (n+1)) (ω : Ω) :
    stageClock F j ω ≤ coordinateClock F j i ω :=
  (stageClock_le_physical F j ω).trans (physicalClock_le_coordinate F j i ω)

theorem stageClock_le_horizon (j : ℕ) (ω : Ω) :
    stageClock F j ω ≤ scalarInteriorHorizon j :=
  boundedClosedExitTime_le _ _ _

theorem stageSensor_continuous (j : ℕ) (ω : Ω) :
    Continuous (fun t => stageSensor F j t ω) :=
  ((compactVectorSensor_continuous _ _).comp (raw_continuous F j ω)).min
    (RandomInitialWalls.gapSensor_continuous _ _ (raw_continuous F j ω))

theorem stageSensor_adapted (j : ℕ) : StronglyAdapted ℱ (stageSensor F j) := by
  intro t
  have hGap := RandomInitialWalls.gapSensor_adapted ℱ (RandomInitialWalls.gapParameter y j)
    (@RandomInitialWalls.measurable_gapParameter Ω (ℱ 0) n y (initial_measurable F) j) (raw F j) (raw_adapted F j)
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((compactVectorSensor_continuous _ _).comp_stronglyMeasurable (raw_adapted F j t)).prodMk (hGap t))

theorem stageClock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (stageClock F j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (stageSensor_adapted F j)
    (stageSensor_continuous F j) (scalarInteriorHorizon j)

theorem stageSensor_pos_initial (j : ℕ) (ω : Ω) (hy : StrictMono (y ω))
    (hI : ∀ i, y ω i ∈ Ioo (E.lower j) (E.upper j)) :
    0 < stageSensor F j 0 ω := by
  have hδ := RandomInitialWalls.gapParameter_pos hy j
  have hg := RandomInitialWalls.two_mul_gapParameter_le_gap hy j
  have hInit := RandomInitialWalls.gapSensor_initial (RandomInitialWalls.gapParameter y j)
    (raw F j) ω hδ (by simpa only [raw_initial] using hg)
  unfold stageSensor physicalSensor
  rw [hInit, raw_initial]
  exact lt_min (compactVectorSensor_pos_iff.mpr hI) zero_lt_one

theorem stageClock_pos (j : ℕ) (ω : Ω) (hy : StrictMono (y ω))
    (hI : ∀ i, y ω i ∈ Ioo (E.lower j) (E.upper j)) :
    0 < stageClock F j ω :=
  boundedClosedExitTime_pos_of_positive_initial _ _ _ (stageSensor_continuous F j ω)
    (stageSensor_pos_initial F j ω hy hI) (scalarInteriorHorizon_pos j)

def walls (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  raw F j (min t (stageClock F j ω)) ω

theorem walls_initial (j : ℕ) (ω : Ω) : walls F j 0 ω = y ω := by
  unfold walls
  rw [min_eq_left (show (0 : ℝ≥0) ≤ stageClock F j ω from bot_le), raw_initial]

theorem walls_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => walls F j t ω) :=
  (raw_continuous F j ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (j : ℕ) : StronglyAdapted ℱ (walls F j) := by
  have heq : stoppedProcess (raw F j) (fun ω => (stageClock F j ω : WithTop ℝ≥0)) =
      walls F j := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← heq]
  exact (raw_adapted F j).stoppedProcess (raw_continuous F j) (stageClock_isStoppingTime F j)

theorem walls_eq_raw (j : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ stageClock F j ω) : walls F j t ω = raw F j t ω :=
  congrArg (fun s => raw F j s ω) (min_eq_left ht)

theorem walls_bounds (j : ℕ) (ω : Ω) (t : ℝ≥0) (hy : StrictMono (y ω))
    (hI : ∀ i, y ω i ∈ Ioo (E.lower j) (E.upper j)) :
    ∀ i, walls F j t ω i ∈ Icc (E.lower j) (E.upper j) := by
  have hb := closedExit_sensor_nonneg_through (stageSensor F j) (scalarInteriorHorizon j) ω
    (stageSensor_continuous F j ω) (stageSensor_pos_initial F j ω hy hI).le
    (min t (stageClock F j ω)) (min_le_right _ _)
  exact compactVectorSensor_nonneg_iff.mp (le_min_iff.mp hb).1

theorem walls_strictMono (j : ℕ) (ω : Ω) (t : ℝ≥0) (hy : StrictMono (y ω))
    (hI : ∀ i, y ω i ∈ Ioo (E.lower j) (E.upper j)) :
    StrictMono (walls F j t ω) := by
  have hb := closedExit_sensor_nonneg_through (stageSensor F j) (scalarInteriorHorizon j) ω
    (stageSensor_continuous F j ω) (stageSensor_pos_initial F j ω hy hI).le
    (min t (stageClock F j ω)) (min_le_right _ _)
  exact RandomInitialWalls.strictMono_of_nonneg_gapSensor
    (RandomInitialWalls.gapParameter_pos hy j) (le_min_iff.mp hb).2

def wallPath (j : ℕ) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls F j t ω i, (continuous_apply i).comp (walls_continuous F j ω)⟩

theorem wallPath_apply (j : ℕ) (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    wallPath F j i ω t = walls F j t ω i := rfl

theorem wallPath_adapted (j : ℕ) (i : Fin (n+1)) :
    StronglyAdapted ℱ (fun t ω => wallPath F j i ω t) := fun t =>
  (continuous_apply i).comp_stronglyMeasurable (walls_adapted F j t)

def equations (j : ℕ) (i : Fin (n+1)) :
    UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) b (stageClock F j) :=
  (F j i).equation.scalarRestrict (stageClock F j)
    (Eventually.of_forall fun ω => stageClock_le_coordinate F j i ω)

theorem equations_path (j : ℕ) (i : Fin (n+1)) :
    (equations F j i).path = fun t ω => raw F j t ω i := (F j i).equation_path

end InterlacingDiffusions.Stochastic.RandomInitialDualClock
