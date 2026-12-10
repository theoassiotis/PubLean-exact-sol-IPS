module

public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallData

/-! Compact stopping geometry for (20) with the physical reflecting
lower wall on the Y level. The X cutoff is only the artificial right side. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ)
  (δ yCut : ℝ) (T : ℝ≥0)

/-- The lower stage exits on the first artificial right contact, the
positive-gap cutoff, or the deterministic cap. The physical left wall
does not enter the sensor. -/
def lowerSensor (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty (fun i => yCut-Y t ω i))
    (interlacingGapSensor δ Y t ω)

def lowerClock : Ω → ℝ≥0 :=
  boundedClosedExitTime (lowerSensor Y δ yCut) T

theorem lowerClock_le_horizon (ω : Ω) : lowerClock Y δ yCut T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem lowerSensor_continuous (hYc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω) :
    Continuous (fun t => lowerSensor Y δ yCut t ω) := by
  apply Continuous.min
  · apply Continuous.finset_inf'_apply
    intro i _
    exact continuous_const.sub ((continuous_apply i).comp (hYc ω))
  · exact continuous_const.sub ((adjacentGapControl_continuous δ).comp (hYc ω))

theorem lowerSensor_adapted (ℱ : Filtration ℝ≥0 mΩ) (hYa : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (lowerSensor Y δ yCut) := by
  intro t
  have hF : Continuous (fun z : Fin (n+1) → ℝ => min
      (Finset.univ.inf' Finset.univ_nonempty (fun i => yCut-z i)) (1-adjacentGapControl δ z)) := by
    apply Continuous.min
    · apply Continuous.finset_inf'_apply
      intro i _
      exact continuous_const.sub (continuous_apply i)
    · exact continuous_const.sub (adjacentGapControl_continuous δ)
  exact hF.comp_stronglyMeasurable (hYa t)

theorem lowerClock_isStoppingTime (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous (fun t => Y t ω)) :
    IsStoppingTime ℱ (fun ω => (lowerClock Y δ yCut T ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (lowerSensor_adapted Y δ yCut ℱ hYa) (lowerSensor_continuous Y δ yCut hYc) T

theorem lowerClock_le_gap (ω : Ω) :
    lowerClock Y δ yCut T ω ≤ interlacingGapExit δ Y T ω :=
  yw_closed_exit_antitone_sensor _ _ _ _ fun _ => min_le_right _ _

theorem lowerClock_le_right (ω : Ω) (i : Fin (n+1)) :
    lowerClock Y δ yCut T ω ≤
      boundedClosedExitTime (fun t ω => yCut-Y t ω i) T ω :=
  yw_closed_exit_antitone_sensor _ _ _ _ fun _ =>
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

theorem lowerClock_pos (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hδ : 0 < δ) (hT : 0 < T)
    (hStart : ∀ ω i, Y 0 ω i < yCut)
    (hGap : ∀ ω (i : Fin n), 2*δ ≤ Y 0 ω i.succ-Y 0 ω i.castSucc) (ω : Ω) :
    0 < lowerClock Y δ yCut T ω := by
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _ (lowerSensor_continuous Y δ yCut hYc ω) _ hT
  change 0 < min _ (1-adjacentGapControl δ (Y 0 ω))
  rw [(adjacentGapControl_properties δ hδ (Y 0 ω)).2.1 (hGap ω),sub_zero]
  refine lt_min ?_ zero_lt_one
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => sub_pos.mpr (hStart ω i)

/-- The literal independent lower paths freeze at their common compact
stopping time to give globally separated moving boundaries for X. -/
def walls (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  Y (min t (lowerClock Y δ yCut T ω)) ω

theorem walls_continuous (hYc : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω) :
    Continuous (fun t => walls Y δ yCut T t ω) :=
  (hYc ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous (fun t => Y t ω)) :
    StronglyAdapted ℱ (walls Y δ yCut T) := by
  have heq : stoppedProcess Y (fun ω => (lowerClock Y δ yCut T ω : WithTop ℝ≥0)) =
      walls Y δ yCut T := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← heq]
  exact hYa.stoppedProcess hYc (lowerClock_isStoppingTime Y δ yCut T ℱ hYa hYc)

theorem walls_eq_raw (ω : Ω) {t : ℝ≥0} (ht : t ≤ lowerClock Y δ yCut T ω) :
    walls Y δ yCut T t ω = Y t ω :=
  congrArg (fun s => Y s ω) (min_eq_left ht)

theorem walls_strictMono (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hδ : 0 < δ)
    (hGap : ∀ ω (i : Fin n), 2*δ ≤ Y 0 ω i.succ-Y 0 ω i.castSucc) (ω : Ω) (t : ℝ≥0) :
    StrictMono (walls Y δ yCut T t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ Y hYc hGap T ω
    (min t (lowerClock Y δ yCut T ω))
    ((min_le_right _ _).trans (lowerClock_le_gap Y δ yCut T ω)) i
  exact sub_pos.mp (hδ.trans_le hg)

def wallPath (i : Fin (n+1)) (ω : Ω)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls Y δ yCut T t ω i,(continuous_apply i).comp (walls_continuous Y δ yCut T hYc ω)⟩

theorem wallPath_adapted (ℱ : Filtration ℝ≥0 mΩ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (i : Fin (n+1)) :
    StronglyAdapted ℱ (fun t ω => wallPath Y δ yCut T i ω hYc t) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable (walls_adapted Y δ yCut T ℱ hYa hYc t)

/-- The sole upper spatial cutoff uses X's largest coordinate. Every
X coordinate already has a genuine moving lower wall. -/
def jointSensor (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (xCut : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (lowerSensor Y δ yCut t ω) (xCut-X t ω (Fin.last n))

def jointClock (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (xCut : ℝ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (jointSensor Y δ yCut X xCut) T

theorem jointClock_eq_min (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (xCut : ℝ) (ω : Ω) :
    jointClock Y δ yCut T X xCut ω = min (lowerClock Y δ yCut T ω)
      (boundedClosedExitTime (fun t ω => xCut-X t ω (Fin.last n)) T ω) := by
  change boundedClosedExitTime (fun t ω => min (lowerSensor Y δ yCut t ω)
    (xCut-X t ω (Fin.last n))) T ω = _
  simpa only [lowerClock,min_self] using
    boundedClosedExitTime_min_sensor_horizon
      (lowerSensor Y δ yCut) (fun t ω => xCut-X t ω (Fin.last n)) T T ω

/-- Stieltjes mass through a closed stage vanishes if the regulator is
supported on contact and there is no contact strictly before its end. -/
theorem regulator_zero_through_of_no_contact
    (K : StieltjesFunction ℝ≥0) (hK : Continuous K) (hInit : K 0 = 0)
    {τ t : ℝ≥0} (ht : t ≤ τ) {contact : Set ℝ≥0}
    (hSupport : ∀ᵐ s ∂K.measure.restrict (Iic τ), s ∈ contact)
    (hAvoid : ∀ s < t, s ∉ contact) : K t = 0 := by
  have hdt : K.measure {t} = 0 := by
    rw [StieltjesFunction.measure_singleton,
      (hK.continuousAt.continuousWithinAt).leftLim_eq]
    simp
  have hnull : K.measure (Ioc 0 t) = 0 := by
    have hRestr : (K.measure.restrict (Iic τ)) (Ioc 0 t) = K.measure (Ioc 0 t) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      congr 1
      exact inter_eq_left.mpr (fun s hs => hs.2.trans ht)
    have hds : (K.measure.restrict (Iic τ)) {t} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null inter_subset_left hdt
    rw [← hRestr]
    apply measure_mono_null (t := contactᶜ ∪ {t}) ?_
      (measure_union_null (ae_iff.mp hSupport) hds)
    intro s hs
    by_cases h : s = t
    · exact Or.inr h
    · exact Or.inl (hAvoid s (lt_of_le_of_ne hs.2 h))
  exact (Reflection.stieltjes_eq_of_measure_Ioc_zero K bot_le hnull).symm.trans hInit

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
