module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartChart
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero

/-! A common physical chart exit is the elapsed exit of every restart
that precedes it. The same clock stops every coordinate. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

open PositiveTimePathLaw

variable {E : Type*} [MetricSpace E]

/-- Capped first exit from the positive region of a continuous sensor. -/
def continuousChartExit (sensor : C(E,ℝ)) (T : ℝ≥0) (p : C(ℝ≥0,E)) : ℝ≥0 :=
  boundedClosedExitTime (fun t (q : C(ℝ≥0,E)) => sensor (q t)) T p

theorem continuousChartExit_le (sensor : C(E,ℝ)) (T : ℝ≥0) (p : C(ℝ≥0,E)) :
    continuousChartExit sensor T p ≤ T := boundedClosedExitTime_le _ _ _

theorem continuousChartExit_pos (sensor : C(E,ℝ)) {T : ℝ≥0} (p : C(ℝ≥0,E))
    (hT : 0 < T) (hInit : 0 < sensor (p 0)) : 0 < continuousChartExit sensor T p :=
  boundedClosedExitTime_pos_of_positive_initial _ _ _ (sensor.continuous.comp p.continuous) hInit hT

/-- The closed chart contains the entire stopped prefix including the
exit itself, when the starting position belongs to the closed chart. -/
theorem continuousChartExit_nonneg_through (sensor : C(E,ℝ)) (T : ℝ≥0) (p : C(ℝ≥0,E))
    (hInit : 0 ≤ sensor (p 0)) {t : ℝ≥0} (ht : t ≤ continuousChartExit sensor T p) :
    0 ≤ sensor (p t) :=
  closedExit_sensor_nonneg_through _ T p (sensor.continuous.comp p.continuous) hInit t ht

/-- An observation before the cap survives exactly when its entire
closed prefix lies strictly inside the chart. -/
theorem continuousChartExit_survives_iff (sensor : C(E,ℝ)) {T s : ℝ≥0} (hs : s < T)
    (p : C(ℝ≥0,E)) : s < continuousChartExit sensor T p ↔ ∀ t ≤ s, 0 < sensor (p t) := by
  constructor
  · intro h t ht
    exact boundedClosedExitTime_before (fun u (q : C(ℝ≥0,E)) => sensor (q u)) T p t (ht.trans_lt h)
  · intro h
    by_contra! hle
    have hTouch := boundedClosedExitTime_touch (fun u (q : C(ℝ≥0,E)) => sensor (q u)) T p
      (sensor.continuous.comp p.continuous) (hle.trans_lt hs)
    exact (not_le_of_gt (h _ hle)) hTouch

/-- Borel measurability of the actual chart exit on the continuous
physical path space, including paths starting outside the chart. -/
theorem measurable_continuousChartExit [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (sensor : C(E,ℝ)) (T : ℝ≥0) :
    Measurable (continuousChartExit sensor T) := by
  apply measurable_of_Ioi
  intro s
  by_cases hs : s < T
  · have hEq : continuousChartExit sensor T ⁻¹' Ioi s =
        openPathSurvival (sensor ⁻¹' Ioi (0 : ℝ)) (fun t (p : C(ℝ≥0,E)) => p t) s := by
      ext p
      exact continuousChartExit_survives_iff sensor hs p
    rw [hEq]
    exact measurableSet_openPathSurvival (isOpen_Ioi.preimage sensor.continuous) _ _
      (fun t _ => ContinuousMap.measurable_eval t) fun p => p.continuous
  · have hEq : continuousChartExit sensor T ⁻¹' Ioi s = ∅ := by
      ext p
      exact iff_false_intro ((continuousChartExit_le sensor T p).trans (le_of_not_gt hs)).not_gt
    rw [hEq]
    exact MeasurableSet.empty

/-- Once the original prefix has survived through `s`, subtracting its
elapsed time from the absolute chart exit gives exactly the chart exit of
the shifted path, with the corresponding remaining deterministic cap. -/
theorem continuousChartExit_shift_eq (sensor : C(E,ℝ)) {T s : ℝ≥0} (p : C(ℝ≥0,E))
    (hs : s < continuousChartExit sensor T p) :
    continuousChartExit sensor (T-s) (shift s p) = continuousChartExit sensor T p-s := by
  have hsT : s < T := hs.trans_le (continuousChartExit_le sensor T p)
  have hPast := (continuousChartExit_survives_iff sensor hsT p).mp hs
  apply eq_of_forall_lt_iff
  intro t
  by_cases ht : t < T-s
  · have htT : s+t < T := by
      simpa only [add_comm] using lt_tsub_iff_right.mp ht
    rw [continuousChartExit_survives_iff sensor ht (shift s p),lt_tsub_iff_right,
      add_comm t s,continuousChartExit_survives_iff sensor htT p]
    constructor
    · intro h r hr
      by_cases hrs : r ≤ s
      · exact hPast r hrs
      · have hq : r-s ≤ t := (tsub_le_iff_right).2 (by simpa only [add_comm] using hr)
        have hEval := h (r-s) hq
        rwa [shift_apply,add_tsub_cancel_of_le (le_of_not_ge hrs)] at hEval
    · intro h r hr
      exact h (s+r) (add_le_add le_rfl hr)
  · have hL := (continuousChartExit_le sensor (T-s) (shift s p)).trans (le_of_not_gt ht)
    have hR := (tsub_le_tsub_right (continuousChartExit_le sensor T p) s).trans (le_of_not_gt ht)
    exact iff_of_false hL.not_gt hR.not_gt

/-- For a positive restart of a path initially inside the chart, strict
survival is exactly the punctured chart event seen by the entrance history. -/
theorem puncturedChartSurvival_iff_lt_continuousChartExit
    (sensor : C(E,ℝ)) (p : C(ℝ≥0,E)) (hInit : 0 < sensor (p 0))
    (s : PositiveTime) {T : ℝ≥0} (hs : s.val < T) :
    puncture p ∈ puncturedChartSurvival sensor (Ioi (0 : ℝ)) s ↔
      s.val < continuousChartExit sensor T p := by
  rw [continuousChartExit_survives_iff sensor hs p]
  constructor
  · intro h t ht
    by_cases ht0 : 0 < t
    · exact h ⟨t,ht0⟩ ht
    · have hzero : t = 0 := le_antisymm (not_lt.mp ht0) bot_le
      simpa only [hzero] using hInit
  · intro h t ht
    exact h t.val ht

/-- There is one continuous interval sensor for all upper and lower
coordinates. Positivity imposes strict physical chart membership on both. -/
def jointIntervalChartSensor {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (l u : ℝ) : C(((ι → ℝ) × (κ → ℝ)),ℝ) := by
  let coord (i : ι ⊕ κ) : C(((ι → ℝ) × (κ → ℝ)),ℝ) :=
    Sum.elim (fun j => ⟨fun z => z.1 j,(continuous_apply j).comp continuous_fst⟩)
      (fun j => ⟨fun z => z.2 j,(continuous_apply j).comp continuous_snd⟩) i
  let f (i : ι ⊕ κ) (z : (ι → ℝ) × (κ → ℝ)) := min (coord i z-l) (u-coord i z)
  exact ⟨fun z => Finset.univ.inf' Finset.univ_nonempty (fun i => f i z),
    Continuous.finset_inf'_apply _ fun i _ => ((coord i).continuous.sub continuous_const).min
      (continuous_const.sub (coord i).continuous)⟩

theorem jointIntervalChartSensor_pos_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (l u : ℝ) (z : (ι → ℝ) × (κ → ℝ)) :
    0 < jointIntervalChartSensor l u z ↔ (∀ i, z.1 i ∈ Ioo l u) ∧ (∀ j, z.2 j ∈ Ioo l u) := by
  change 0 < Finset.univ.inf' Finset.univ_nonempty _ ↔ _
  rw [Finset.lt_inf'_iff]
  simp only [Finset.mem_univ,true_implies,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    ContinuousMap.coe_mk,lt_min_iff,sub_pos,mem_Ioo]

theorem jointIntervalChartSensor_nonneg_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (l u : ℝ) (z : (ι → ℝ) × (κ → ℝ)) :
    0 ≤ jointIntervalChartSensor l u z ↔ (∀ i, z.1 i ∈ Icc l u) ∧ (∀ j, z.2 j ∈ Icc l u) := by
  change 0 ≤ Finset.univ.inf' Finset.univ_nonempty _ ↔ _
  rw [Finset.le_inf'_iff]
  simp only [Finset.mem_univ,true_implies,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    ContinuousMap.coe_mk,le_min_iff,sub_nonneg,mem_Icc]

namespace ContinuousPathHorizon

/-- Extend a continuous finite segment past its horizon by its terminal
value. All observations inside the original horizon are unchanged. -/
def extendByConstant {H : Type*} [TopologicalSpace H]
    (T : ℝ≥0) (p : C(Iic T,H)) : C(ℝ≥0,H) :=
  p.comp ⟨fun t => ⟨min t T,min_le_right _ _⟩,(continuous_id.min continuous_const).subtype_mk _⟩

@[simp] theorem extendByConstant_apply_of_le {H : Type*} [TopologicalSpace H]
    {T t : ℝ≥0} (p : C(Iic T,H)) (ht : t ≤ T) :
    extendByConstant T p t = p ⟨t,ht⟩ := by
  apply congrArg p
  exact Subtype.ext (min_eq_left ht)

@[fun_prop] theorem measurable_extendByConstant {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    (T : ℝ≥0) : Measurable (extendByConstant (H := H) T) :=
  (ContinuousMap.continuous_precomp _).measurable

end ContinuousPathHorizon

end InterlacingDiffusions.Stochastic
