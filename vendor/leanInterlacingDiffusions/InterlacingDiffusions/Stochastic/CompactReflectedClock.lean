module

public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks

/-! The common compact clock stops at the actual wall clock or when an
X coordinate first hits the boundary of the smaller chart. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

/-- Positive exactly when every X coordinate is inside the cutoff interval. -/
def compactVectorSensor (l u : ℝ) (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => min (x i-l) (u-x i))

theorem compactVectorSensor_continuous (l u : ℝ) :
    Continuous (compactVectorSensor (ι := ι) l u) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  exact ((continuous_apply i).sub continuous_const).min (continuous_const.sub (continuous_apply i))

theorem compactVectorSensor_nonneg_iff {l u : ℝ} {x : ι → ℝ} :
    0 ≤ compactVectorSensor l u x ↔ ∀ i, x i ∈ Icc l u := by
  simp only [compactVectorSensor,Finset.le_inf'_iff,Finset.mem_univ,true_implies,
    le_min_iff,sub_nonneg,mem_Icc]

theorem compactVectorSensor_pos_iff {l u : ℝ} {x : ι → ℝ} :
    0 < compactVectorSensor l u x ↔ ∀ i, x i ∈ Ioo l u := by
  simp only [compactVectorSensor,Finset.lt_inf'_iff,Finset.mem_univ,true_implies,
    lt_min_iff,sub_pos,mem_Ioo]

/-- The actual raw joint cutoff. -/
def compactReflectedClock (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (fun t v => min (q t v) (compactVectorSensor l u (X t v))) T ω

theorem compactReflectedClock_le_wall (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    compactReflectedClock q T l u X ω ≤ boundedClosedExitTime q T ω := by
  simpa only [compactReflectedClock,min_self] using
    (boundedClosedExitTime_min_sensor_horizon q
      (fun t v => compactVectorSensor l u (X t v)) T T ω).trans_le (min_le_left _ _)

theorem compactReflectedClock_within {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {l u : ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {ω : Ω}
    (hqc : Continuous (fun t => q t ω)) (hXc : Continuous (fun t => X t ω))
    (hq₀ : 0 ≤ q 0 ω) (hStart : ∀ i, X 0 ω i ∈ Icc l u) :
    ∀ t ≤ compactReflectedClock q T l u X ω, ∀ i, X t ω i ∈ Icc l u := by
  intro t ht
  have hInit := le_min hq₀ (compactVectorSensor_nonneg_iff.mpr hStart)
  have h := closedExit_sensor_nonneg_through
    (fun t v => min (q t v) (compactVectorSensor l u (X t v))) T ω
    (hqc.min ((compactVectorSensor_continuous l u).comp hXc)) hInit t ht
  exact compactVectorSensor_nonneg_iff.mp (le_min_iff.mp h).2

theorem compactReflectedClock_strict_before {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {l u : ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {ω : Ω} {t : ℝ≥0}
    (ht : t < compactReflectedClock q T l u X ω) :
    ∀ i, X t ω i ∈ Ioo l u :=
  compactVectorSensor_pos_iff.mp (lt_min_iff.mp (boundedClosedExitTime_before _ _ _ _ ht)).2

theorem compactReflectedClock_hit_x {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {l u : ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {ω : Ω}
    (hqc : Continuous (fun t => q t ω)) (hXc : Continuous (fun t => X t ω))
    (hStart : ∀ i, X 0 ω i ∈ Icc l u)
    (h : compactReflectedClock q T l u X ω < boundedClosedExitTime q T ω) :
    ∃ i, X (compactReflectedClock q T l u X ω) ω i = l ∨
      X (compactReflectedClock q T l u X ω) ω i = u := by
  let t := compactReflectedClock q T l u X ω
  have hq := boundedClosedExitTime_before q T ω t h
  have ht : t < T := h.trans_le (boundedClosedExitTime_le q T ω)
  have htouch := boundedClosedExitTime_touch
    (fun s v => min (q s v) (compactVectorSensor l u (X s v))) T ω
    (hqc.min ((compactVectorSensor_continuous l u).comp hXc)) ht
  have hneg := (min_le_iff.mp htouch).resolve_left (not_le.mpr hq)
  have hq₀ := (boundedClosedExitTime_before q T ω 0 (lt_of_le_of_lt bot_le h)).le
  have hWithin := compactReflectedClock_within hqc hXc hq₀ hStart t le_rfl
  obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hneg
  rcases min_le_iff.mp hi with hL | hU
  · exact ⟨i,Or.inl (le_antisymm (sub_nonpos.mp hL) (hWithin i).1)⟩
  · exact ⟨i,Or.inr (le_antisymm (hWithin i).2 (sub_nonpos.mp hU))⟩

theorem compactReflectedClock_mono_of_prefix_agreement
    {q r : ℝ≥0 → Ω → ℝ} {T U : ℝ≥0} {l u l' u' : ℝ}
    {X Y : ℝ≥0 → Ω → ι → ℝ} {ω : Ω}
    (hrc : Continuous (fun t => r t ω)) (hYc : Continuous (fun t => Y t ω))
    (hY₀ : ∀ i, Y 0 ω i ∈ Icc l' u')
    (hl : l' ≤ l) (hu : u ≤ u')
    (hWall : boundedClosedExitTime q T ω ≤ boundedClosedExitTime r U ω)
    (hEq : ∀ t ≤ min (compactReflectedClock q T l u X ω) (compactReflectedClock r U l' u' Y ω),
      X t ω = Y t ω) :
    compactReflectedClock q T l u X ω ≤ compactReflectedClock r U l' u' Y ω := by
  by_contra! h
  let s := compactReflectedClock r U l' u' Y ω
  have hs : s < boundedClosedExitTime r U ω :=
    h.trans_le ((compactReflectedClock_le_wall q T l u X ω).trans hWall)
  obtain ⟨i,hi⟩ := compactReflectedClock_hit_x hrc hYc hY₀ hs
  have hXY := hEq s (le_min h.le le_rfl)
  have hXi := compactReflectedClock_strict_before h i
  have hYi := congrFun hXY i
  rcases hi with hL | hU
  · linarith only [hYi,hL,hl,hXi.1]
  · linarith only [hYi,hU,hu,hXi.2]

end InterlacingDiffusions.Stochastic
