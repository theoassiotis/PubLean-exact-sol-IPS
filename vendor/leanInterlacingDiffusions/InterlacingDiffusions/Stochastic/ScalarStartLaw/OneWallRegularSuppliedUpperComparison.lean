module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedRankedUpperComparison

/-! Same-basis comparison for a supplied upper row with one genuine
physical reflecting wall. The shared cutoff omits physical wall contacts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  {F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j)}
  {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w isLower wall x)

local notation "δ" => C.delta
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower
local notation "q" => fun j => DualInterlacingClock.stageSensor F (δ j) j
local notation "τY" => fun j => DualInterlacingClock.stageClock F (δ j) j

/-- The regular chart clock using the supplied coordinates. It stops
only at an artificial side, the lower stage clock, or its cap. -/
def StageConstruction.suppliedUpperClock (j : ℕ) (U : ℝ≥0 → Ω → ι → ℝ) : Ω → ℝ≥0 :=
  regularWallCompactClock pL pU (q j) (scalarInteriorHorizon j)
    (C.charts.inner.lower j) (C.charts.inner.upper j) U

theorem StageConstruction.suppliedUpperClock_le_stageClock
    (j : ℕ) (U : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    C.suppliedUpperClock j U ω ≤ τY j ω := by
  change C.suppliedUpperClock j U ω ≤ DualInterlacingClock.stageClock F (δ j) j ω
  rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime]
  exact regularWallCompactClock_le_wall pL pU (q j) (scalarInteriorHorizon j)
    (C.charts.inner.lower j) (C.charts.inner.upper j) U ω

variable {lo' hi' : ι → Ω → C(ℝ≥0,ℝ)} {χ : ι → Ω → ℝ≥0}
  (U : ∀ i, ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
    (fun r => Real.sqrt (2*a r)) b (lo' i) (hi' i) (χ i))

local notation "Y" => (fun t ω i => (U i).path t ω)
local notation "X" => rawX F w δ C.charts C.prefixes
local notation "κ" => clock F w δ C.charts C.prefixes
local notation "υ" => fun j => C.suppliedUpperClock j Y
local notation "lo" => lower F w δ C.charts
local notation "hi" => upper F w δ C.charts

set_option maxHeartbeats 2200000 in
/-- Compare the exact chart clocks and all three upper components on
the original basis. Each push is supported by its ranked lower path
or its specified physical endpoint. -/
theorem StageConstruction.supplied_ranked_prefix_agreement
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (j : ℕ) (hCover : ∀ i, ∀ᵐ ω ∂P, υ j ω ≤ χ i ω)
    (hInit : ∀ i, (U i).path 0 =ᵐ[P] fun _ => x i)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ υ j ω,
      (∀ i k, w.lower i = some k → DualInterlacingClock.raw F j t ω k ≤ Y t ω i) ∧
      (∀ i k, w.upper i = some k → Y t ω i ≤ DualInterlacingClock.raw F j t ω k) ∧
      (∀ i, pL i = true → wall ≤ Y t ω i) ∧
      (∀ i, pU i = true → Y t ω i ≤ wall))
    (hLower : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).lowerPush ω).measure.restrict (Iic (υ j ω)),
      (pL i = true ∧ Y t ω i = wall) ∨
      ∃ k, w.lower i = some k ∧ Y t ω i = DualInterlacingClock.raw F j t ω k)
    (hUpper : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).upperPush ω).measure.restrict (Iic (υ j ω)),
      (pU i = true ∧ Y t ω i = wall) ∨
      ∃ k, w.upper i = some k ∧ Y t ω i = DualInterlacingClock.raw F j t ω k) :
    ∀ᵐ ω ∂P, κ j ω = υ j ω ∧ ∀ t ≤ υ j ω, ∀ i,
      X j t ω i = Y t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U i).upperPush ω t := by
  let A := C.charts.inner.lower j
  let D₁ := C.charts.inner.upper j
  let T := scalarInteriorHorizon j
  let s := fun t ω => min (q j t ω) (regularWallVectorSensor pL pU A D₁ (X j t ω))
  let r := fun t ω => min (q j t ω) (regularWallVectorSensor pL pU A D₁ (Y t ω))
  let m := fun t ω => min (s t ω) (r t ω)
  let η := boundedClosedExitTime m T
  have hη (ω : Ω) : η ω = min (κ j ω) (υ j ω) := by
    change boundedClosedExitTime (fun t v => min (s t v) (r t v)) T ω =
      min (boundedClosedExitTime s T ω) (boundedClosedExitTime r T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon s r T T ω
  have hRef (ω : Ω) : η ω ≤ κ j ω := (hη ω).le.trans (min_le_left _ _)
  have hSup (ω : Ω) : η ω ≤ υ j ω := (hη ω).le.trans (min_le_right _ _)
  have hDual (ω : Ω) : υ j ω ≤ τY j ω := C.suppliedUpperClock_le_stageClock j Y ω
  have hq₀ (ω : Ω) : 0 ≤ q j 0 ω := by
    have hStage := DualInterlacingClock.stageClock_pos F (C.delta_pos j) (C.gap j) j ω
    rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime] at hStage
    exact (boundedClosedExitTime_before _ _ _ 0 hStage).le
  have hqa := DualInterlacingClock.stageSensor_adapted F (δ j) j
  have hqc := DualInterlacingClock.stageSensor_continuous F (δ j) j
  have hYa : StronglyAdapted ℱ Y := fun t => by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((U i).adapted t).measurable).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (U i).continuous_path] with ω h
    exact continuous_pi h
  have hsA : StronglyAdapted ℱ s := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqa t).prodMk ((regularWallVectorSensor_continuous pL pU A D₁).comp_stronglyMeasurable
        ((C.prefixes j).adapted t)))
  have hrA : StronglyAdapted ℱ r := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqa t).prodMk ((regularWallVectorSensor_continuous pL pU A D₁).comp_stronglyMeasurable (hYa t)))
  have hmA : StronglyAdapted ℱ m := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hsA t).prodMk (hrA t))
  have hmC : ∀ᵐ ω ∂P, Continuous (fun t => m t ω) := by
    filter_upwards [hYc] with ω hY
    exact ((hqc ω).min ((regularWallVectorSensor_continuous pL pU A D₁).comp
      ((C.prefixes j).continuous ω))).min
      ((hqc ω).min ((regularWallVectorSensor_continuous pL pU A D₁).comp hY))
  have hStartX (ω : Ω) : ∀ i, X j 0 ω i ∈ Icc A D₁ := fun i => by
    simpa only [rawX,(C.prefixes j).initial] using C.charts.x_mem_inner j i
  have hStartY : ∀ᵐ ω ∂P, ∀ i, Y 0 ω i ∈ Icc A D₁ := by
    filter_upwards [ae_all_iff.mpr hInit] with ω h i
    rw [h i]
    exact C.charts.x_mem_inner j i
  have hLWall (i : ι) (hs : pL i = true) :
      C.charts.inner.lower j = wall ∧ C.charts.outer.lower j = wall := by
    have hb := (Bool.and_eq_true_iff.mp hs).1
    simp [ScalarOneWallExhaustion.lower,hb]
  have hUWall (i : ι) (hs : pU i = true) :
      C.charts.inner.upper j = wall ∧ C.charts.outer.upper j = wall := by
    have hb := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hs).1)
    simp [ScalarOneWallExhaustion.upper,hb]
  have hWithin : ∀ᵐ ω ∂P, ∀ t ≤ υ j ω, ∀ i, Y t ω i ∈ Icc A D₁ := by
    filter_upwards [hYc,hStartY,hInc] with ω hc hStart hI
    refine regularWallCompactClock_within (hqc ω) hc (hq₀ ω) hStart ?_ ?_
    · intro t ht i hs
      rw [hLWall i hs |>.1]
      exact (hI t ht).2.2.1 i hs
    · intro t ht i hs
      rw [hUWall i hs |>.1]
      exact (hI t ht).2.2.2 i hs
  have hWall (ω : Ω) (t : ℝ≥0) (ht : t ≤ η ω) :
      DualInterlacingClock.walls F (δ j) j t ω = DualInterlacingClock.raw F j t ω :=
    DualInterlacingClock.walls_eq_raw F (δ j) j ω ((ht.trans (hSup ω)).trans (hDual ω))
  have hLb (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, lo j i ω t ≤ Y t ω i := by
    filter_upwards [hInc,hWithin] with ω hIncω hWithinω t ht
    have ht' := ht.trans (hSup ω)
    cases h : w.lower i with
    | none =>
        simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          (C.charts.inner_outer_bounds j).1.trans ((hWithinω t ht' i).1)
    | some k =>
        simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hWall ω t ht]
          using (hIncω t ht').1 i k h
  have hUb (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, Y t ω i ≤ hi j i ω t := by
    filter_upwards [hInc,hWithin] with ω hIncω hWithinω t ht
    have ht' := ht.trans (hSup ω)
    cases h : w.upper i with
    | none =>
        simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hWithinω t ht' i).2).trans (C.charts.inner_outer_bounds j).2
    | some k =>
        simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hWall ω t ht]
          using (hIncω t ht').2.1 i k h
  have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).lowerPush ω).measure.restrict (Iic (η ω)),
      Y t ω i = lo j i ω t := by
    filter_upwards [hLower i] with ω hω
    have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hSup ω)) hω
    filter_upwards [he,ae_restrict_mem measurableSet_Iic] with t ht hw
    rcases ht with ⟨hs,he⟩ | ⟨k,hk,he⟩
    · have hn := (Bool.and_eq_true_iff.mp hs).2
      cases hh : w.lower i with
      | none => simpa only [lower,InterlacingWallIndices.wall,hh,ContinuousMap.const_apply,
          (hLWall i hs).2] using he
      | some k => simp [hh] at hn
    · simpa only [lower,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hWall ω t hw] using he
  have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).upperPush ω).measure.restrict (Iic (η ω)),
      Y t ω i = hi j i ω t := by
    filter_upwards [hUpper i] with ω hω
    have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hSup ω)) hω
    filter_upwards [he,ae_restrict_mem measurableSet_Iic] with t ht hw
    rcases ht with ⟨hs,he⟩ | ⟨k,hk,he⟩
    · have hn := (Bool.and_eq_true_iff.mp hs).2
      cases hh : w.upper i with
      | none => simpa only [upper,InterlacingWallIndices.wall,hh,ContinuousMap.const_apply,
          (hUWall i hs).2] using he
      | some k => simp [hh] at hn
    · simpa only [upper,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hWall ω t hw] using he
  have hEnd := C.charts.outer.physical_wall j
  have hDom : Icc (C.charts.outer.lower j) (C.charts.outer.upper j) \
      {if isLower then C.charts.outer.lower j else C.charts.outer.upper j} ⊆ I := by
    rw [hEnd]
    exact C.charts.outer.chart_subset j
  obtain ⟨hB,_,hN⟩ := (hEnd.symm ▸ D : ScalarRegularEndpointLimits a b I
    (if isLower then C.charts.outer.lower j else C.charts.outer.upper j)).compact_coefficients
    R isLower (C.charts.outer.lower_lt_upper j) hDom L hb hρ hnoise
  have hEq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      X j t ω i = Y t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U i).upperPush ω t := by
    let S := ((C.prefixes j).equation i).restrictPrefix η
      (Eventually.of_forall fun ω => (hRef ω).trans (clock_le_horizon F w δ C.charts C.prefixes j ω))
      (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let V := (U i).restrictPrefixWithSupport η ((hCover i).mono fun ω h => (hSup ω).trans h)
      (lo j i) (hi j i) (hLb i) (hUb i) (hL i) (hU i)
    have hInner (ω : Ω) (t : ℝ≥0) (hh : Y t ω i ∈ Icc A D₁) :
        Y t ω i ∈ Icc (C.charts.outer.lower j) (C.charts.outer.upper j) :=
      ⟨(C.charts.inner_outer_bounds j).1.trans hh.1,hh.2.trans (C.charts.inner_outer_bounds j).2⟩
    exact S.path_push_unique_of_contact V hmA hmC hρ 2
      (by simpa only [NNReal.coe_ofNat] using hN)
      (Eventually.of_forall fun ω t _ => (C.prefixes j).domain i ω t)
      (hWithin.mono fun ω h t ht => hInner ω t (h t (ht.trans (hSup ω)) i))
      L hB ((hInit i).mono fun ω h => ((C.prefixes j).initial i ω).trans h.symm)
      (Eventually.of_forall fun ω t _ => lower_lt_upper F w δ C.charts C.delta_pos C.gap j ω t i)
  filter_upwards [ae_all_iff.mpr hEq,hYc,hStartY] with ω hEqω hY hY₀
  have he : ∀ t ≤ min (κ j ω) (υ j ω), X j t ω = Y t ω := fun t ht =>
    funext fun i => (hEqω i t (ht.trans_eq (hη ω).symm)).1
  have hClock : κ j ω = υ j ω := le_antisymm
    (regularWallCompactClock_mono_of_prefix_agreement (hqc ω) hY
      (fun i => ⟨fun _ => (hY₀ i).1,fun _ => (hY₀ i).2⟩) le_rfl le_rfl le_rfl he)
    (regularWallCompactClock_mono_of_prefix_agreement (hqc ω) ((C.prefixes j).continuous ω)
      (fun i => ⟨fun _ => (hStartX ω i).1,fun _ => (hStartX ω i).2⟩) le_rfl le_rfl le_rfl
      (fun t ht => (he t (ht.trans_eq (min_comm _ _))).symm))
  refine ⟨hClock,fun t ht i => hEqω i t ?_⟩
  rw [hη,hClock,min_self]
  exact ht

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
