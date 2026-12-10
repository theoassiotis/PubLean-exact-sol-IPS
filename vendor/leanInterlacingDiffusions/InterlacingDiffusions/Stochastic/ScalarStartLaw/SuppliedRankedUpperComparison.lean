module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedSolution

/-! Same-basis comparison of a supplied upper SDER with the ranked
compact reference. Only the original incidence and Stieltjes support at
the genuine walls enter. All comparisons are on closed prefixes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Reframe

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0,ℝ)} {cutoff : Ω → ℝ≥0}

/-- Restrict a prefix and give its unchanged pushes the new supported walls.
An artificial wall may be inactive even when an old auxiliary wall meets
the path at some times of zero Stieltjes mass. -/
def ReflectedPrefixEquation.restrictPrefixWithSupport
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff)
    (κ : Ω → ℝ≥0) (hκ : ∀ᵐ ω ∂P, κ ω ≤ cutoff ω)
    (lo hi : Ω → C(ℝ≥0,ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, lo ω t ≤ S.path t ω)
    (hUb : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, S.path t ω ≤ hi ω t)
    (hL : ∀ᵐ ω ∂P, ∀ᵐ t ∂(S.lowerPush ω).measure.restrict (Iic (κ ω)), S.path t ω = lo ω t)
    (hU : ∀ᵐ ω ∂P, ∀ᵐ t ∂(S.upperPush ω).measure.restrict (Iic (κ ω)), S.path t ω = hi ω t) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo hi κ := by
  let S' := S.restrictPrefix κ hκ lower upper
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  exact { S' with
    lower_bound := hLb
    upper_bound := hUb
    lower_contact := hL
    upper_contact := hU
  }

end Reframe

namespace RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω - YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  {G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i)}
  {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "q" => RandomInitialDualClock.stageSensor F
local notation "τY" => RandomInitialDualClock.stageClock F

/-- The ranked joint chart clock with the supplied upper paths in place of
the reference paths. It uses the reference lower stage and the same inner
interval for its upper coordinates. -/
def InteriorStageConstruction.suppliedUpperClock (j : ℕ) (U : ℝ≥0 → Ω → ι → ℝ) : Ω → ℝ≥0 :=
  compactReflectedClock (q j) (scalarInteriorHorizon j) (C.inner.lower j) (C.inner.upper j) U

/-- The literal joint chart is the minimum of its lower clock and the
supplied upper exit from the inner interval, with the common cap. -/
theorem InteriorStageConstruction.suppliedUpperClock_eq_min
    (j : ℕ) (U : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    C.suppliedUpperClock j U ω = min (τY j ω)
      (boundedClosedExitTime (fun t v => compactVectorSensor (C.inner.lower j) (C.inner.upper j) (U t v))
        (scalarInteriorHorizon j) ω) := by
  simpa only [InteriorStageConstruction.suppliedUpperClock,compactReflectedClock,
    RandomInitialDualClock.stageClock,min_self] using
    boundedClosedExitTime_min_sensor_horizon (q j)
      (fun t v => compactVectorSensor (C.inner.lower j) (C.inner.upper j) (U t v))
      (scalarInteriorHorizon j) (scalarInteriorHorizon j) ω

theorem InteriorStageConstruction.suppliedUpperClock_le_stageClock
    (j : ℕ) (U : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    C.suppliedUpperClock j U ω ≤ τY j ω := by
  rw [C.suppliedUpperClock_eq_min]
  exact min_le_left _ _

variable {lo' hi' : ι → Ω → C(ℝ≥0,ℝ)} {χ : ι → Ω → ℝ≥0}
  (U : ∀ i, ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
    (fun r => Real.sqrt (2*a r)) b (lo' i) (hi' i) (χ i))

local notation "Y" => (fun t ω i => (U i).path t ω)
local notation "X" => rawX F w x C.outer C.prefixes
local notation "κ" => clock F w x C.outer C.inner C.prefixes
local notation "υ" => fun j => C.suppliedUpperClock j Y
local notation "lo" => lower F w C.outer
local notation "hi" => upper F w C.outer

set_option maxHeartbeats 1800000 in
/-- Compare the literal compact cutoffs and all three original upper
components, using the same Brownian coordinates and the true ranked walls.
Supplied equations can end at their own joint chart clock. On an absent
side the ranked Stieltjes support condition makes that regulator inactive. -/
theorem InteriorStageConstruction.supplied_ranked_prefix_agreement
    (hy : ∀ ω, StrictMono (y ω))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (j : ℕ) (hCover : ∀ i, ∀ᵐ ω ∂P, υ j ω ≤ χ i ω)
    (hInit : ∀ i, (U i).path 0 =ᵐ[P] fun _ => (x i).val)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ υ j ω,
      (∀ i k, w.lower i = some k → RandomInitialDualClock.raw F j t ω k ≤ Y t ω i) ∧
      (∀ i k, w.upper i = some k → Y t ω i ≤ RandomInitialDualClock.raw F j t ω k))
    (hLower : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).lowerPush ω).measure.restrict (Iic (υ j ω)),
      ∃ k, w.lower i = some k ∧ Y t ω i = RandomInitialDualClock.raw F j t ω k)
    (hUpper : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).upperPush ω).measure.restrict (Iic (υ j ω)),
      ∃ k, w.upper i = some k ∧ Y t ω i = RandomInitialDualClock.raw F j t ω k) :
    ∀ᵐ ω ∂P, κ j ω = υ j ω ∧ ∀ t ≤ υ j ω, ∀ i,
      X j t ω i = Y t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U i).upperPush ω t := by
  let A := C.inner.lower j
  let D := C.inner.upper j
  let T := scalarInteriorHorizon j
  let s := fun t ω => min (q j t ω) (compactVectorSensor A D (X j t ω))
  let r := fun t ω => min (q j t ω) (compactVectorSensor A D (Y t ω))
  let m := fun t ω => min (s t ω) (r t ω)
  let η := boundedClosedExitTime m T
  have hη (ω : Ω) : η ω = min (κ j ω) (υ j ω) := by
    change boundedClosedExitTime (fun t v => min (s t v) (r t v)) T ω =
      min (boundedClosedExitTime s T ω) (boundedClosedExitTime r T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon s r T T ω
  have hRef (ω : Ω) : η ω ≤ κ j ω := (hη ω).le.trans (min_le_left _ _)
  have hSup (ω : Ω) : η ω ≤ υ j ω := (hη ω).le.trans (min_le_right _ _)
  have hDual (ω : Ω) : υ j ω ≤ τY j ω := C.suppliedUpperClock_le_stageClock j Y ω
  have hY₀ (ω : Ω) (k : Fin (n+1)) : y ω k ∈ Ioo (E.lower j) (E.upper j) :=
    (G k).initial_mem j ω
  have hq₀ (ω : Ω) : 0 ≤ q j 0 ω :=
    (RandomInitialDualClock.stageSensor_pos_initial F j ω (hy ω) (hY₀ ω)).le
  have hqA := RandomInitialDualClock.stageSensor_adapted F j
  have hqC := RandomInitialDualClock.stageSensor_continuous F j
  have hYA : StronglyAdapted ℱ Y := fun t => by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((U i).adapted t).measurable).stronglyMeasurable
  have hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (U i).continuous_path] with ω h
    exact continuous_pi h
  have hsA : StronglyAdapted ℱ s := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqA t).prodMk ((compactVectorSensor_continuous A D).comp_stronglyMeasurable
        ((C.prefixes j).adapted t)))
  have hrA : StronglyAdapted ℱ r := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqA t).prodMk ((compactVectorSensor_continuous A D).comp_stronglyMeasurable (hYA t)))
  have hmA : StronglyAdapted ℱ m := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hsA t).prodMk (hrA t))
  have hmC : ∀ᵐ ω ∂P, Continuous (fun t => m t ω) := by
    filter_upwards [hYC] with ω hY
    exact ((hqC ω).min ((compactVectorSensor_continuous A D).comp ((C.prefixes j).continuous ω))).min
      ((hqC ω).min ((compactVectorSensor_continuous A D).comp hY))
  have hStartX (ω : Ω) : ∀ i, X j 0 ω i ∈ Icc A D := fun i => by
    simpa only [rawX,(C.prefixes j).initial] using Ioo_subset_Icc_self (C.x_inside j i)
  have hStartY : ∀ᵐ ω ∂P, ∀ i, Y 0 ω i ∈ Icc A D := by
    filter_upwards [ae_all_iff.mpr hInit] with ω h i
    rw [h i]
    exact Ioo_subset_Icc_self (C.x_inside j i)
  have hWithin : ∀ᵐ ω ∂P, ∀ t ≤ υ j ω, ∀ i, Y t ω i ∈ Icc A D := by
    filter_upwards [hYC,hStartY] with ω hc hStart
    exact compactReflectedClock_within (hqC ω) hc (hq₀ ω) hStart
  have hWall (ω : Ω) (t : ℝ≥0) (ht : t ≤ η ω) :
      RandomInitialDualClock.walls F j t ω = RandomInitialDualClock.raw F j t ω :=
    RandomInitialDualClock.walls_eq_raw F j ω ((ht.trans (hSup ω)).trans (hDual ω))
  have hLb (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, lo j i ω t ≤ Y t ω i := by
    filter_upwards [hInc,hWithin] with ω hIncω hWithinω t ht
    have ht' := ht.trans (hSup ω)
    cases h : w.lower i with
    | none =>
        simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          (C.padded j).1.le.trans ((hWithinω t ht' i).1)
    | some k =>
        simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hWall ω t ht]
          using (hIncω t ht').1 i k h
  have hUb (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, Y t ω i ≤ hi j i ω t := by
    filter_upwards [hInc,hWithin] with ω hIncω hWithinω t ht
    have ht' := ht.trans (hSup ω)
    cases h : w.upper i with
    | none =>
        simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hWithinω t ht' i).2).trans (C.padded j).2.le
    | some k =>
        simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hWall ω t ht]
          using (hIncω t ht').2 i k h
  have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).lowerPush ω).measure.restrict (Iic (η ω)),
      Y t ω i = lo j i ω t := by
    filter_upwards [hLower i] with ω hω
    have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hSup ω)) hω
    filter_upwards [he,ae_restrict_mem measurableSet_Iic] with t ht hw
    obtain ⟨k,hk,h⟩ := ht
    simpa only [lower,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,hWall ω t hw] using h
  have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U i).upperPush ω).measure.restrict (Iic (η ω)),
      Y t ω i = hi j i ω t := by
    filter_upwards [hUpper i] with ω hω
    have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hSup ω)) hω
    filter_upwards [he,ae_restrict_mem measurableSet_Iic] with t ht hw
    obtain ⟨k,hk,h⟩ := ht
    simpa only [upper,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,hWall ω t hw] using h
  have hEq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      X j t ω i = Y t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U i).upperPush ω t := by
    let S := (C.prefixEquation j i).restrictPrefix η (Eventually.of_forall hRef) (lo j i) (hi j i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let R := (U i).restrictPrefixWithSupport η ((hCover i).mono fun ω h => (hSup ω).trans h)
      (lo j i) (hi j i) (hLb i) (hUb i) (hL i) (hU i)
    exact S.path_push_unique_of_contact R hmA hmC hρ K hnoise
      (Eventually.of_forall fun ω t _ => C.outer.inside j ((C.prefixes j).domain i ω t))
      (hWithin.mono fun ω h t ht => C.inner.inside j (h t (ht.trans (hSup ω)) i))
      L hb ((hInit i).mono fun ω h => ((C.prefixes j).initial i ω).trans h.symm)
      (Eventually.of_forall fun ω t _ =>
        lower_lt_upper F w C.outer C.inner C.padded C.y_inside hy (fun k ω i => (G i).initial_mem k ω) j ω t i)
  filter_upwards [ae_all_iff.mpr hEq,hYC,hStartY] with ω hEqω hY hY₀
  have he : ∀ t ≤ min (κ j ω) (υ j ω), X j t ω = Y t ω := fun t ht =>
    funext fun i => (hEqω i t (ht.trans_eq (hη ω).symm)).1
  have hClock : κ j ω = υ j ω := le_antisymm
    (compactReflectedClock_mono_of_prefix_agreement (hqC ω) hY hY₀ le_rfl le_rfl le_rfl he)
    (compactReflectedClock_mono_of_prefix_agreement (hqC ω) ((C.prefixes j).continuous ω)
      (hStartX ω) le_rfl le_rfl le_rfl
      (fun t ht => (he t (ht.trans_eq (min_comm _ _))).symm))
  refine ⟨hClock,fun t ht i => hEqω i t ?_⟩
  rw [hη,hClock,min_self]
  exact ht

/-- Pass the prefix comparison to the actual glued reference path and
pushes at every time of the supplied closed stage. -/
theorem InteriorStageConstruction.supplied_ranked_patched_agreement_of_prefix
    (j : ℕ)
    (hAgree : ∀ᵐ ω ∂P, κ j ω = υ j ω ∧ ∀ t ≤ υ j ω, ∀ i,
      X j t ω i = Y t ω i ∧
        ((C.prefixes j).equation i).lowerPush ω t = (U i).lowerPush ω t ∧
        ((C.prefixes j).equation i).upperPush ω t = (U i).upperPush ω t) :
    ∀ᵐ ω ∂P, κ j ω = υ j ω ∧ ∀ t ≤ υ j ω, ∀ i,
      path F w x C.outer C.prefixes t ω i = Y t ω i ∧
        lowerPush F w x C.outer C.prefixes t ω i = (U i).lowerPush ω t ∧
        upperPush F w x C.outer C.prefixes t ω i = (U i).upperPush ω t := by
  filter_upwards [C.patch,hAgree] with ω hPatch h
  refine ⟨h.1,fun t ht i => ?_⟩
  obtain ⟨hx,hl,hu⟩ := hPatch j t (ht.trans_eq h.1.symm) i
  obtain ⟨he,hle,hue⟩ := h.2 t ht i
  exact ⟨hx.symm.trans he,hl.symm.trans hle,hu.symm.trans hue⟩

end RandomInitialTwoLevelCompactStage
end InterlacingDiffusions.Stochastic
