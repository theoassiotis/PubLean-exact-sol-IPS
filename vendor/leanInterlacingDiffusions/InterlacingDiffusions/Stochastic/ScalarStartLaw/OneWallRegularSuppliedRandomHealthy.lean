module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomEquations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageHealthy

/-! Positive fixed-time interiority for the actual supplied regular SDER.
The proof uses the original upper and dual drivers on the original basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall c : ℝ} {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "qY" => RandomInitialDualClock.stageSensor F
local notation "maskL" => physicalLower w isLower
local notation "maskU" => physicalUpper w isLower
local notation "κ" => A.clock C
local notation "Yraw" => RandomInitialDualClock.raw F

local notation "loW" => lowerWall (G := G) (w := w) C
local notation "hiW" => upperWall (G := G) (w := w) C

omit [Fintype ι] [Nonempty ι] in
/-- All ranked chart walls are strictly separated. -/
theorem lowerWall_lt_upperWall (hy : ∀ ω, StrictMono (y ω))
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) : loW j i ω t < hiW j i ω t := by
  have hI := fun k => (G k).initial_mem j ω
  have hInner (k : Fin (n+1)) := C.dual_mem_inner j
    (RandomInitialDualClock.walls_bounds F j ω t (hy ω) hI k)
  have hPad := C.inner_outer_bounds j
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lowerWall,upperWall,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply]
      using C.outer.lower_lt_upper j
  · rename_i k
    simpa only [lowerWall,upperWall,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using hPad.1.trans_lt (hInner k).1
  · rename_i k
    simpa only [lowerWall,upperWall,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (hInner k).2.trans_le hPad.2
  · rename_i k k'
    simpa only [lowerWall,upperWall,InterlacingWallIndices.wall,hl,hu,RandomInitialDualClock.wallPath_apply]
      using RandomInitialDualClock.walls_strictMono F j ω t (hy ω) hI (w.ordered i k k' hl hu)

set_option maxHeartbeats 1400000 in
/-- A positive surviving fixed time is in the strict physical interior,
even when the supplied initial upper state is at the regular wall. -/
theorem fixedTime_rawX_interior_of_bcPlus (hy : ∀ ω, StrictMono (y ω))
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, t < κ j ω → ∀ i, A.rawX j t ω i ∈ I := by
  have hEnd := C.inner.physical_wall j
  have hDOM : Icc (C.inner.lower j) (C.inner.upper j) \
      {if isLower then C.inner.lower j else C.inner.upper j} ⊆ I := by
    rw [hEnd]
    exact C.inner.chart_subset j
  have hq₀ : ∀ ω, 0 ≤ qY j 0 ω := fun ω =>
    (RandomInitialDualClock.stageSensor_pos_initial F j ω (hy ω) (fun i => (G i).initial_mem j ω)).le
  have hL (i : ι) (h : maskL i = true) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, loW j i ω s = C.inner.lower j := by
    have hr : w.lower i = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).2
    exact Eventually.of_forall fun ω s _ => by
      rw [lowerWall,InterlacingWallIndices.wall,hr,ContinuousMap.const_apply,
        (C.bounds_of_physicalLower j h).1,(C.bounds_of_physicalLower j h).2]
  have hU (i : ι) (h : maskU i = true) :
      ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, hiW j i ω s = C.inner.upper j := by
    have hr : w.upper i = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).2
    exact Eventually.of_forall fun ω s _ => by
      rw [upperWall,InterlacingWallIndices.wall,hr,ContinuousMap.const_apply,
        (C.bounds_of_physicalUpper j h).1,(C.bounds_of_physicalUpper j h).2]
  have hStart : ∀ᵐ ω ∂P, ∀ i, (A.equation C hy j i).path 0 ω ∈
      Icc (C.inner.lower j) (C.inner.upper j) := by
    filter_upwards [A.rawX_eq_upper_on_lower_prefix j,S.upper_initial] with ω hX hInit i
    simp only [equation_path]
    rw [hX 0 bot_le,hInit i]
    exact C.x_mem_inner j i
  have h := regularWallCompactClock_ae_interior_at_fixedTime_of_bcPlus
    (pL := fun i => physicalLower w isLower i) (pU := fun i => physicalUpper w isLower i)
    (q := qY j) (T := scalarInteriorHorizon j)
    (A.equation C hy j) R isLower (C.inner.lower_lt_upper j) (hEnd.symm ▸ D) hDOM
    (Eventually.of_forall (RandomInitialDualClock.stageSensor_continuous F j))
    (Eventually.of_forall hq₀) hStart
    (fun _ => Eventually.of_forall fun _ => le_rfl) hL hU ht
    (Eventually.of_forall fun ω _ i => lowerWall_lt_upperWall C hy j ω t i)
  filter_upwards [h] with ω hw hTime i
  have hI : A.rawX j t ω i ∈ Ioo (C.inner.lower j) (C.inner.upper j) := hw.2 hTime i
  apply C.inner.chart_subset j
  refine ⟨Ioo_subset_Icc_self hI,?_⟩
  by_cases hs : isLower = true
  · exact fun he => hI.1.ne (by simpa only [ScalarOneWallExhaustion.lower,hs,ite_true] using
      (mem_singleton_iff.mp he).symm)
  · have hs' := Bool.eq_false_of_ne_true hs
    exact fun he => hI.2.ne (by simpa only [ScalarOneWallExhaustion.upper,hs',Bool.false_eq_true,ite_false]
      using mem_singleton_iff.mp he)

set_option maxHeartbeats 950000 in
/-- The actual regular upper coordinate and a specified independently
driven interior dual wall are strictly separated at any positive fixed
time through the closed joint chart cutoff. -/
theorem fixedTime_raw_strict_movingWalls_of_bcPlus
    (hy : ∀ ω, StrictMono (y ω))
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → A.rawState j t ω (.inr k) < A.rawState j t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → A.rawState j t ω (.inl i) < A.rawState j t ω (.inr k)) := by
  let lo := loW j
  let hi := hiW j
  let X i := A.equation C hy j i
  let κY := τY j
  let rawY := Yraw j
  let Y k := RandomInitialDualClock.equations F j k
  let l := C.inner.lower j
  let u := C.inner.upper j
  have hlu : l < u := C.inner.lower_lt_upper j
  have hDom : Icc l u \ {if isLower then l else u} ⊆ I := by
    rw [show (if isLower then l else u) = wall from C.inner.physical_wall j]
    exact C.inner.chart_subset j
  have D' : ScalarRegularEndpointLimits a b I (if isLower then l else u) :=
    (C.inner.physical_wall j).symm ▸ D
  have hX (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (X i).path s ω ∈ Icc l u :=
    (A.rawX_mem_inner C hy j).mono fun _ h s hs => h s hs i
  have hY (k : Fin (n+1)) (ω : Ω) (s : ℝ≥0) (hs : s ≤ κY ω) :
      (Y k).path s ω ∈ Icc (E.lower j) (E.upper j) := by
    rw [show (Y k).path = _ from RandomInitialDualClock.equations_path F j k]
    exact rawY_mem_interiorBox hy j ω s hs k
  let Ly (k : Fin (n+1)) := compactScalarOneWall (Ω := Ω) true (E.lower j) (E.upper j)
  let Uy (k : Fin (n+1)) := compactScalarOneWall (Ω := Ω) false (E.lower j) (E.upper j)
  let Y' k := (Y k).toTwoWall (Ly k) (Uy k)
    (Eventually.of_forall fun ω s hs => (hY k ω s hs).1)
    (Eventually.of_forall fun ω s hs => (hY k ω s hs).2)
  have hY' (k : Fin (n+1)) (s : ℝ≥0) (ω : Ω) : (Y' k).path s ω = rawY s ω k :=
    congrFun (congrFun (RandomInitialDualClock.equations_path F j k) s) ω
  have hSep (ω : Ω) (i : ι) : lo i ω t < hi i ω t :=
    lowerWall_lt_upperWall C hy j ω t i
  have hL (i : ι) (k : Fin (n+1)) (hik : w.lower i = some k) :
      ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κY ω → lo i ω s = (Y' k).path s ω := by
    apply Eventually.of_forall
    intro ω s _ hs
    simp only [lo,lowerWall,InterlacingWallIndices.wall,hik,RandomInitialDualClock.wallPath_apply,hY']
    exact congrFun (RandomInitialDualClock.walls_eq_raw F j ω hs) k
  have hU (i : ι) (k : Fin (n+1)) (hik : w.upper i = some k) :
      ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κY ω → hi i ω s = (Y' k).path s ω := by
    apply Eventually.of_forall
    intro ω s _ hs
    simp only [hi,upperWall,InterlacingWallIndices.wall,hik,RandomInitialDualClock.wallPath_apply,hY']
    exact congrFun (RandomInitialDualClock.walls_eq_raw F j ω hs) k
  have hAtom (i : ι) (k : Fin (n+1)) :=
    (X i).fixedTime_reflectedWallContact_null_of_bcPlus (Y' k) (hInd i k) R isLower hlu D' hDom
      ((E.lower_initial j).trans (E.upper_initial j))
      (fun _ h => Ioo_subset_Icc_self (C.dual_mem_inner j h)) (R.dual.drift.mono (E.inside j)) (hX i) ht
  have hLo (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.lower i = some k → A.rawState j t ω (.inr k) < A.rawState j t ω (.inl i) := by
    by_cases hik : w.lower i = some k
    · have hWall := hL i k hik
      have hNull := (hAtom i k).1 hWall
      have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ j ω ∧ t ≤ κY ω ∧ lo i ω t < hi i ω t ∧
          (X i).path t ω = (Y' k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE,hWall,(X i).lower_bound] with ω hω hW hB hτ _
      have hτY := hτ.trans (A.clock_le_lower C j ω)
      have hEq := hW t hτ hτY
      have ht' : (Y' k).path t ω < (X i).path t ω :=
        lt_of_le_of_ne (hEq ▸ hB t hτ) (fun he => hω ⟨hτ,hτY,hSep ω i,he.symm⟩)
      simpa only [rawState,Sum.elim_inr,Sum.elim_inl,X,equation_path,hY'] using ht'
    · exact Eventually.of_forall fun _ _ h => (hik h).elim
  have hHi (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.upper i = some k → A.rawState j t ω (.inl i) < A.rawState j t ω (.inr k) := by
    by_cases hik : w.upper i = some k
    · have hWall := hU i k hik
      have hNull := (hAtom i k).2 hWall
      have hAE : ∀ᵐ ω ∂P, ¬(t ≤ κ j ω ∧ t ≤ κY ω ∧ lo i ω t < hi i ω t ∧
          (X i).path t ω = (Y' k).path t ω) := ae_iff.mpr (by simpa only [not_not] using hNull)
      filter_upwards [hAE,hWall,(X i).upper_bound] with ω hω hW hB hτ _
      have hτY := hτ.trans (A.clock_le_lower C j ω)
      have hEq := hW t hτ hτY
      have ht' : (X i).path t ω < (Y' k).path t ω :=
        lt_of_le_of_ne (hEq ▸ hB t hτ) (fun he => hω ⟨hτ,hτY,hSep ω i,he⟩)
      simpa only [rawState,Sum.elim_inr,Sum.elim_inl,X,equation_path,hY'] using ht'
    · exact Eventually.of_forall fun _ _ h => (hik h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hLo i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hHi i)] with ω hl hu hτ
  exact ⟨fun i k => hl i k hτ,fun i k => hu i k hτ⟩

include A C in
/-- Fixed-time interiority and strict ranked incidence on genuine
survivors. This is an almost-sure claim for each positive observation. -/
theorem fixedTime_live_state_healthy_of_bcPlus (hy : ∀ ω, StrictMono (y ω))
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hInd : ∀ i k, IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < S.lifetime ω →
      (∀ i, S.upper t ω i ∈ I) ∧ (∀ k, S.lower t ω k ∈ I) ∧ StrictMono (S.lower t ω) ∧
      (∀ i k, w.lower i = some k → S.lower t ω k < S.upper t ω i) ∧
      (∀ i k, w.upper i = some k → S.upper t ω i < S.lower t ω k) := by
  filter_upwards [A.clock_eventually_covers C hy,
    ae_all_iff.mpr (A.rawState_eq_supplied C),S.lower_live,
    ae_all_iff.mpr fun j => A.fixedTime_rawX_interior_of_bcPlus C hy R D j ht,
    ae_all_iff.mpr fun j => A.fixedTime_raw_strict_movingWalls_of_bcPlus C hy R D hInd j ht]
    with ω hCov hEq hLow hI hRank hT
  obtain ⟨j,hj⟩ := (hCov t hT).exists
  have hU (i : ι) : A.rawX j t ω i = S.upper t ω i := congrFun (hEq j t hj.le) (.inl i)
  have hSep := hRank j hj.le
  rw [hEq j t hj.le] at hSep
  exact ⟨fun i => hU i ▸ hI j hj i,(hLow t hT).1,(hLow t hT).2.1,hSep⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
