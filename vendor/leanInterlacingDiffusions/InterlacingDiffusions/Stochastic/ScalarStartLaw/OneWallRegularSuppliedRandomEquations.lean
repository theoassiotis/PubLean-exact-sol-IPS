module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomStages

/-! Reframe the actual supplied compact equations onto the continuous ranked
wall paths. The physical push and the lower driver remain the original ones. -/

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
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower
local notation "κ" => A.clock C
local notation "Y" => RandomInitialDualClock.raw F

/-- Physical interval membership on the complete closed supplied chart. -/
theorem rawX_mem_inner (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, A.rawX j t ω i ∈ Icc (C.inner.lower j) (C.inner.upper j) := by
  filter_upwards [A.rawX_ae_continuous j,A.lower_eq j,A.rawX_eq_upper_on_lower_prefix j,S.upper_live,
    S.upper_initial] with ω hXC hLower hX hLive hInit
  have hI : ∀ i, y ω i ∈ Ioo (E.lower j) (E.upper j) := fun i => (G i).initial_mem j ω
  have hActual (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
      A.rawX j t ω i ∈ insert wall I := by
    have hTime := ht.trans (A.clock_le_lower C j ω)
    rw [hX t hTime]
    exact hLive t ((WithTop.coe_le_coe.mpr hTime).trans_lt hLower.1) i
  refine regularWallCompactClock_within (RandomInitialDualClock.stageSensor_continuous F j ω) hXC
    (RandomInitialDualClock.stageSensor_pos_initial F j ω (hy ω) hI).le (fun i => ?_) ?_ ?_
  · rw [hX 0 bot_le,hInit i]
    exact C.x_mem_inner j i
  · intro t ht i hi
    rw [(C.bounds_of_physicalLower j hi).1]
    rcases mem_insert_iff.mp (hActual t ht i) with hw | hmem
    · exact hw.ge
    · exact (by simpa only [(Bool.and_eq_true_iff.mp hi).1,ite_true] using
        C.wall_side _ hmem : wall < A.rawX j t ω i).le
  · intro t ht i hi
    rw [(C.bounds_of_physicalUpper j hi).1]
    rcases mem_insert_iff.mp (hActual t ht i) with hw | hmem
    · exact hw.le
    · have hs := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hi).1)
      exact (by simpa only [hs,Bool.false_eq_true,ite_false] using
        C.wall_side _ hmem : A.rawX j t ω i < wall).le

/-- The moving lower wall, or the outer chart endpoint when the rank has no
lower neighbour. On the physical side this endpoint is the genuine wall. -/
def lowerWall (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (C.outer.lower j) w.lower

/-- The moving upper wall, or the outer chart endpoint when the rank has no
upper neighbour. On the physical side this endpoint is the genuine wall. -/
def upperWall (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (C.outer.upper j) w.upper

local notation "lo" => lowerWall (G := G) (w := w) C
local notation "hi" => upperWall (G := G) (w := w) C

omit [Fintype ι] [Nonempty ι] in
theorem rawY_mem_interiorBox (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ τY j ω) (i : Fin (n+1)) : Y j t ω i ∈ Icc (E.lower j) (E.upper j) := by
  have h := RandomInitialDualClock.walls_bounds F j ω t (hy ω) (fun k => (G k).initial_mem j ω) i
  rw [RandomInitialDualClock.walls_eq_raw F j ω ht] at h
  exact h

theorem lowerWall_bound (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, lo j i ω t ≤ A.rawX j t ω i := by
  filter_upwards [A.rawX_mem_inner C hy j,A.rawX_eq_upper_on_lower_prefix j,A.lower_eq j,S.ranked_incidence]
    with ω hBox hX hY hRank t ht
  have hTime := ht.trans (A.clock_le_lower C j ω)
  cases hw : w.lower i with
  | none =>
    rw [lowerWall,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    exact (C.inner_outer_bounds j).1.trans (hBox t ht i).1
  | some k =>
    rw [lowerWall,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
      RandomInitialDualClock.walls_eq_raw F j ω hTime,← hY.2 t hTime,hX t hTime]
    exact (hRank t ((WithTop.coe_le_coe.mpr hTime).trans_lt hY.1)).1 i k hw

theorem upperWall_bound (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, A.rawX j t ω i ≤ hi j i ω t := by
  filter_upwards [A.rawX_mem_inner C hy j,A.rawX_eq_upper_on_lower_prefix j,A.lower_eq j,S.ranked_incidence]
    with ω hBox hX hY hRank t ht
  have hTime := ht.trans (A.clock_le_lower C j ω)
  cases hw : w.upper i with
  | none =>
    rw [upperWall,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    exact (hBox t ht i).2.trans (C.inner_outer_bounds j).2
  | some k =>
    rw [upperWall,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
      RandomInitialDualClock.walls_eq_raw F j ω hTime,← hY.2 t hTime,hX t hTime]
    exact (hRank t ((WithTop.coe_le_coe.mpr hTime).trans_lt hY.1)).2 i k hw

theorem lowerWall_support (j : ℕ) (i : ι) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂((A.prefixes j).equation i).lowerPush ω |>.measure.restrict (Iic (κ j ω)),
      A.rawX j t ω i = lo j i ω t := by
  filter_upwards [(A.prefixes j).lower_support i,A.rawX_eq_upper_on_lower_prefix j,A.lower_eq j]
    with ω hSupport hX hY
  have hSub : Iic (κ j ω) ⊆ Iic (τY j ω) := Iic_subset_Iic.mpr (A.clock_le_lower C j ω)
  filter_upwards [ae_mono (Measure.restrict_mono hSub le_rfl) hSupport,
    ae_restrict_mem (μ := ((A.prefixes j).equation i).lowerPush ω |>.measure)
      (measurableSet_Iic (a := κ j ω))] with t h ht
  have hTime := ht.trans (A.clock_le_lower C j ω)
  rw [hX t hTime]
  rcases h with ⟨hSide,he⟩ | ⟨k,hk,he⟩
  · have hNone : w.lower i = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hSide).2
    rw [lowerWall,InterlacingWallIndices.wall,hNone,ContinuousMap.const_apply,(C.bounds_of_physicalLower j hSide).2]
    exact he
  · rw [lowerWall,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,
      RandomInitialDualClock.walls_eq_raw F j ω hTime,← hY.2 t hTime]
    exact he

theorem upperWall_support (j : ℕ) (i : ι) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂((A.prefixes j).equation i).upperPush ω |>.measure.restrict (Iic (κ j ω)),
      A.rawX j t ω i = hi j i ω t := by
  filter_upwards [(A.prefixes j).upper_support i,A.rawX_eq_upper_on_lower_prefix j,A.lower_eq j]
    with ω hSupport hX hY
  have hSub : Iic (κ j ω) ⊆ Iic (τY j ω) := Iic_subset_Iic.mpr (A.clock_le_lower C j ω)
  filter_upwards [ae_mono (Measure.restrict_mono hSub le_rfl) hSupport,
    ae_restrict_mem (μ := ((A.prefixes j).equation i).upperPush ω |>.measure)
      (measurableSet_Iic (a := κ j ω))] with t h ht
  have hTime := ht.trans (A.clock_le_lower C j ω)
  rw [hX t hTime]
  rcases h with ⟨hSide,he⟩ | ⟨k,hk,he⟩
  · have hNone : w.upper i = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hSide).2
    rw [upperWall,InterlacingWallIndices.wall,hNone,ContinuousMap.const_apply,(C.bounds_of_physicalUpper j hSide).2]
    exact he
  · rw [upperWall,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply,
      RandomInitialDualClock.walls_eq_raw F j ω hTime,← hY.2 t hTime]
    exact he

/-- The genuine compact prefix equation with its actual original pushes,
placed between the bounded ranked walls of the chart. -/
def equation (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (i : ι) :
    ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (κ j) :=
  ((A.prefixes j).equation i).restrictPrefixWithSupport (κ j)
    (Eventually.of_forall fun ω => A.clock_le_lower C j ω)
    (lo j i) (hi j i) (lowerWall_bound A C hy j i) (upperWall_bound A C hy j i)
    (lowerWall_support A C j i) (upperWall_support A C j i)

theorem equation_path (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (i : ι) :
    (A.equation C hy j i).path = fun t ω => A.rawX j t ω i := rfl

/-- Boundary contacts used for the block cancellation are exactly ranked
lower coordinates or the genuine physical endpoint. -/
theorem contacts_are_ranked_or_physical
    (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      (A.rawX j t ω i = lo j i ω t →
        (∃ k, A.rawX j t ω i = Y j t ω k) ∨ A.rawX j t ω i = wall) ∧
      (A.rawX j t ω i = hi j i ω t →
        (∃ k, A.rawX j t ω i = Y j t ω k) ∨ A.rawX j t ω i = wall) := by
  filter_upwards [A.rawX_mem_inner C hy j] with ω hBox t ht i
  have hY := RandomInitialDualClock.walls_eq_raw F j ω (ht.trans (A.clock_le_lower C j ω))
  have hX := hBox t ht i
  constructor
  · intro he
    cases h : w.lower i with
    | none =>
      rw [lowerWall,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
      by_cases hs : isLower = true
      · exact Or.inr (by simpa [ScalarOneWallExhaustion.lower,hs] using he)
      · exact (((C.lower_pad j (Bool.eq_false_of_ne_true hs)).trans_le hX.1).ne he.symm).elim
    | some k =>
      exact Or.inl ⟨k,by simpa only [lowerWall,InterlacingWallIndices.wall,h,
        RandomInitialDualClock.wallPath_apply,hY] using he⟩
  · intro he
    cases h : w.upper i with
    | none =>
      rw [upperWall,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
      by_cases hs : isLower = true
      · exact ((hX.2.trans_lt (C.upper_pad j hs)).ne he).elim
      · exact Or.inr (by simpa [ScalarOneWallExhaustion.upper,Bool.eq_false_of_ne_true hs] using he)
    | some k =>
      exact Or.inl ⟨k,by simpa only [upperWall,InterlacingWallIndices.wall,h,
        RandomInitialDualClock.wallPath_apply,hY] using he⟩

/-- Joint compact stage in block-row order. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (A.rawX j t ω) (Y j t ω)

/-- Test on the actual joint stage with the deterministic time capped by
the artificial compact clock. -/
def cutoffTest (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ)
    (t : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min t (κ j ω)) (A.rawState j (min t (κ j ω)) ω)

theorem rawState_eq_supplied (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, A.rawState j t ω = Sum.elim (S.upper t ω) (S.lower t ω) := by
  filter_upwards [A.rawX_eq_upper_on_lower_prefix j,A.lower_eq j] with ω hX hY t ht
  have hTime := ht.trans (A.clock_le_lower C j ω)
  rw [rawState,hX t hTime,hY.2 t hTime]

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
