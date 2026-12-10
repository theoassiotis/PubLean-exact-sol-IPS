module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialConstruction
public import InterlacingDiffusions.Stochastic.ActualTwoLevelChartStops

/-! Actual one-regular reflected stages localized to a fixed physical
interior chart. At these earlier clocks every contact is a genuine ranked
contact, and both regulators and both Brownian rows remain unchanged. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Compact joint equations stopped strictly before the actual killing
time and inside one fixed physical interior interval. The original
stage clocks are retained to identify the capped chart exit literally. -/
structure TwoLevelInteriorChartPrefixData
    {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m)
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ))
    (pL pU : ℝ≥0 → Ω → ι → ℝ)
    (κ : ℕ → Ω → ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (l u : ℝ) (T : ℝ≥0) where
  clock : ℕ → Ω → ℝ≥0
  clock_isStoppingTime : ∀ j, IsStoppingTime ℱ (fun ω => (clock j ω : WithTop ℝ≥0))
  clock_le : ∀ j ω, clock j ω ≤ κ j ω ∧ clock j ω ≤ T
  clock_live : ∀ᵐ ω ∂P, ∀ j, (clock j ω : WithTop ℝ≥0) < τ ω
  stage_eventually_ge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
    ∀ᶠ j in atTop, t ≤ κ j ω
  clock_eventually_pos : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, 0 < clock j ω
  clock_eq_min_of_readout : ∀ᵐ ω ∂P, ∀ p : C(ℝ≥0,(ι → ℝ) × (Fin (n+1) → ℝ)),
    (∀ t ≤ T, p t = Z t ω) → ∀ j,
      clock j ω = min (κ j ω) (continuousChartExit (jointIntervalChartSensor l u) T p)
  lowerWall : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  upperWall : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  upperEquation : ∀ j i, ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ
    (hBa (.inl i)) (hind (.inl i)) (fun z => Real.sqrt (2*a z)) b (lowerWall j i) (upperWall j i) (clock j)
  lowerEquation : ∀ j k, UnreflectedPrefixEquation P (B (.inr k)) (hB (.inr k)) ℱ
    (hBa (.inr k)) (hind (.inr k)) (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) (clock j)
  lowerPush_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (upperEquation j i).lowerPush ω t)
  upperPush_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (upperEquation j i).upperPush ω t)
  upper_eq : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (upperEquation j i).path t ω = (Z t ω).1 i ∧
      (upperEquation j i).lowerPush ω t = pL t ω i ∧
      (upperEquation j i).upperPush ω t = pU t ω i
  lower_eq : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ k, (lowerEquation j k).path t ω = (Z t ω).2 k
  range : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω →
    (∀ i, (Z t ω).1 i ∈ Icc l u) ∧ (∀ k, (Z t ω).2 k ∈ Icc l u)
  lower_strict : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → StrictMono (Z t ω).2
  incidence : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω →
    (∀ i k, w.lower i = some k → (Z t ω).2 k ≤ (Z t ω).1 i) ∧
      (∀ i k, w.upper i = some k → (Z t ω).1 i ≤ (Z t ω).2 k)
  lower_contact : ∀ᵐ ω ∂P, ∀ j i,
    ∀ᵐ t ∂((upperEquation j i).lowerPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, w.lower i = some k ∧ (Z t ω).1 i = (Z t ω).2 k
  upper_contact : ∀ᵐ ω ∂P, ∀ j i,
    ∀ᵐ t ∂((upperEquation j i).upperPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, w.upper i = some k ∧ (Z t ω).1 i = (Z t ω).2 k

namespace TwoLevelInteriorChartPrefixData

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)} {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0} {l u : ℝ} {T : ℝ≥0}
  (C : TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z pL pU κ τ l u T)

/-- The prefix clocks eventually equal the same canonical chart exit
whenever that exit occurs before the actual killing time. -/
theorem clock_eventually_eq_exit_of_readout :
    ∀ᵐ ω ∂P, ∀ p : C(ℝ≥0,(ι → ℝ) × (Fin (n+1) → ℝ)),
      (∀ t ≤ T, p t = Z t ω) →
      ((continuousChartExit (jointIntervalChartSensor l u) T p : ℝ≥0) : WithTop ℝ≥0) < τ ω →
      ∀ᶠ j in atTop, C.clock j ω = continuousChartExit (jointIntervalChartSensor l u) T p := by
  filter_upwards [C.stage_eventually_ge,C.clock_eq_min_of_readout] with ω hstage hclock p hp hτ
  filter_upwards [hstage _ hτ] with j hj
  rw [hclock p hp j,min_eq_right hj]

end TwoLevelInteriorChartPrefixData

namespace OneWallRegularTwoLevelStage.RandomInitialStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  {G : ∀ k, RandomInitialInteriorFamily P (B (.inr k)) (hB (.inr k)) ℱ (hBa (.inr k)) (hind (.inr k))
    a (fun z => deriv a z-b z) E (fun ω => y ω k)}
  {w : InterlacingWallIndices ι (Fin (n+1))}
  (C : RandomInitialStageConstruction (isLower := isLower) (wall := wall) (x := x) G w)

set_option quotPrecheck false

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => randomClock F w C.charts C.prefixes
local notation "τ" => randomLifetime F w C.charts C.prefixes
local notation "X" => randomPath F w C.charts C.prefixes
local notation "Y" => RandomInitialDualClock.path G
local notation "Z" => (fun t ω => (X t ω,Y t ω))
local notation "Lp" => randomLowerPush F w C.charts C.prefixes
local notation "Up" => randomUpperPush F w C.charts C.prefixes
local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)

/-- The one-regular construction gives its original predeath
equations before the first exit of any fixed strictly interior chart
containing the initial pair. The actual fixed reflecting wall is
outside this chart, so only original moving contacts can occur. -/
theorem exists_interiorChartPrefixData
    (D : ScalarRegularEndpointLimits a b I wall) (hy : ∀ ω, StrictMono (y ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {l u : ℝ} (hI : Icc l u ⊆ I) (hX0 : ∀ i, x i ∈ Ioo l u) (hY0 : ∀ ω k, y ω k ∈ Ioo l u)
    {T : ℝ≥0} (hT : 0 < T) :
    Nonempty (TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z Lp Up κ τ l u T) := by
  let raw (j : ℕ) (t : ℝ≥0) (ω : Ω) : Pair :=
    (randomRawX F w C.charts C.prefixes j t ω,RandomInitialDualClock.raw F j t ω)
  have hRawA (j : ℕ) : StronglyAdapted ℱ (raw j) := fun t =>
    ((C.prefixes j).adapted t).prodMk (RandomInitialDualClock.raw_adapted F j t)
  have hRawC (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω) :=
    Eventually.of_forall fun ω => ((C.prefixes j).continuous ω).prodMk
      (RandomInitialDualClock.raw_continuous F j ω)
  have hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω := by
    filter_upwards [C.patch,C.lower_eq_prefix] with ω hx hy' j t ht
    exact Prod.ext (funext fun i => (hx j t ht i).1) (hy' j t ht).symm
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  obtain ⟨ρ,hStop,hCut,hTrace,hRead,hPos⟩ := exists_actualChartStops_of_observationPrefixes P ℱ
    hNull Z raw hRawA hRawC κ (randomClock_isStoppingTime F w C.charts C.prefixes) hEq (0 : Pair) sensor T
  have hInit (ω : Ω) : 0 < sensor (Z 0 ω) := by
    change 0 < sensor (X 0 ω,Y 0 ω)
    rw [randomPath_initial F w C.charts C.prefixes ω,RandomInitialDualClock.path_initial G ω]
    exact (jointIntervalChartSensor_pos_iff l u (x,y ω)).mpr ⟨hX0,hY0 ω⟩
  have hRange : ∀ᵐ ω ∂P, ∀ j t, t ≤ ρ j ω →
      (∀ i, (Z t ω).1 i ∈ Icc l u) ∧ (∀ k, (Z t ω).2 k ∈ Icc l u) := by
    filter_upwards [hTrace] with ω he j t ht
    exact (jointIntervalChartSensor_nonneg_iff l u (Z t ω)).mp (he (hInit ω).le j t ht)
  have hLive : ∀ᵐ ω ∂P, ∀ j, (ρ j ω : WithTop ℝ≥0) < τ ω := by
    filter_upwards [ae_all_iff.mpr (C.clock_lt_lifetime hy)] with ω h j
    exact (WithTop.coe_le_coe.mpr (hCut j ω).1).trans_lt (h j)
  let M (j : ℕ) := C.upperEquation hy j
  have hWallEq (j : ℕ) : ∀ᵐ ω ∂P, ρ j ω ≤ κ j ω := Eventually.of_forall fun ω => (hCut j ω).1
  let upper (j : ℕ) (i : ι) := (M j).equation i |>.restrictPrefix (ρ j) (hWallEq j)
    ((M j).lower i) ((M j).upper i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let lower (j : ℕ) (i : Fin (n+1)) := (C.lowerEquation j i).scalarRestrict (ρ j) (hWallEq j)
  have hAdapt (j : ℕ) (i : ι) :
      StronglyAdapted ℱ (fun t ω => (upper j i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (upper j i).upperPush ω t) := by
    have hYa (k : Fin (n+1)) : Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j k ω t) :=
      fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
    exact (C.prefixes j).individual_regulators_adapted
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) i
  refine ⟨{
    clock := ρ
    clock_isStoppingTime := hStop
    clock_le := hCut
    clock_live := hLive
    stage_eventually_ge := ?_
    clock_eventually_pos := ?_
    clock_eq_min_of_readout := hRead
    lowerWall := fun j => (M j).lower
    upperWall := fun j => (M j).upper
    lowerEquation := lower
    upperEquation := upper
    lowerPush_adapted := fun j i => (hAdapt j i).1
    upperPush_adapted := fun j i => (hAdapt j i).2
    upper_eq := ?_
    lower_eq := ?_
    range := hRange
    lower_strict := ?_
    incidence := ?_
    lower_contact := ?_
    upper_contact := ?_
  }⟩
  · filter_upwards [C.clock_mono] with ω hmono t ht
    obtain ⟨j,hj⟩ := (lt_randomLifetime_iff F w C.charts C.prefixes ω t).mp ht
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hj.le.trans (hmono hk)
  · filter_upwards [hPos,C.lifetime_eq,C.clock_mono] with ω hp he hmono
    have hτ : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      rw [he,WithTop.coe_zero]
      exact RandomInitialDualClock.lifetime_pos G hy ω
    obtain ⟨j,hj⟩ := (lt_randomLifetime_iff F w C.charts C.prefixes ω 0).mp hτ
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hp (hInit ω) hT k (hj.trans_le (hmono hk))
  · filter_upwards [C.patch] with ω hp j t ht i
    exact hp j t (ht.trans (hCut j ω).1) i
  · filter_upwards [ae_all_iff.mpr C.lowerEquation_path] with ω he j t ht i
    exact he j t (ht.trans (hCut j ω).1) i
  · filter_upwards [hLive,C.lifetime_eq,RandomInitialDualClock.path_live_properties G hy]
      with ω hl he hp j t ht
    exact (hp t ((WithTop.coe_le_coe.mpr ht).trans_lt ((hl j).trans_eq he))).1
  · filter_upwards [hLive,C.upper_live_and_incidence] with ω hl hi j t ht
    exact (hi t ((WithTop.coe_le_coe.mpr ht).trans_lt (hl j))).2
  · filter_upwards [hRange,ae_all_iff.mpr fun j => ae_all_iff.mpr (C.upperEquation hy j).lower_support]
      with ω hr hs j i
    have hset : Iic (ρ j ω) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (hCut j ω).1
    have h := ae_restrict_of_ae_restrict_of_subset hset (hs j i)
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t he ht
    rcases he with ⟨_,he⟩ | hk
    · exact (D.endpoint_outside (he ▸ hI ((hr j t ht).1 i))).elim
    · exact hk
  · filter_upwards [hRange,ae_all_iff.mpr fun j => ae_all_iff.mpr (C.upperEquation hy j).upper_support]
      with ω hr hs j i
    have hset : Iic (ρ j ω) ⊆ Iic (κ j ω) := Iic_subset_Iic.mpr (hCut j ω).1
    have h := ae_restrict_of_ae_restrict_of_subset hset (hs j i)
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t he ht
    rcases he with ⟨_,he⟩ | hk
    · exact (D.endpoint_outside (he ▸ hI ((hr j t ht).1 i))).elim
    · exact hk

end OneWallRegularTwoLevelStage.RandomInitialStageConstruction
end InterlacingDiffusions.Stochastic
