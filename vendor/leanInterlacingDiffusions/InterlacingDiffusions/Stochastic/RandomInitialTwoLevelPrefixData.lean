module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedSolution

/-! Common original-coefficient prefixes of the actual nonregular
two-level construction. The equations use the same Brownian drivers
as the global patch and recover the two actual individual regulators. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The pre-killing compact equations on the original joint filtration.
The same closed clock governs both physical rows and both regulators. -/
structure TwoLevelInteriorPrefixData {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (YB : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hYB : ∀ i, IsBrownianReal (YB i) P)
    (hYBa : ∀ i, StronglyAdapted ℱ (YB i))
    (hindY : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ))
    (pL pU : ℝ≥0 → Ω → ι → ℝ) (τ : Ω → WithTop ℝ≥0) where
  chart : ScalarInteriorExhaustion I c
  clock : ℕ → Ω → ℝ≥0
  clock_isStoppingTime : ∀ j, IsStoppingTime ℱ (fun ω => (clock j ω : WithTop ℝ≥0))
  clock_le_horizon : ∀ j ω, clock j ω ≤ scalarInteriorHorizon j
  clock_pos : ∀ j ω, 0 < clock j ω
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock j ω)
  clock_lt_lifetime : ∀ᵐ ω ∂P, ∀ j, (clock j ω : WithTop ℝ≥0) < τ ω
  clock_covers : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < τ ω ↔ ∃ j, t < clock j ω
  lowerWall : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  upperWall : ℕ → ι → Ω → C(ℝ≥0,ℝ)
  upperEquation : ∀ j i, ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
    (fun x => Real.sqrt (2*a x)) b (lowerWall j i) (upperWall j i) (clock j)
  upper_lowerPush_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (upperEquation j i).lowerPush ω t)
  upper_upperPush_adapted : ∀ j i, StronglyAdapted ℱ (fun t ω => (upperEquation j i).upperPush ω t)
  lowerEquation : ∀ j i, UnreflectedPrefixEquation P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    (fun x => Real.sqrt (2*a x)) (fun x => deriv a x-b x) (clock j)
  upper_eq : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (upperEquation j i).path t ω = (Z t ω).1 i ∧
      (upperEquation j i).lowerPush ω t = pL t ω i ∧
      (upperEquation j i).upperPush ω t = pU t ω i
  lower_eq : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (lowerEquation j i).path t ω = (Z t ω).2 i
  upper_range : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (Z t ω).1 i ∈ Icc (chart.lower j) (chart.upper j)
  lower_range : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → ∀ i,
    (Z t ω).2 i ∈ Icc (chart.lower j) (chart.upper j)
  lower_strict : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω → StrictMono (Z t ω).2
  incidence : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock j ω →
    (∀ i k, w.lower i = some k → (Z t ω).2 k ≤ (Z t ω).1 i) ∧
      (∀ i k, w.upper i = some k → (Z t ω).1 i ≤ (Z t ω).2 k)
  contact_lower : ∀ᵐ ω ∂P, ∀ j i,
    ∀ᵐ t ∂((upperEquation j i).lowerPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, w.lower i = some k ∧ (Z t ω).1 i = (Z t ω).2 k
  contact_upper : ∀ᵐ ω ∂P, ∀ j i,
    ∀ᵐ t ∂((upperEquation j i).upperPush ω).measure.restrict (Iic (clock j ω)),
      ∃ k, w.upper i = some k ∧ (Z t ω).1 i = (Z t ω).2 k

namespace RandomInitialTwoLevelCompactStage.InteriorStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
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
local notation "Y" => RandomInitialDualClock.path G
local notation "S" => C.prefixes
local notation "κ" => clock F w x C.outer C.inner S
local notation "τ" => lifetime F w x C.outer C.inner S
local notation "X" => path F w x C.outer S
local notation "L" => lowerPush F w x C.outer S
local notation "U" => upperPush F w x C.outer S

private theorem clock_le_lower_coordinate (j : ℕ) (i : Fin (n+1)) (ω : Ω) :
    κ j ω ≤ RandomInitialDualClock.coordinateClock F j i ω :=
  (clock_le_wall F w x C.outer C.inner S j ω).trans
    (RandomInitialDualClock.stageClock_le_coordinate F j i ω)

private theorem prefixPushes_adapted (j : ℕ) (i : ι) :
    StronglyAdapted ℱ (fun t ω => (C.prefixEquation j i).lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => (C.prefixEquation j i).upperPush ω t) := by
  have hYa (k : Fin (n+1)) :
      Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j k ω t) :=
    fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
  exact (S j).individual_regulators_adapted
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) i

/-- Expose the exact common chart equations already used in the killed
determinant identification, before the finite-horizon Doob tilt. -/
def toInteriorPrefixData (hy : ∀ ω, StrictMono (y ω)) :
    TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w
      (fun t ω => (X t ω,Y t ω)) L U τ where
  chart := C.inner
  clock := κ
  clock_isStoppingTime j := boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (sensor_adapted F w x C.outer C.inner S j) (sensor_continuous F w x C.outer C.inner S j)
    (scalarInteriorHorizon j)
  clock_le_horizon j ω := boundedClosedExitTime_le _ _ ω
  clock_pos j ω := by
    unfold clock
    apply boundedClosedExitTime_pos_of_positive_initial _ _ _
      (sensor_continuous F w x C.outer C.inner S j ω) _ (scalarInteriorHorizon_pos j)
    exact lt_min (RandomInitialDualClock.stageSensor_pos_initial F j ω (hy ω)
      (fun i => (G i).initial_mem j ω)) (compactVectorSensor_pos_iff.mpr fun i => by
        change ((S j).equation i).path 0 ω ∈ _
        rw [(S j).initial]
        exact C.x_inside j i)
  clock_mono := C.clock_mono
  clock_lt_lifetime := by
    filter_upwards [C.lifetime_eq,RandomInitialDualClock.stageClock_strict_lt_lifetime G hy] with ω he hs j
    rw [he]
    exact (WithTop.coe_le_coe.mpr (clock_le_wall F w x C.outer C.inner S j ω)).trans_lt (hs j)
  clock_covers := lt_lifetime_iff F w x C.outer C.inner S
  lowerWall := lower F w C.outer
  upperWall := upper F w C.outer
  upperEquation := C.prefixEquation
  upper_lowerPush_adapted j i := by exact (prefixPushes_adapted C j i).1
  upper_upperPush_adapted j i := by exact (prefixPushes_adapted C j i).2
  lowerEquation := fun j i => (F j i).equation.scalarRestrict (κ j)
    (by exact Eventually.of_forall (clock_le_lower_coordinate C j i))
  upper_eq := C.patch
  lower_eq := by
    filter_upwards [RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω he j t ht i
    have ht' := (ht.trans (clock_le_wall F w x C.outer C.inner S j ω)).trans
      (RandomInitialDualClock.stageClock_le_physical F j ω)
    change (F j i).equation.path t ω = Y t ω i
    rw [(F j i).equation_path]
    exact (congrFun (he j t ht') i).symm
  upper_range := by
    filter_upwards [C.patch] with ω hp j t ht i
    rw [← (hp j t ht i).1]
    exact rawX_mem_inner F w x C.outer C.inner S hy (fun j ω i => (G i).initial_mem j ω)
      C.x_inside j ω t ht i
  lower_range := by
    filter_upwards [RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω he j t ht i
    have ht' := (ht.trans (clock_le_wall F w x C.outer C.inner S j ω)).trans
      (RandomInitialDualClock.stageClock_le_physical F j ω)
    rw [he j t ht']
    exact Ioo_subset_Icc_self (C.y_inside j ((F j i).prefix_bounds (scalarInteriorHorizon_pos j)
      (fun ω => (G i).initial_mem j ω) ω (ht.trans (clock_le_lower_coordinate C j i ω))))
  lower_strict := by
    filter_upwards [RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω he j t ht
    have hw := ht.trans (clock_le_wall F w x C.outer C.inner S j ω)
    rw [he j t (hw.trans (RandomInitialDualClock.stageClock_le_physical F j ω)),
      ← RandomInitialDualClock.walls_eq_raw F j ω hw]
    exact RandomInitialDualClock.walls_strictMono F j ω t (hy ω) (fun i => (G i).initial_mem j ω)
  incidence := C.ae_weak_incidence
  contact_lower := by
    filter_upwards [ae_all_iff.mpr (C.regulator_contacts hy)] with ω h j i
    exact (h i j).1
  contact_upper := by
    filter_upwards [ae_all_iff.mpr (C.regulator_contacts hy)] with ω h j i
    exact (h i j).2

end RandomInitialTwoLevelCompactStage.InteriorStageConstruction
end InterlacingDiffusions.Stochastic
