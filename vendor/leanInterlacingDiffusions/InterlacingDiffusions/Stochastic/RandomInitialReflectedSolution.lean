module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedConstruction
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualTraces
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatchRegularity

/-! Adapted actual paths and regulators solve the original SDER on every
compact prefix before the common killing time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage.InteriorStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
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
local notation "lo" => lower F w C.outer
local notation "hi" => upper F w C.outer

theorem lifetime_pos (hy : ∀ ω, StrictMono (y ω)) (ω : Ω) :
    (0 : WithTop ℝ≥0) < τ ω := by
  apply (lt_lifetime_iff F w x C.outer C.inner S ω 0).mpr
  refine ⟨0,?_⟩
  unfold clock
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _
    (sensor_continuous F w x C.outer C.inner S 0 ω) _ (scalarInteriorHorizon_pos 0)
  exact lt_min (RandomInitialDualClock.stageSensor_pos_initial F 0 ω (hy ω)
    (fun i => (G i).initial_mem 0 ω)) (compactVectorSensor_pos_iff.mpr fun i => by
    change ((S 0).equation i).path 0 ω ∈ _
    rw [(S 0).initial]
    exact C.x_inside 0 i)

private theorem prefixPushes_adapted (j : ℕ) (i : ι) :
    StronglyAdapted ℱ (fun t ω => ((S j).equation i).lowerPush ω t) ∧
    StronglyAdapted ℱ (fun t ω => ((S j).equation i).upperPush ω t) := by
  have hYa (k : Fin (n+1)) :
      Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j k ω t) :=
    fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
  exact (S j).individual_regulators_adapted
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) i

theorem lowerPush_adapted : StronglyAdapted ℱ L := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (C.prefixPushes_adapted j i).1)
      t).measurable).stronglyMeasurable

theorem upperPush_adapted : StronglyAdapted ℱ U := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  change Measurable[ℱ t] (fun ω => L t ω i -
    ywLifetimePatch (fun j s α => ((S j).equation i).lowerPush α s -
      ((S j).equation i).upperPush α s) t ω)
  exact ((measurable_pi_apply i).comp (C.lowerPush_adapted t).measurable).sub
    ((ywLifetimePatch_stronglyAdapted ℱ _ (fun j => ((S j).equation i).regulator_adapted)) t).measurable

/-- Original local equation, on the closed common clock for this chart. -/
def prefixEquation (j : ℕ) (i : ι) :
    ReflectedPrefixEquation P (XB i) (hXB i) ℱ (hXBa i) (hindX i)
      (fun r => Real.sqrt (2*a r)) b (lo j i) (hi j i) (κ j) :=
  ((S j).equation i).restrictPrefix (κ j) (Eventually.of_forall fun ω =>
    (clock_le_wall F w x C.outer C.inner S j ω).trans
      (RandomInitialDualClock.stageClock_le_horizon F j ω))
    (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl)
    (Eventually.of_forall fun _ _ _ => rfl)

/-- The actual glued X and Y are continuous at all times strictly before
killing, with all coordinates in the physical interior. -/
theorem ae_live_pair_continuousAt_and_interior (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => (X s ω,Y s ω)) t ∧
      (∀ i, X t ω i ∈ I) ∧ (∀ k, Y t ω k ∈ I) := by
  filter_upwards [C.patch,C.lifetime_eq,RandomInitialDualClock.path_live_properties G hy]
    with ω hp hLife hY t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner S ω t).mp ht
  have hX : ContinuousAt (fun s => X s ω) t := by
    apply ((S j).continuous ω).continuousAt.congr
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact funext fun i => (hp j s hs.le i).1
  obtain ⟨_,hYI,hYc⟩ := hY t (ht.trans_eq hLife)
  refine ⟨hX.prodMk hYc,fun i => ?_,hYI⟩
  rw [← (hp j t hj.le i).1]
  exact C.outer.inside j ((S j).domain i ω t)

/-- All genuine moving wall inequalities for the actual paths. -/
theorem ae_weak_incidence :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  filter_upwards [C.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G]
    with ω hp hY j t ht
  have hWall := ht.trans (clock_le_wall F w x C.outer C.inner S j ω)
  have hT := hWall.trans (RandomInitialDualClock.stageClock_le_horizon F j ω)
  have hYW : Y t ω = RandomInitialDualClock.walls F j t ω :=
    (hY j t (hWall.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).trans
      (RandomInitialDualClock.walls_eq_raw F j ω hWall).symm
  constructor
  · intro i k hik
    rw [hYW,← (hp j t ht i).1]
    simpa only [rawX,min_eq_left hT,lower,InterlacingWallIndices.wall,hik,
      RandomInitialDualClock.wallPath_apply] using ((S j).bounds i ω t).1
  · intro i k hik
    rw [hYW,← (hp j t ht i).1]
    simpa only [rawX,min_eq_left hT,upper,InterlacingWallIndices.wall,hik,
      RandomInitialDualClock.wallPath_apply] using ((S j).bounds i ω t).2

theorem ae_live_weak_incidence :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  filter_upwards [C.ae_weak_incidence] with ω h t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner S ω t).mp ht
  exact h j t hj.le

/-- The actual patched X path and both pushes satisfy the original
coefficients in every common prefix; the canonical local Itô integral
uses the chart continuation, which equals the true noise on the prefix. -/
theorem original_equation_prefix (i : ι) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      (C.prefixEquation j i).noise t ω = Real.sqrt (2*a (X t ω i)) ∧
      X t ω i - (x i).val - (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i)) -
        (L t ω i - U t ω i) =
          continuousLocalIto (hXB i) ℱ (hXBa i) (hindX i) (C.prefixEquation j i).noise
            (C.prefixEquation j i).noise_adapted (C.prefixEquation j i).noise_continuous t ω := by
  filter_upwards [C.patch, ae_all_iff.mpr fun j => (C.prefixEquation j i).integral_equation,
    ae_all_iff.mpr fun j => (C.prefixEquation j i).noise_prefix,
    ae_all_iff.mpr fun j => (C.prefixEquation j i).drift_prefix] with ω hp he hn hd j t ht
  obtain ⟨hPath,hL,hU⟩ := hp j t ht i
  have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (C.prefixEquation j i).drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ κ j ω := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    exact (hd j _ hrt).trans (congrArg b (hp j _ hrt i).1)
  exact ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) hPath),
    by
      have h := he j t ht
      rw [hD] at h
      change rawX F w x C.outer S j t ω i - ((S j).equation i).path 0 ω -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i)) -
        (((S j).equation i).lowerPush ω t - ((S j).equation i).upperPush ω t) = _ at h
      simpa only [hPath,(S j).initial i ω,hL,hU] using h⟩

/-- The actual pushes are continuous and increasing on every compact time
interval strictly before killing, and each has bounded variation there. -/
theorem regulators_regular (i : ι) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun t => L t ω i) (Iic T) ∧
      ContinuousOn (fun t => U t ω i) (Iic T) ∧
      MonotoneOn (fun t => L t ω i) (Iic T) ∧ MonotoneOn (fun t => U t ω i) (Iic T) ∧
      BoundedVariationOn (fun t => L t ω i) (Iic T) ∧
      BoundedVariationOn (fun t => U t ω i) (Iic T) := by
  filter_upwards [C.patch, ae_all_iff.mpr fun j => ((S j).equation i).continuous_lower,
    ae_all_iff.mpr fun j => ((S j).equation i).continuous_upper] with ω hp hL hU T hT
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner S ω T).mp hT
  have hEqL : EqOn (fun t => ((S j).equation i).lowerPush ω t) (fun t => L t ω i) (Iic T) :=
    fun t ht => (hp j t (ht.trans hj.le) i).2.1
  have hEqU : EqOn (fun t => ((S j).equation i).upperPush ω t) (fun t => U t ω i) (Iic T) :=
    fun t ht => (hp j t (ht.trans hj.le) i).2.2
  have hLm : MonotoneOn (fun t => L t ω i) (Iic T) := fun _ hs _ ht hst => by
    rw [← hEqL hs,← hEqL ht]
    exact ((S j).equation i).lowerPush ω |>.mono hst
  have hUm : MonotoneOn (fun t => U t ω i) (Iic T) := fun _ hs _ ht hst => by
    rw [← hEqU hs,← hEqU ht]
    exact ((S j).equation i).upperPush ω |>.mono hst
  exact ⟨(hL j).continuousOn.congr hEqL.symm,(hU j).continuousOn.congr hEqU.symm,hLm,hUm,
    boundedVariationOn_Iic_of_monotoneOn _ T hLm,boundedVariationOn_Iic_of_monotoneOn _ T hUm⟩

/-- The exact actual lower and upper reflection measures on each common
prefix are supported on genuine Y contacts. At an exterior side with no
Y wall the corresponding measure is zero. -/
theorem regulator_contacts (hy : ∀ ω, StrictMono (y ω)) (i : ι) :
    ∀ᵐ ω ∂P, ∀ j,
      (∀ᵐ t ∂((C.prefixEquation j i).lowerPush ω).measure.restrict (Iic (κ j ω)),
        ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k) ∧
      (∀ᵐ t ∂((C.prefixEquation j i).upperPush ω).measure.restrict (Iic (κ j ω)),
        ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k) := by
  filter_upwards [C.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G,
    ae_all_iff.mpr fun j => (C.prefixEquation j i).lower_contact,
    ae_all_iff.mpr fun j => (C.prefixEquation j i).upper_contact] with ω hp hY hL hU j
  have hC (t : ℝ≥0) (ht : t ≤ κ j ω) :=
    contacts_are_dual F w x C.outer C.inner S hy (fun j ω i => (G i).initial_mem j ω)
      C.x_inside C.padded j ω t ht i
  have hY' (t : ℝ≥0) (ht : t ≤ κ j ω) := hY j t
    ((ht.trans (clock_le_wall F w x C.outer C.inner S j ω)).trans
      (RandomInitialDualClock.stageClock_le_physical F j ω))
  constructor
  · filter_upwards [hL j,ae_restrict_mem measurableSet_Iic] with t he ht
    obtain ⟨k,hk,hContact⟩ := (hC t ht).1 he
    exact ⟨k,hk,((hp j t ht i).1.symm.trans hContact).trans (congrFun (hY' t ht) k).symm⟩
  · filter_upwards [hU j,ae_restrict_mem measurableSet_Iic] with t he ht
    obtain ⟨k,hk,hContact⟩ := (hC t ht).2 he
    exact ⟨k,hk,((hp j t ht i).1.symm.trans hContact).trans (congrFun (hY' t ht) k).symm⟩

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage.InteriorStageConstruction
