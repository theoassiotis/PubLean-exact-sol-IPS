module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialNonarrival
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatchRegularity

/-! Patched actual upper paths and their individual pushes on the
random-start regular-wall reference. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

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
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)), RandomInitialInteriorPrefix
    P (YB i) (hYB i) ℱ (hYBa i) (hindY i) (fun r => Real.sqrt (2*a r))
    (fun r => deriv a r-b r) (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (C : CommonLowerCharts n isLower wall E x)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => randomLower F w C
local notation "hi" => randomUpper F w C
local notation "τY" => (fun j => RandomInitialDualClock.stageClock F j)
local notation "qY" => (fun j => RandomInitialDualClock.stageSensor F j)
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
  (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
  (randomLower F w C j) (randomUpper F w C j) (fun i _ => x i))

local notation "raw" => randomRawX F w C S
local notation "κ" => randomClock F w C S
local notation "qX" => randomSensor F w C S

local notation "τ" => randomLifetime F w C S

include S in
/-- The patched actual upper trajectory, defined on the whole sample space. -/
def randomPath (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ywLifetimePatch (fun j s v => raw j s v i) t ω

include S in
def randomLowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

include S in
def randomUpperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => randomPath F w C S
local notation "Lpush" => randomLowerPush F w C S
local notation "Upush" => randomUpperPush F w C S

omit [Nonempty ι] in
theorem randomPath_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => raw j s v i)
      (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

omit [Nonempty ι] in
theorem randomPath_initial (ω : Ω) : X 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => raw j s v i) _
    (fun j v => (S j).initial i v) ω

omit [Nonempty ι] in
private theorem randomPrefixPushes_adapted (j : ℕ) (i : ι) :
    StronglyAdapted ℱ (fun t ω => ((S j).equation i).lowerPush ω t) ∧
    StronglyAdapted ℱ (fun t ω => ((S j).equation i).upperPush ω t) := by
  have hYa (k : Fin (n+1)) :
      Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j k ω t) :=
    fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
  exact (S j).individual_regulators_adapted
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) i

omit [Nonempty ι] in
theorem randomLowerPush_adapted : StronglyAdapted ℱ Lpush := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (randomPrefixPushes_adapted F w C S j i).1)
      t).measurable).stronglyMeasurable

omit [Nonempty ι] in
theorem randomUpperPush_adapted : StronglyAdapted ℱ Upush := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  change Measurable[ℱ t] (fun ω => Lpush t ω i -
    ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s -
      ((S j).equation i).upperPush v s) t ω)
  exact ((measurable_pi_apply i).comp (randomLowerPush_adapted F w C S t).measurable).sub
    ((ywLifetimePatch_stronglyAdapted ℱ _ (fun j => ((S j).equation i).regulator_adapted)) t).measurable

omit [Nonempty ι] in
theorem randomNetPush_adapted : StronglyAdapted ℱ (fun t ω i => Lpush t ω i - Upush t ω i) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatchedNet_stronglyAdapted ℱ
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j => ((S j).equation i).regulator_adapted) t).measurable).stronglyMeasurable

theorem randomPatches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      raw j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lpush t ω i ∧
        ((S j).equation i).upperPush ω t = Upush t ω i := by
  have hp (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => raw j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hl (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hu (i : ι) := ywLifetimePatchedUpper_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)]
    with ω hpω hlω huω j t ht i
  exact ⟨hpω i j t ht,hlω i j t ht,huω i j t ht⟩

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ randomClock F w C S j ω → ∀ i,
    randomRawX F w C S j t ω i = randomPath F w C S t ω i ∧
      ((S j).equation i).lowerPush ω t = randomLowerPush F w C S t ω i ∧
      ((S j).equation i).upperPush ω t = randomUpperPush F w C S t ω i)

include hPatch in
theorem randomPathPush_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => X s ω) t ∧ ContinuousAt (fun s => Lpush s ω) t ∧
        ContinuousAt (fun s => Upush s ω) t := by
  have hl (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).lowerPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_lower
  have hu (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).upperPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_upper
  filter_upwards [hPatch,ae_all_iff.mpr hl,ae_all_iff.mpr hu] with ω h hlω huω t ht
  obtain ⟨j,hj⟩ := (lt_randomLifetime_iff F w C S ω t).mp ht
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  refine ⟨((S j).continuous ω).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (hlω j)).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (huω j)).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (h j s hs i).1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.2.symm

/-- The actual deterministic compact equation restricted to its joint clock,
with both original regulators. -/
def randomPrefixEquation (j : ℕ) (i : ι) :=
  ((S j).equation i).restrictPrefix (κ j) (Eventually.of_forall (randomClock_le_horizon F w C S j))
    (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
