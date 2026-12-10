module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStages
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! Both physical reflecting sides are part of the upper state. The only
joint clock is the autonomous lower spatial/positive-gap clock. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "σ" => (fun z => Real.sqrt (2*a z))
local notation "lo" => lower F w δ
local notation "hi" => upper F w δ
local notation "κ" => (fun j => DualInterlacingClock.stageClock F (δ j) j)
local notation "τ" => DualInterlacingClock.lifetime F δ
local notation "q" => (fun j => DualInterlacingClock.stageSensor F (δ j) j)

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
  l u (scalarInteriorHorizon j) (lower F w δ j) (upper F w δ j) (fun i _ => x i))

/-- Actual state of the upper prefix on its physical closed interval. -/
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((S j).equation i).path t ω

local notation "raw" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.rawX F w δ x S)

/-- Restrict the actual coordinate equation to the joint clock, retaining
its path and both original Stieltjes pushes. -/
def prefixEquation (j : ℕ) (i : ι) :=
  ((S j).equation i).restrictPrefix (κ j)
    (Eventually.of_forall (DualInterlacingClock.stageClock_le_horizon F (δ j) j))
    (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- Physical contacts use l on exterior lower slots and u on exterior
upper slots. On all ranked slots the wall is the corresponding raw Y. -/
theorem contacts_are_ranked_or_physical
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
    (raw j t ω i = lo j i ω t →
      (w.lower i = none ∧ raw j t ω i = l) ∨
      ∃ k, w.lower i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) ∧
    (raw j t ω i = hi j i ω t →
      (w.upper i = none ∧ raw j t ω i = u) ∨
      ∃ k, w.upper i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) := by
  have hY := DualInterlacingClock.walls_eq_raw F (δ j) j ω ht
  constructor
  · intro he
    cases h : w.lower i with
    | none =>
        exact Or.inl ⟨rfl,by simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using he⟩
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he
  · intro he
    cases h : w.upper i with
    | none =>
        exact Or.inl ⟨rfl,by simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using he⟩
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he

/-- Both actual push measures have the stated fixed or moving supports
through the joint closed prefix. -/
theorem prefixEquation_contacts (j : ℕ) (i : ι) :
    (∀ᵐ ω ∂P, ∀ᵐ t ∂((S j).equation i).lowerPush ω |>.measure.restrict (Iic (κ j ω)),
      (w.lower i = none ∧ raw j t ω i = l) ∨
        ∃ k, w.lower i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂((S j).equation i).upperPush ω |>.measure.restrict (Iic (κ j ω)),
      (w.upper i = none ∧ raw j t ω i = u) ∨
        ∃ k, w.upper i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) := by
  let A := prefixEquation F w δ x S j i
  refine ⟨?_,?_⟩
  · filter_upwards [A.lower_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    exact (contacts_are_ranked_or_physical F w δ x S j ω t hs i).1 ht
  · filter_upwards [A.upper_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    exact (contacts_are_ranked_or_physical F w δ x S j ω t hs i).2 ht

/-- Common full-probability equality of the genuine two-wall stages on
their shared lower clock. Both individual pushes agree. -/
theorem stages_agree
    (hlu : l < u) (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  suffices h : ∀ j k, ∀ᵐ ω ∂P, ∀ i, ∀ t ≤ min (κ j ω) (κ k ω),
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω j k t ht i
    exact hω j k i t ht
  intro j k
  apply ae_all_iff.mpr
  intro i
  let r : ℝ≥0 → Ω → ℝ := fun t ω => min (q j t ω) (q k t ω)
  let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
  let η := boundedClosedExitTime r T
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) := by
    change η ω = min (DualInterlacingClock.stageClock F (δ j) j ω) (DualInterlacingClock.stageClock F (δ k) k ω)
    rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω,
      DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ k) k ω]
    exact boundedClosedExitTime_min_sensor_horizon _ _ _ _ ω
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hω t ht
    rw [hη] at ht
    have hj := ht.trans (min_le_left _ _)
    have hk := ht.trans (min_le_right _ _)
    have he := (hω j t (hj.trans (DualInterlacingClock.stageClock_le_physical F (δ j) j ω))).symm.trans
      (hω k t (hk.trans (DualInterlacingClock.stageClock_le_physical F (δ k) k ω)))
    cases hw : w.lower i with
    | none => simp only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    | some m =>
        simpa only [lower,InterlacingWallIndices.wall,hw,DualInterlacingClock.wallPath_apply,
          DualInterlacingClock.walls_eq_raw F (δ j) j ω hj,
          DualInterlacingClock.walls_eq_raw F (δ k) k ω hk] using congrFun he m
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hω t ht
    rw [hη] at ht
    have hj := ht.trans (min_le_left _ _)
    have hk := ht.trans (min_le_right _ _)
    have he := (hω j t (hj.trans (DualInterlacingClock.stageClock_le_physical F (δ j) j ω))).symm.trans
      (hω k t (hk.trans (DualInterlacingClock.stageClock_le_physical F (δ k) k ω)))
    cases hw : w.upper i with
    | none => simp only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    | some m =>
        simpa only [upper,InterlacingWallIndices.wall,hw,DualInterlacingClock.wallPath_apply,
          DualInterlacingClock.walls_eq_raw F (δ j) j ω hj,
          DualInterlacingClock.walls_eq_raw F (δ k) k ω hk] using congrFun he m
  let Sj := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le r T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let Sk := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le r T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hra : StronglyAdapted ℱ r := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((DualInterlacingClock.stageSensor_adapted F (δ j) j t).prodMk
        (DualInterlacingClock.stageSensor_adapted F (δ k) k t))
  have hrc : ∀ᵐ ω ∂P, Continuous (fun t => r t ω) :=
    Eventually.of_forall fun ω => (DualInterlacingClock.stageSensor_continuous F (δ j) j ω).min
      (DualInterlacingClock.stageSensor_continuous F (δ k) k ω)
  have h := Sj.path_push_unique_of_contact Sk hra hrc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => (S j).domain i ω t)
    (Eventually.of_forall fun ω t _ => (S k).domain i ω t) L hb
    (Eventually.of_forall fun ω => (S j).initial i ω |>.trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ => lower_lt_upper F w δ hlu hδ hGap k ω t i)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

def path (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => raw j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.path F w δ x S)
local notation "Lpush" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.lowerPush F w δ x S)
local notation "Upush" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.upperPush F w δ x S)

theorem path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => raw j s v i)
      (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem path_initial (ω : Ω) : X 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => raw j s v i) _
    (fun j v => (S j).initial i v) ω

theorem net_push_adapted : StronglyAdapted ℱ (fun t ω i => Lpush t ω i - Upush t ω i) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatchedNet_stronglyAdapted ℱ
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j => ((S j).equation i).regulator_adapted) t).measurable).stronglyMeasurable

theorem patches_agree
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

theorem path_push_continuousAt_before_lifetime
    (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      raw j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lpush t ω i ∧
        ((S j).equation i).upperPush ω t = Upush t ω i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => X s ω) t ∧ ContinuousAt (fun s => Lpush s ω) t ∧
        ContinuousAt (fun s => Upush s ω) t := by
  have hl (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).lowerPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_lower
  have hu (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).upperPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_upper
  filter_upwards [hPatch,ae_all_iff.mpr hl,ae_all_iff.mpr hu] with ω h hlω huω t ht
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp ht
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  refine ⟨((S j).continuous ω).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (hlω j)).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (huω j)).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (h j s hs i).1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.2.symm

omit δ S in
/-- The joint construction on fixed Brownian drivers, before exactly
the strict autonomous lower death. -/
structure StageConstruction where
  delta : ℕ → ℝ
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
    l u (scalarInteriorHorizon j) (lower F w delta j) (upper F w delta j) (fun i _ => x i)
  delta_pos : ∀ j, 0 < delta j
  delta_antitone : Antitone delta
  delta_zero : Tendsto delta atTop (𝓝 0)
  gap : ∀ j (i : Fin n), 2*delta j ≤ y i.succ-y i.castSucc
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ DualInterlacingClock.stageClock F (delta j) j ω → ∀ i,
    rawX F w delta x prefixes j t ω i = path F w delta x prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush F w delta x prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush F w delta x prefixes t ω i

omit δ S in
/-- Autonomous lower equations drive both genuine exterior regulators
and all moving contacts, without an additional upper killing event. -/
theorem exists_stageConstruction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hy : StrictMono y) (hx : ∀ i, x i ∈ Icc l u)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hInitU : ∀ i j, w.upper i = some j → x i ≤ y j) :
    Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x) := by
  obtain ⟨ε,hε,hm,hzero,hGap⟩ := DualInterlacingClock.exists_gapSequence hy
  obtain ⟨K,hbC,hσ,hN⟩ := exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  obtain ⟨J⟩ := exists_prefixes F w ε x XB hXB hXBa hindX hlu L K hbC hσ hN hε hGap
    (fun N _ hN => hNull N hN) hx hInitL hInitU
  have hAgree := stages_agree F w ε x J hlu L K hbC hN hε hGap
  have hMono := DualInterlacingClock.stageClock_ae_monotone F ε hε hm hGap
  exact ⟨⟨ε,J,hε,hm,hzero,hGap,patches_agree F w ε x J hMono hAgree⟩⟩

omit F δ S in
/-- All equations exist from the original independent-coordinate basis.
The upper start may touch a moving wall or either physical wall. -/
theorem exists_source_stageConstruction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hy : StrictMono y) (hyI : ∀ j, y j ∈ Ioo l u) (hx : ∀ i, x i ∈ Icc l u)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hInitU : ∀ i j, w.upper i = some j → x i ≤ y j) :
    ∃ ER : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j),
      ∃ FR : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
        a (fun r => deriv a r-b r) (ER j),
      Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) FR w x) := by
  obtain ⟨ER,⟨FR⟩⟩ := TwoLevelCompactStage.exists_autonomous_dual_prefixes
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY) R hNull hyI
  exact ⟨ER,FR,exists_stageConstruction FR w x R hlu Dₗ Dᵤ hNull L hb hy hx hInitL hInitU⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
