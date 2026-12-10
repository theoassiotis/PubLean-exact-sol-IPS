module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStages
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualTraces
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! The autonomous random lower row drives the upper SDER between the
two physical reflecting ends, without any upper killing clock. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "q" => RandomInitialDualClock.stageSensor F
local notation "σ" => (fun z => Real.sqrt (2*a z))

omit [Fintype ι] in
/-- The exterior lower slot reflects at the true physical left endpoint. -/
def lower (j : ℕ) : ι → Ω → C(ℝ≥0, ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) l w.lower

omit [Fintype ι] in
/-- The exterior upper slot reflects at the true physical right endpoint. -/
def upper (j : ℕ) : ι → Ω → C(ℝ≥0, ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) u w.upper

local notation "lo" => lower G w
local notation "hi" => upper G w

theorem wall_mem_open (hy : ∀ ω, StrictMono (y ω)) (j : ℕ) (ω : Ω) (t : ℝ≥0)
    (k : Fin (n+1)) : RandomInitialDualClock.walls F j t ω k ∈ Ioo l u :=
  E.inside j (RandomInitialDualClock.walls_bounds F j ω t (hy ω)
    (fun i => (G i).initial_mem j ω) k)

omit [Fintype ι] in
theorem lower_lt_upper (hlu : l < u) (hy : ∀ ω, StrictMono (y ω))
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) : lo j i ω t < hi j i ω t := by
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply] using hlu
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (wall_mem_open G hy j ω t k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (wall_mem_open G hy j ω t k).2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,RandomInitialDualClock.wallPath_apply]
      using RandomInitialDualClock.walls_strictMono F j ω t (hy ω)
        (fun k => (G k).initial_mem j ω) (w.ordered i k k' hl hu)

omit [Fintype ι] in
theorem wall_arrays_adapted (j : ℕ) :
    (∀ i, Adapted ℱ (fun t ω => lo j i ω t)) ∧
    (∀ i, Adapted ℱ (fun t ω => hi j i ω t)) := by
  have hY (k : Fin (n+1)) := fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
  exact ⟨fun i => InterlacingWallIndices.wall_adapted ℱ _ l w.lower i hY,
    fun i => InterlacingWallIndices.wall_adapted ℱ _ u w.upper i hY⟩

/-- Construct each actual compact upper equation over the literal
physical interval and the stopped autonomous lower row. -/
theorem exists_prefixes
    (hlu : l < u) (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hσ : ContinuousOn σ (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hy : ∀ ω, StrictMono (y ω)) (hx : ∀ i, x i ∈ Icc l u)
    (hInitL : ∀ ω i k, w.lower i = some k → y ω k ≤ x i)
    (hInitU : ∀ ω i k, w.upper i = some k → x i ≤ y ω k) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      l u (scalarInteriorHorizon j) (lo j) (hi j) (fun i _ => x i)) := by
  have hExists (j : ℕ) := by
    have hInitLo (i : ι) (ω : Ω) : lo j i ω 0 ≤ x i := by
      cases h : w.lower i with
      | none => simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using (hx i).1
      | some k =>
          simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
            RandomInitialDualClock.walls_initial] using hInitL ω i k h
    have hInitHi (i : ι) (ω : Ω) : x i ≤ hi j i ω 0 := by
      cases h : w.upper i with
      | none => simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using (hx i).2
      | some k =>
          simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
            RandomInitialDualClock.walls_initial] using hInitU ω i k h
    have hDomain (i : ι) (ω : Ω) (t : ℝ≥0) : l ≤ lo j i ω t ∧ hi j i ω t ≤ u := by
      constructor
      · cases h : w.lower i with
        | none => simp only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
              (wall_mem_open G hy j ω t k).1.le
      · cases h : w.upper i with
        | none => simp only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
              (wall_mem_open G hy j ω t k).2.le
    obtain ⟨hLa,hUa⟩ := wall_arrays_adapted G w j
    exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u hlu.le L hb hσ
      scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv) (fun i _ => x i)
      (fun _ => stronglyMeasurable_const) (lo j) (hi j)
      hLa hUa (scalarInteriorHorizon j) (fun i ω t _ => lower_lt_upper G w hlu hy j ω t i)
      hInitLo hInitHi (fun i ω t _ => hDomain i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
  (fun z => Real.sqrt (2*a z)) b l u (scalarInteriorHorizon j) (lower G w j) (upper G w j) (fun i _ => x i))

def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((S j).equation i).path t ω

local notation "raw" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage.rawX G w x S)

/-- The upper solutions and both their Stieltjes pushes are compatible
on the intersection of the two genuine lower compact prefixes. -/
theorem stages_agree
    (hlu : l < u) (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u, (σ z-σ v)^2 ≤ (K : ℝ)*|z-v|)
    (hy : ∀ ω, StrictMono (y ω)) :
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
  have hη (ω : Ω) : η ω = min (κ j ω) (κ k ω) :=
    boundedClosedExitTime_min_sensor_horizon _ _ _ _ ω
  have hRaw : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      RandomInitialDualClock.raw F j t ω = RandomInitialDualClock.raw F k t ω := by
    filter_upwards [RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω h t ht
    rw [hη] at ht
    exact (h j t ((ht.trans (min_le_left _ _)).trans
      (RandomInitialDualClock.stageClock_le_physical F j ω))).symm.trans
      (h k t ((ht.trans (min_le_right _ _)).trans
        (RandomInitialDualClock.stageClock_le_physical F k ω)))
  have hL : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → lo j i ω t = lo k i ω t := by
    filter_upwards [hRaw] with ω hω t ht
    have h := ht.trans_eq (hη ω)
    cases hw : w.lower i with
    | none => simp only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    | some m =>
        simpa only [lower,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
          RandomInitialDualClock.walls_eq_raw F j ω (h.trans (min_le_left _ _)),
          RandomInitialDualClock.walls_eq_raw F k ω (h.trans (min_le_right _ _))]
          using congrFun (hω t ht) m
  have hU : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → hi j i ω t = hi k i ω t := by
    filter_upwards [hRaw] with ω hω t ht
    have h := ht.trans_eq (hη ω)
    cases hw : w.upper i with
    | none => simp only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply]
    | some m =>
        simpa only [upper,InterlacingWallIndices.wall,hw,RandomInitialDualClock.wallPath_apply,
          RandomInitialDualClock.walls_eq_raw F j ω (h.trans (min_le_left _ _)),
          RandomInitialDualClock.walls_eq_raw F k ω (h.trans (min_le_right _ _))]
          using congrFun (hω t ht) m
  let Sj := ((S j).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le r T ω).trans (min_le_left _ _))
    (lo k i) (hi k i) hL hU
  let Sk := ((S k).equation i).restrictPrefix η
    (Eventually.of_forall fun ω => (boundedClosedExitTime_le r T ω).trans (min_le_right _ _))
    (lo k i) (hi k i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  have hra : StronglyAdapted ℱ r := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((RandomInitialDualClock.stageSensor_adapted F j t).prodMk
        (RandomInitialDualClock.stageSensor_adapted F k t))
  have hrc : ∀ᵐ ω ∂P, Continuous (fun t => r t ω) :=
    Eventually.of_forall fun ω => (RandomInitialDualClock.stageSensor_continuous F j ω).min
      (RandomInitialDualClock.stageSensor_continuous F k ω)
  have h := Sj.path_push_unique_of_contact Sk hra hrc scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv)
    (Eventually.of_forall fun ω t _ => (S j).domain i ω t)
    (Eventually.of_forall fun ω t _ => (S k).domain i ω t) L hb
    (Eventually.of_forall fun ω => (S j).initial i ω |>.trans ((S k).initial i ω).symm)
    (Eventually.of_forall fun ω t _ => lower_lt_upper G w hlu hy k ω t i)
  exact h.mono fun ω hω t ht => hω t (ht.trans_eq (hη ω).symm)

def path (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => raw j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

/-- All components of the upper solutions agree with the global patch
through each actual lower cutoff. -/
theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      raw j t ω i = path G w x S t ω i ∧
        ((S j).equation i).lowerPush ω t = lowerPush G w x S t ω i ∧
        ((S j).equation i).upperPush ω t = upperPush G w x S t ω i := by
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

omit S in
/-- The physical closed coordinate equations, patched along the
autonomous random lower clock. -/
structure StageConstruction where
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u (scalarInteriorHorizon j) (lower G w j) (upper G w j) (fun i _ => x i)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ RandomInitialDualClock.stageClock (RandomInitialDualClock.prefixes G) j ω →
    ∀ i, rawX G w x prefixes j t ω i = path G w x prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush G w x prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush G w x prefixes t ω i

omit S in
/-- Produce the actual random-start two-wall SDER on the joint
Brownian basis. The global lifetime is precisely the lower clock. -/
theorem exists_stageConstruction
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (hy : ∀ ω, StrictMono (y ω)) (hx : ∀ i, x i ∈ Icc l u)
    (hInitL : ∀ ω i k, w.lower i = some k → y ω k ≤ x i)
    (hInitU : ∀ ω i k, w.upper i = some k → x i ≤ y ω k) :
    Nonempty (StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x) := by
  obtain ⟨K,hbC,hσ,hN⟩ := TwoRegularJointStage.exists_closed_coefficients R hlu Dl Du L hb
  obtain ⟨U⟩ := exists_prefixes G w x hlu L K hbC hσ hN (fun N _ hN => hNull N hN) hy hx hInitL hInitU
  exact ⟨⟨U,patches_agree G w x U (RandomInitialDualClock.stageClock_ae_monotone G hy)
    (stages_agree G w x U hlu L K hbC hN hy)⟩⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
