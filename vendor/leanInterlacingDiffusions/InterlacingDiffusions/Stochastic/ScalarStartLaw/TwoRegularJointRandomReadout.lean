module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomStages
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel

/-! Original random-start two-wall paths and regulators through the
strict lower lifetime, including their equations after an absolutely
continuous change of measure which preserves the upper Brownian drivers. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

/-- Signed gap from the physical left wall or the indexed lower row. -/
def twoRegularLowerContactGap {ι κ : Type*} [LT κ]
    (w : InterlacingWallIndices ι κ) (l : ℝ) (i : ι) : C((ι → ℝ) × (κ → ℝ),ℝ) :=
  ⟨fun z => z.1 i - ((w.lower i).map z.2).getD l, by
    have hX : Continuous (fun z : (ι → ℝ) × (κ → ℝ) => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    cases w.lower i with
    | none =>
        simp only [Option.map_none,Option.getD_none]
        exact hX.sub continuous_const
    | some k =>
        have hY : Continuous (fun z : (ι → ℝ) × (κ → ℝ) => z.2 k) :=
          (continuous_apply k).comp continuous_snd
        simp only [Option.map_some,Option.getD_some]
        exact hX.sub hY⟩

/-- Signed gap to the physical right wall or the indexed lower row. -/
def twoRegularUpperContactGap {ι κ : Type*} [LT κ]
    (w : InterlacingWallIndices ι κ) (u : ℝ) (i : ι) : C((ι → ℝ) × (κ → ℝ),ℝ) :=
  ⟨fun z => ((w.upper i).map z.2).getD u - z.1 i, by
    have hX : Continuous (fun z : (ι → ℝ) × (κ → ℝ) => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    cases w.upper i with
    | none =>
        simp only [Option.map_none,Option.getD_none]
        exact continuous_const.sub hX
    | some k =>
        have hY : Continuous (fun z : (ι → ℝ) × (κ → ℝ) => z.2 k) :=
          (continuous_apply k).comp continuous_snd
        simp only [Option.map_some,Option.getD_some]
        exact hY.sub hX⟩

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
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "τ" => RandomInitialDualClock.lifetime G
local notation "L" => lowerPush G w x A.prefixes
local notation "U" => upperPush G w x A.prefixes
local notation "X" => path G w x A.prefixes
local notation "Y" => RandomInitialDualClock.path G
local notation "lo" => lower G w
local notation "hi" => upper G w

/-- The actual prefix equation restricted to the closed lower cutoff. -/
def StageConstruction.prefixEquation (j : ℕ) (i : ι) :=
  ((A.prefixes j).equation i).restrictPrefix (κ j)
    (Eventually.of_forall (RandomInitialDualClock.stageClock_le_horizon F j))
    (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- The two rows on the original joint Brownian basis. -/
def StageConstruction.observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (X t ω,Y t ω)

local notation "Z" => StageConstruction.observation G w x A

theorem StageConstruction.observation_initial (ω : Ω) : Z 0 ω = (x,y ω) :=
  Prod.ext (funext fun i => ywLifetimePatch_const_initial
    (fun j s v => rawX G w x A.prefixes j s v i) _ (fun j v => (A.prefixes j).initial i v) ω)
    (RandomInitialDualClock.path_initial G ω)

theorem StageConstruction.observation_adapted : StronglyAdapted ℱ Z := by
  have hX : StronglyAdapted ℱ X := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => rawX G w x A.prefixes j s v i)
        (fun j => ((A.prefixes j).equation i).adapted) t).measurable).stronglyMeasurable
  exact fun t => (hX t).prodMk (RandomInitialDualClock.path_adapted G t)

theorem StageConstruction.individual_pushes_adapted :
    StronglyAdapted ℱ L ∧ StronglyAdapted ℱ U := by
  have hP (j : ℕ) (i : ι) := (A.prefixes j).individual_regulators_adapted
    (wall_arrays_adapted G w j).1 (wall_arrays_adapted G w j).2 i
  have hL : StronglyAdapted ℱ L := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hP j i).1) t).measurable).stronglyMeasurable
  refine ⟨hL,?_⟩
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  change Measurable[ℱ t] (fun ω => L t ω i -
    ywLifetimePatch (fun j s α => ((A.prefixes j).equation i).lowerPush α s -
      ((A.prefixes j).equation i).upperPush α s) t ω)
  exact ((measurable_pi_apply i).comp (hL t).measurable).sub
    ((ywLifetimePatch_stronglyAdapted ℱ _ (fun j => ((A.prefixes j).equation i).regulator_adapted))
      t).measurable

/-- The full observation and both individual pushes are continuous at
every strictly surviving time on a common event. -/
theorem StageConstruction.continuous_live (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t ∧
        ContinuousAt (fun s => L s ω) t ∧ ContinuousAt (fun s => U s ω) t := by
  have hl (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((A.prefixes j).equation i).lowerPush ω s) :=
    ae_all_iff.mpr fun i => ((A.prefixes j).equation i).continuous_lower
  have hu (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((A.prefixes j).equation i).upperPush ω s) :=
    ae_all_iff.mpr fun i => ((A.prefixes j).equation i).continuous_upper
  filter_upwards [A.patch,ae_all_iff.mpr hl,ae_all_iff.mpr hu,RandomInitialDualClock.path_live_properties G hy]
    with ω h hlω huω hY t ht
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp ht
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  have hX := ((A.prefixes j).continuous ω).continuousAt.congr_of_eventuallyEq
    (he.mono fun s hs => funext fun i => (h j s hs i).1.symm)
  refine ⟨hX.prodMk (hY t ht).2.2,
    (continuous_pi (hlω j)).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (huω j)).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.2.symm

/-- The two local contact equations refer to the literal fixed walls
and the original autonomous lower paths. -/
theorem StageConstruction.contacts_on_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      (rawX G w x A.prefixes j t ω i = lo j i ω t →
        twoRegularLowerContactGap w l i (Z t ω) = 0) ∧
      (rawX G w x A.prefixes j t ω i = hi j i ω t →
        twoRegularUpperContactGap w u i (Z t ω) = 0) := by
  filter_upwards [A.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G]
    with ω hPatch hY j t ht i
  have hYw : Y t ω = RandomInitialDualClock.walls F j t ω :=
    (hY j t (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).trans
      (RandomInitialDualClock.walls_eq_raw F j ω ht).symm
  have hX := (hPatch j t ht i).1
  constructor
  · intro h
    have h' := hX.symm.trans h
    change X t ω i - ((w.lower i).map (Y t ω)).getD l = 0
    rw [sub_eq_zero]
    cases hw : w.lower i with
    | none => simpa only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply,
        Option.map_none,Option.getD_none] using h'
    | some k => simpa only [lower,InterlacingWallIndices.wall,hw,hYw,RandomInitialDualClock.wallPath_apply,
        Option.map_some,Option.getD_some] using h'
  · intro h
    have h' := hX.symm.trans h
    change ((w.upper i).map (Y t ω)).getD u - X t ω i = 0
    rw [sub_eq_zero]
    cases hw : w.upper i with
    | none => simpa only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply,
        Option.map_none,Option.getD_none] using h'.symm
    | some k => simpa only [upper,InterlacingWallIndices.wall,hw,hYw,RandomInitialDualClock.wallPath_apply,
        Option.map_some,Option.getD_some] using h'.symm

/-- Both physical regulating pushes and all moving contacts survive a
change of measure under which the upper drivers keep their Brownian law. -/
def StageConstruction.reflectedContactHorizon
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hBQ : ∀ i : ι, IsBrownianReal (XB i) Q)
    (hindQ : ∀ (i : ι) s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (T : ℝ≥0) (hSurvive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω) :
    ReflectedContactHorizon Q hBQ ℱ hXBa hindQ a b
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) Z T :=
  ReflectedContactHorizon.of_aligned_prefixes L U
    (A.individual_pushes_adapted G w x).1 (A.individual_pushes_adapted G w x).2
    κ lo hi (fun j i => (A.prefixEquation G w x j i).changeMeasure (hBQ i) (hindQ i) hac)
    (hSurvive.mono fun ω ht => Exists.imp (fun _ => le_of_lt)
      ((RandomInitialDualClock.lt_lifetime_iff G ω T).mp ht))
    (by
      intro i
      filter_upwards [A.patch.filter_mono hac.ae_le] with ω h j t ht
      exact h j t ht i)
    (by
      intro i
      filter_upwards [(A.contacts_on_prefix G w x).filter_mono hac.ae_le] with ω h j t ht
      exact h j t ht i)

/-- The internal coordinates obey the ranked incidences and the bounded
outer coordinates belong to the closed physical interval throughout life. -/
theorem StageConstruction.live_geometry (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (∀ i, X t ω i ∈ Icc l u) ∧ (∀ k, Y t ω k ∈ Ioo l u) ∧ StrictMono (Y t ω) ∧
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  have hB (j : ℕ) (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      lo j i ω t ≤ rawX G w x A.prefixes j t ω i ∧
        rawX G w x A.prefixes j t ω i ≤ hi j i ω t := by
    let S := A.prefixEquation G w x j i
    filter_upwards [S.lower_bound,S.upper_bound] with ω hL hU t ht
    exact ⟨hL t ht,hU t ht⟩
  filter_upwards [A.patch,ae_all_iff.mpr fun j => ae_all_iff.mpr (hB j),
    RandomInitialDualClock.path_eq_raw_on_common_prefix G,RandomInitialDualClock.path_live_properties G hy]
    with ω hP hBound hY hYlive t ht
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp ht
  have hYw : Y t ω = RandomInitialDualClock.walls F j t ω :=
    (hY j t (hj.le.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).trans
      (RandomInitialDualClock.walls_eq_raw F j ω hj.le).symm
  refine ⟨fun i => (hP j t hj.le i).1 ▸ (A.prefixes j).domain i ω t,
    (hYlive t ht).2.1,(hYlive t ht).1,?_,?_⟩
  · intro i k h
    rw [← (hP j t hj.le i).1,hYw]
    simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply]
      using (hBound j i t hj.le).1
  · intro i k h
    rw [← (hP j t hj.le i).1,hYw]
    simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply]
      using (hBound j i t hj.le).2

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
