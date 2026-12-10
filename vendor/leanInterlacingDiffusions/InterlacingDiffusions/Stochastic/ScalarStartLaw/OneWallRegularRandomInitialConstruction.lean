module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialSolution
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedCofinalSystem
public import InterlacingDiffusions.Kernel.CoalescingPathMergeBoundary

/-! Strong construction of the regular-wall source from an autonomous
lower row with initially random strictly ordered coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
    a (fun z => deriv a z-b z) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1)))

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G

/-- Closed compact equations with both physical pushes and the exact
lifetime of the random autonomous lower row. -/
structure RandomInitialStageConstruction where
  charts : CommonLowerCharts n isLower wall E x
  prefixes : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun r => Real.sqrt (2*a r)) b (charts.outer.lower j) (charts.outer.upper j)
    (scalarInteriorHorizon j) (randomLower F w charts j) (randomUpper F w charts j) (fun i _ => x i)
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => randomClock F w charts prefixes j ω)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ randomClock F w charts prefixes j ω → ∀ i,
    randomRawX F w charts prefixes j t ω i = randomPath F w charts prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = randomLowerPush F w charts prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = randomUpperPush F w charts prefixes t ω i
  lifetime_eq : randomLifetime F w charts prefixes =ᵐ[P] RandomInitialDualClock.lifetime G

/-- Construct the actual upper stages on the supplied coordinate Brownian
basis, preserving the original lower row and both individual regulators. -/
theorem exists_randomInitialStageConstruction
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hwall : wall ∈ closure I)
    (hside : ∀ z ∈ I, if isLower then wall < z else z < wall)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hy : ∀ ω, StrictMono (y ω)) (hx : ∀ i, x i ∈ insert wall I)
    (hInitL : ∀ ω i j, w.lower i = some j → y ω j ≤ x i)
    (hInitU : ∀ ω i j, w.upper i = some j → x i ≤ y ω j) :
    Nonempty (RandomInitialStageConstruction (isLower := isLower) (wall := wall) (x := x) G w) := by
  obtain ⟨C⟩ := exists_charts (fun _ : Fin (n+1) => E) x R.ordConnected hwall hside hx
  have hY₀ (j : ℕ) (ω : Ω) (i : Fin (n+1)) := (G i).initial_mem j ω
  obtain ⟨S⟩ := exists_randomPrefixes F w C hy hY₀ R D L hb hρ hnoise
    (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    hNull hInitL hInitU
  have hRaw := (RandomInitialDualClock.path_eq_raw_on_common_prefix G).mono
    (fun _ h j k t hj hk => (h j t hj).symm.trans (h k t hk))
  have hWallMono := RandomInitialDualClock.stageClock_ae_monotone G hy
  have hAgree := random_stages_agree F w C S hy hY₀ R D L hb hρ hnoise hRaw
  have hMono := randomClock_ae_monotone F w C S hWallMono
    (hAgree.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1)
  exact ⟨⟨C,S,hMono,randomPatches_agree F w C S hMono hAgree,
    randomLifetime_eq_dual_of_opposite_feller F w C S hy hY₀ R D hc hk hv hSigma hRaw hWallMono⟩⟩

omit [Fintype ι] [Nonempty ι] in
/-- The original autonomous row has the exact lower terminal trace
specified by source killing, either physical endpoint or adjacent collision. -/
theorem randomInitial_lower_deathTrace
    (R : ScalarDiffusionRegularOn a b I) (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ d : ℝ≥0, RandomInitialDualClock.lifetime G ω = (d : WithTop ℝ≥0) →
    0 < d ∧ IsLowerDeathTrace I (fun t => RandomInitialDualClock.path G t ω) d := by
  filter_upwards [RandomInitialDualClock.finite_death_cases G hy,
    RandomInitialDualClock.path_live_properties G hy,
    RandomInitialDualClock.path_continuousAt_before_coordinate_lifetimes G,
    ae_all_iff.mpr (fun i => (G i).finite_lifetime_tendsto_endpoint R.dual),
    ae_all_iff.mpr (fun i => (G i).finite_lifetime_endpoint_boundary R.dual)]
    with ω hCase hLive hC hEnd hBoundary d hd
  have hPos : 0 < d := WithTop.coe_lt_coe.mp (by
    simpa only [hd,WithTop.coe_zero] using RandomInitialDualClock.lifetime_pos G hy ω)
  let Y := fun t => RandomInitialDualClock.path G t ω
  let _ : NeBot (𝓝[<] d) := nhdsLT_neBot_of_exists_lt ⟨0,hPos⟩
  refine ⟨hPos,?_⟩
  obtain ⟨u,huT,hu,hKind⟩ := hCase d (fun h => (lt_irrefl _) (h.trans_eq hd))
  have he : u = d := WithTop.coe_injective (hu.symm.trans hd)
  subst u
  rcases hKind with ⟨hPhys,hNon⟩ | ⟨i,hi⟩
  · have hdCont : Tendsto Y (𝓝[<] d) (𝓝 (Y d)) :=
      (hC d hPhys).continuousWithinAt
    have hMono : Monotone (Y d) := by
      intro i j hij
      apply le_of_tendsto_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hdCont)
        ((continuous_apply j).continuousAt.tendsto.comp hdCont)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hLive t (by rw [hd]; exact WithTop.coe_lt_coe.mpr ht)).1.monotone hij
    obtain ⟨i,hi⟩ := exists_adjacent_eq_of_monotone_not_injective _ hMono hNon
    exact Or.inr ⟨i,by
      have hLim := ((continuous_apply i.succ).continuousAt.tendsto.comp hdCont).sub
        ((continuous_apply i.castSucc).continuousAt.tendsto.comp hdCont)
      simpa only [Function.comp_apply,hi,sub_self] using hLim⟩
  · obtain ⟨hCl,hOut⟩ := hBoundary i d hi
    refine Or.inl ⟨i,(G i).endpoint ω,?_,hEnd i d hi⟩
    rcases eq_endpoint_of_mem_interior_closure R.ordConnected hCl hOut with he | he
    · exact Or.inl fun r hr => he ▸ scalarAbsorbingLower_lt_coe R.isOpen hr
    · exact Or.inr fun r hr => he ▸ coe_lt_scalarAbsorbingUpper R.isOpen hr

namespace RandomInitialStageConstruction

variable {G w}
  (C : RandomInitialStageConstruction (isLower := isLower) (wall := wall) (x := x) G w)
  (hy : ∀ ω, StrictMono (y ω))

local notation "κ" => randomClock F w C.charts C.prefixes
local notation "τ" => randomLifetime F w C.charts C.prefixes
local notation "X" => randomPath F w C.charts C.prefixes
local notation "Y" => RandomInitialDualClock.path G
local notation "Lp" => randomLowerPush F w C.charts C.prefixes
local notation "Up" => randomUpperPush F w C.charts C.prefixes

include hy in
/-- The actual compact prefix clocks are stopping times, strictly below
the genuine autonomous lower lifetime. -/
theorem clock_lt_lifetime (j : ℕ) :
    ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < τ ω := by
  filter_upwards [C.lifetime_eq, RandomInitialDualClock.stageClock_strict_lt_lifetime G hy]
    with ω he h
  exact ((WithTop.coe_le_coe.mpr (randomClock_le_lower F w C.charts C.prefixes j ω)).trans_lt
    (h j)).trans_eq he.symm

/-- At every time through the local clock, the original lower coordinates
agree with the literal compact lower row. -/
theorem lower_eq_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → Y t ω = RandomInitialDualClock.raw F j t ω := by
  filter_upwards [RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hp j t ht
  exact hp j t (ht.trans ((randomClock_le_lower F w C.charts C.prefixes j ω).trans
    (RandomInitialDualClock.stageClock_le_physical F j ω)))

/-- The autonomous lower equations stopped at the actual joint clocks. -/
def lowerEquation (j : ℕ) (i : Fin (n+1)) :=
  (RandomInitialDualClock.equations F j i).scalarRestrict (κ j)
    (Eventually.of_forall (randomClock_le_lower F w C.charts C.prefixes j))

theorem lowerEquation_path (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, (C.lowerEquation j i).path t ω = Y t ω i := by
  filter_upwards [C.lower_eq_prefix] with ω hp t ht i
  change (F j i).equation.path t ω = Y t ω i
  rw [(F j i).equation_path]
  exact (congrFun (hp j t ht) i).symm

include hy in
/-- Contact of each original compact wall is preserved in the actual
patched paths, including at the selected physical endpoint. -/
theorem physicalContacts :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      (randomRawX F w C.charts C.prefixes j t ω i = randomLower F w C.charts j i ω t →
        (physicalLower w isLower i = true ∧ X t ω i = wall) ∨
          ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k) ∧
      (randomRawX F w C.charts C.prefixes j t ω i = randomUpper F w C.charts j i ω t →
        (physicalUpper w isLower i = true ∧ X t ω i = wall) ∨
          ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k) := by
  filter_upwards [C.patch,C.lower_eq_prefix] with ω hX hY j t ht i
  rw [hY j t ht, ← (hX j t ht i).1]
  exact random_contacts_are_ranked_or_physical F w C.charts C.prefixes hy
    (fun j ω i => (G i).initial_mem j ω) j ω t ht i

include hy in
/-- All local equations keep both literal regulators, their contact
measures, and the actual upper paths. -/
def upperEquation (j : ℕ) :
    SuppliedOneWallRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z))
      b w isLower wall X Y (κ j) where
  lower := randomLower F w C.charts j
  upper := randomUpper F w C.charts j
  equation := randomPrefixEquation F w C.charts C.prefixes j
  path_eq := C.patch.mono fun _ h t ht i => (h j t ht i).1
  lower_support i := by
    filter_upwards [C.physicalContacts hy,(randomPrefixEquation F w C.charts C.prefixes j i).lower_contact]
      with ω h hL
    filter_upwards [hL,ae_restrict_mem measurableSet_Iic] with t ht hκ
    exact (h j t hκ i).1 ht
  upper_support i := by
    filter_upwards [C.physicalContacts hy,(randomPrefixEquation F w C.charts C.prefixes j i).upper_contact]
      with ω h hU
    filter_upwards [hU,ae_restrict_mem measurableSet_Iic] with t ht hκ
    exact (h j t hκ i).2 ht

/-- The live carrier uses the original endpoint and actual ranked walls,
simultaneously throughout the reference process before lower killing. -/
theorem upper_live_and_incidence :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (∀ i, X t ω i ∈ insert wall I) ∧
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  filter_upwards [C.patch,C.lower_eq_prefix] with ω hp hY t ht
  obtain ⟨j,hj⟩ := (lt_randomLifetime_iff F w C.charts C.prefixes ω t).mp ht
  have hYeq := (RandomInitialDualClock.walls_eq_raw F j ω
    (hj.le.trans (randomClock_le_lower F w C.charts C.prefixes j ω))).trans (hY j t hj.le).symm
  have hBounds (i : ι) := (C.prefixes j).bounds i ω t
  have htT := hj.le.trans (randomClock_le_horizon F w C.charts C.prefixes j ω)
  refine ⟨fun i => ?_,fun i k hk => ?_,fun i k hk => ?_⟩
  · rw [← (hp j t hj.le i).1]
    exact C.charts.outer.chart_subset_state j ((C.prefixes j).domain i ω t)
  · rw [min_eq_left htT] at hBounds
    rw [← (hp j t hj.le i).1,← hYeq]
    simpa only [randomRawX,randomLower,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply]
      using (hBounds i).1
  · rw [min_eq_left htT] at hBounds
    rw [← (hp j t hj.le i).1,← hYeq]
    simpa only [randomRawX,randomUpper,InterlacingWallIndices.wall,hk,RandomInitialDualClock.wallPath_apply]
      using (hBounds i).2

include hy in
/-- The actual constructed source as the supplied-equations interface.
It is used solely to invoke the established random-start source law. -/
def toPredeathSystem (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y :=
  SuppliedOneWallPredeathSystem.of_localEquations R hNull X Y τ
    (randomLifetime_isStoppingTime F w C.charts C.prefixes)
    (Eventually.of_forall fun ω i => congrFun (randomPath_initial F w C.charts C.prefixes ω) i)
    (Eventually.of_forall (RandomInitialDualClock.path_initial G))
    (RandomInitialDualClock.path_adapted G)
    (by
      filter_upwards [C.lifetime_eq,RandomInitialDualClock.path_live_properties G hy] with ω he h t ht
      exact ⟨(h t (ht.trans_eq he)).2.1,(h t (ht.trans_eq he)).1,(h t (ht.trans_eq he)).2.2⟩)
    ((C.upper_live_and_incidence).mono fun _ h t ht => (h t ht).1)
    ((C.upper_live_and_incidence).mono fun _ h t ht => (h t ht).2)
    (by
      filter_upwards [C.lifetime_eq,randomInitial_lower_deathTrace G R hy] with ω he h d hd
      exact h d (he.symm.trans hd))
    κ C.lowerEquation C.lowerEquation_path (C.upperEquation hy)
    (fun i => C.patch.mono fun ω h j k t ht =>
      ⟨((h j t (ht.trans (min_le_left _ _)) i).2.1).trans
        ((h k t (ht.trans (min_le_right _ _)) i).2.1).symm,
      ((h j t (ht.trans (min_le_left _ _)) i).2.2).trans
        ((h k t (ht.trans (min_le_right _ _)) i).2.2).symm⟩)
    (C.clock_mono.mono fun _ hm => ⟨hm,rfl⟩)

end RandomInitialStageConstruction

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
