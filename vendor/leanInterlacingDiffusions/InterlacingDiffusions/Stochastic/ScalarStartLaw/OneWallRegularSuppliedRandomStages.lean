module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomGeometry

/-! The actual localization of a supplied regular system with an initially
random lower row. The artificial upper cutoffs are cofinal strictly before
the genuine lower lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall c : ℝ} {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y)
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i))

local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "qY" => RandomInitialDualClock.stageSensor F
local notation "maskL" => physicalLower w isLower
local notation "maskU" => physicalUpper w isLower

/-- The lower launch is the genuine lower row on the closed stage. Each
upper prefix is selected from the supplied local equations on that stage. -/
structure SuppliedRandomStageConstruction where
  prefixes : ∀ j, SuppliedOneWallRankedReflectedPrefix P (fun i => B (.inl i))
    (fun i => hB (.inl i)) ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun r => Real.sqrt (2*a r)) b w isLower wall S.upper S.lower (τY j)
  lower_eq : ∀ j, ∀ᵐ ω ∂P, (τY j ω : WithTop ℝ≥0) < S.lifetime ω ∧
    ∀ t ≤ τY j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω
  lifetime_eq : S.lifetime =ᵐ[P] RandomInitialDualClock.lifetime G

omit [Fintype ι] [Nonempty ι] in
theorem exists_suppliedRandomStageConstruction (hy : ∀ ω, StrictMono (y ω))
    (hNull₀ : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ z ∈ I, ∀ z' ∈ I, z ≠ z' →
      (Real.sqrt (a z) - Real.sqrt (a z'))^2 ≤ ρ |z-z'|) :
    Nonempty (SuppliedRandomStageConstruction S G) := by
  have hAgree := (ScalarStartLaw.predeathLowerLifetime_eq_reference_of_equations G
    S.lower S.lower_adapted S.lifetime S.lifetime_isStoppingTime S.lower_initial hy hNull₀
    S.lower_live S.lower_death S.lower_prefix hρ 2 L (sqrt_two_noise_bound hNoise) hb).2
  have hStages (j : ℕ) : ∀ᵐ ω ∂P, (τY j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ τY j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω := by
    filter_upwards [hAgree,RandomInitialDualClock.stageClock_strict_lt_lifetime G hy,
      RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω h hlt hp
    have hj := (hlt j).trans_eq h.1.symm
    exact ⟨hj,fun t ht => (h.2 t ((WithTop.coe_le_coe.mpr ht).trans_lt hj)).trans
      (hp j t (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω)))⟩
  refine ⟨⟨fun j => ?_,hStages,hAgree.mono fun _ h => h.1⟩⟩
  exact Classical.choice (S.upper_prefix (τY j) (RandomInitialDualClock.stageClock_isStoppingTime F j)
    ⟨scalarInteriorHorizon j,RandomInitialDualClock.stageClock_le_horizon F j⟩
    ((hStages j).mono fun _ h => h.1))

namespace SuppliedRandomStageConstruction

variable {S G} (A : SuppliedRandomStageConstruction S G)
  (C : CommonLowerCharts n isLower wall E x)

/-- The supplied upper coordinate prefix before its artificial cutoffs. -/
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((A.prefixes j).equation i).path t ω

omit [Nonempty ι] in
theorem rawX_adapted (j : ℕ) : StronglyAdapted ℱ (A.rawX j) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (((A.prefixes j).equation i).adapted t).measurable).stronglyMeasurable

omit [Nonempty ι] in
theorem rawX_ae_continuous (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => A.rawX j t ω) := by
  filter_upwards [Filter.eventually_all.mpr fun i => ((A.prefixes j).equation i).continuous_path] with ω h
  exact continuous_pi h

/-- The actual artificial-boundary sensor, with the physical wall omitted. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (qY j t ω) (regularWallVectorSensor maskL maskU (C.inner.lower j) (C.inner.upper j) (A.rawX j t ω))

def clock (j : ℕ) : Ω → ℝ≥0 :=
  regularWallCompactClock maskL maskU (qY j) (scalarInteriorHorizon j)
    (C.inner.lower j) (C.inner.upper j) (A.rawX j)

theorem clock_le_lower (j : ℕ) (ω : Ω) : A.clock C j ω ≤ τY j ω :=
  regularWallCompactClock_le_wall maskL maskU (qY j) (scalarInteriorHorizon j)
    (C.inner.lower j) (C.inner.upper j) (A.rawX j) ω

theorem clock_le_horizon (j : ℕ) (ω : Ω) : A.clock C j ω ≤ scalarInteriorHorizon j :=
  (A.clock_le_lower C j ω).trans (RandomInitialDualClock.stageClock_le_horizon F j ω)

theorem clock_lt_lifetime (j : ℕ) : ∀ᵐ ω ∂P, (A.clock C j ω : WithTop ℝ≥0) < S.lifetime ω :=
  (A.lower_eq j).mono fun ω h => (WithTop.coe_le_coe.mpr (A.clock_le_lower C j ω)).trans_lt h.1

theorem sensor_adapted (j : ℕ) : StronglyAdapted ℱ (A.sensor C j) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((RandomInitialDualClock.stageSensor_adapted F j t).prodMk
      ((regularWallVectorSensor_continuous maskL maskU _ _).comp_stronglyMeasurable (A.rawX_adapted j t)))

theorem sensor_ae_continuous (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => A.sensor C j t ω) :=
  (A.rawX_ae_continuous j).mono fun ω h => (RandomInitialDualClock.stageSensor_continuous F j ω).min
    ((regularWallVectorSensor_continuous maskL maskU _ _).comp h)

omit [Fintype ι] [Nonempty ι] in
theorem rawX_eq_upper_on_lower_prefix (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ τY j ω, A.rawX j t ω = S.upper t ω :=
  ((A.prefixes j).path_eq).mono fun _ h t ht => funext (h t ht)

/-- An adapted representative agrees with the literal artificial clock
almost surely. This retains the closed cutoff used by the local equations. -/
theorem exists_clock_stoppingTime (j : ℕ)
    (hNull₀ : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) ∧
      (∀ ω, r ω ≤ scalarInteriorHorizon j) ∧ r =ᵐ[P] A.clock C j := by
  obtain ⟨q,hqa,_,hq⟩ := exists_continuous_adapted_initial_repair ℱ hNull₀
    (A.sensor C j 0) (A.sensor_adapted C j 0)
    (A.sensor C j) (A.sensor_adapted C j) (A.sensor_ae_continuous C j) (EventuallyEq.rfl)
  let Q : ℝ≥0 → Ω → ℝ := fun t ω => q ω t
  refine ⟨boundedClosedExitTime Q (scalarInteriorHorizon j),
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ Q hqa (fun ω => (q ω).continuous) _,
    boundedClosedExitTime_le Q _, ?_⟩
  filter_upwards [hq] with ω h
  change boundedClosedExitTime Q (scalarInteriorHorizon j) ω =
    boundedClosedExitTime (A.sensor C j) (scalarInteriorHorizon j) ω
  unfold boundedClosedExitTime
  simp only [Q,h]

/-- Every deterministic time strictly before the actual lower death
eventually lies strictly before all actual joint compact cutoffs. -/
theorem clock_eventually_covers (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      ∀ᶠ j in atTop, t < A.clock C j ω := by
  filter_upwards [A.lifetime_eq,RandomInitialDualClock.stageClock_ae_monotone G hy,
    ae_all_iff.mpr A.rawX_eq_upper_on_lower_prefix,
    ae_all_iff.mpr A.rawX_ae_continuous,S.upper_live,S.lower_live,S.ranked_incidence]
    with ω hLife hm hRaw hC hX hY hRank t ht
  obtain ⟨k,hk⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp (ht.trans_eq hLife)
  have hYcover : ∀ᶠ j in atTop, t < τY j ω :=
    (eventually_ge_atTop k).mono fun j hj => hk.trans_le (hm hj)
  have hCont : ContinuousOn (fun s => S.upper s ω) (Icc 0 t) :=
    (hC k).continuousOn.congr fun s hs => (hRaw k s (hs.2.trans hk.le)).symm
  have hLive (s : ℝ≥0) (hs : s ≤ t) := (WithTop.coe_le_coe.mpr hs).trans_lt ht
  have hMargins := C.eventually_artificialMargins (pL := maskL) (pU := maskU) hCont
    (fun s hs => hX s (hLive s hs)) ?_ ?_
  · filter_upwards [hYcover,hMargins] with j hj hjm
    apply regularWallCompactClock_lt_of_before_wall_and_artificial_margins
      (RandomInitialDualClock.stageSensor_continuous F j ω) (hC j) hj
    intro s hs i
    rw [hRaw j s (hs.trans hj.le)]
    exact hjm s hs i
  · intro s hs i hSide hp
    cases hw : w.lower i with
    | none => simp [physicalLower,hSide,hw] at hp
    | some k =>
        have hWall := C.wall_side _ ((hY s (hLive s hs)).1 k)
        exact (by simpa only [hSide,ite_true] using hWall : wall < S.lower s ω k).trans_le
          ((hRank s (hLive s hs)).1 i k hw)
  · intro s hs i hSide hp
    cases hw : w.upper i with
    | none => simp [physicalUpper,hSide,hw] at hp
    | some k =>
        have hWall := C.wall_side _ ((hY s (hLive s hs)).1 k)
        apply ((hRank s (hLive s hs)).2 i k hw).trans_lt
        simpa only [hSide,Bool.false_eq_true,ite_false] using hWall

end SuppliedRandomStageConstruction

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
