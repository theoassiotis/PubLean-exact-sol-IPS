module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualClock
public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! Compatibility and exact killing of the autonomous random-initial row.
The joint clock kills at the first scalar death or the first collision. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialDualClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  (G : ∀ i : Fin (n+1),
    RandomInitialInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b E (fun ω => y ω i))

def prefixes (j : ℕ) (i : Fin (n+1)) := (G i).prefix_data j

set_option quotPrecheck false
local notation "F" => prefixes G

/-- The exact coordinatewise original autonomous path. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (G i).path t ω

theorem path_initial (ω : Ω) : path G 0 ω = y ω :=
  funext fun i => (G i).path_initial ω

theorem path_adapted : StronglyAdapted ℱ (path G) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => ((G i).path_adapted t).measurable).stronglyMeasurable

theorem physicalClock_ae_monotone : ∀ᵐ ω ∂P, Monotone (fun j => physicalClock F j ω) := by
  filter_upwards [ae_all_iff.mpr fun i => (G i).consistency_event] with ω hω j k hjk
  exact (le_physicalClock_iff F k ω _).mpr fun i =>
    (physicalClock_le_coordinate F j i ω).trans (hω i j k hjk).1

theorem physicalClock_covers_before_lifetimes :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ i, (t : WithTop ℝ≥0) < (G i).lifetime ω) ↔
      ∃ j, t < physicalClock F j ω := by
  filter_upwards [ae_all_iff.mpr fun i => (G i).consistency_event] with ω hω t
  constructor
  · intro ht
    choose j hj using fun i => ((G i).clock_lt_lifetime_coverage ω t).mp (ht i)
    let k := Finset.univ.sup j
    exact ⟨k,(lt_physicalClock_iff F k ω t).mpr fun i =>
      (hj i).trans_le (hω i (j i) k (Finset.le_sup (Finset.mem_univ i))).1⟩
  · rintro ⟨j,hj⟩ i
    exact ((G i).clock_lt_lifetime_coverage ω t).mpr
      ⟨j,(lt_physicalClock_iff F j ω t).mp hj i⟩

theorem path_eq_raw_on_common_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ physicalClock F j ω → path G t ω = raw F j t ω := by
  filter_upwards [ae_all_iff.mpr fun i => (G i).path_prefix] with ω hω j t ht
  exact funext fun i => hω i j t ((le_physicalClock_iff F j ω t).mp ht i)

theorem stageClock_ae_monotone (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, Monotone (fun j => stageClock F j ω) := by
  filter_upwards [physicalClock_ae_monotone G, path_eq_raw_on_common_prefix G] with ω hpc hp j k hjk
  change stageClock F j ω ≤ stageClock F k ω
  rw [stageClock_eq_min F k ω]
  apply le_min ((stageClock_le_physical F j ω).trans (hpc hjk))
  by_contra! hbad
  let u := gapExit F k ω
  have huj : u < stageClock F j ω := hbad
  have hup : u ≤ physicalClock F j ω := huj.le.trans (stageClock_le_physical F j ω)
  have hRaw : raw F j u ω = raw F k u ω :=
    (hp j u hup).symm.trans (hp k u (hup.trans (hpc hjk)))
  have hmono : StrictMono (raw F j u ω) := by
    rw [← walls_eq_raw F j ω huj.le]
    exact walls_strictMono F j ω u (hy ω) (fun i => (G i).initial_mem j ω)
  have hbefore := boundedClosedExitTime_before
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) (raw F j))
    (scalarInteriorHorizon j) ω u
    (huj.trans_le (by rw [stageClock_eq_min]; exact min_le_right _ _))
  have huT : u < scalarInteriorHorizon k :=
    (huj.trans_le (stageClock_le_horizon F j ω)).trans_le (scalarInteriorHorizon_monotone hjk)
  have htouch := boundedClosedExitTime_touch
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y k) (raw F k))
    (scalarInteriorHorizon k) ω (RandomInitialWalls.gapSensor_continuous _ _ (raw_continuous F k ω)) huT
  change 0 < 1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (raw F j u ω) at hbefore
  change 1 - adjacentGapControl (RandomInitialWalls.gapParameter y k ω) (raw F k u ω) ≤ 0 at htouch
  rw [← hRaw] at htouch
  have hle := RandomInitialWalls.adjacentGapControl_mono_at_ordered
    (RandomInitialWalls.gapParameter_pos (hy ω) k)
    (RandomInitialWalls.gapParameter_antitone (hy ω) hjk) hmono
  linarith

def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (stageClock F j ω : WithTop ℝ≥0)

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime G) := by
  intro t
  have he : {ω | lifetime G ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (stageClock F j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => stageClock_isStoppingTime F j t

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime G ω ↔ ∃ j, t < stageClock F j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_pos (hy : ∀ ω, StrictMono (y ω)) (ω : Ω) :
    (0 : WithTop ℝ≥0) < lifetime G ω :=
  (lt_lifetime_iff G ω 0).mpr
    ⟨0,stageClock_pos F 0 ω (hy ω) (fun i => (G i).initial_mem 0 ω)⟩

private theorem eventually_adjacentGaps_least
    (δ : ℕ → ℝ) (g : ℝ≥0 → Fin (n+1) → ℝ) (hg : Continuous g) (t : ℝ≥0)
    (hstrict : ∀ s ≤ t, StrictMono (g s)) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n, 2*δ j ≤ g s i.succ - g s i.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t, 2*δ j ≤ g s i.succ - g s i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let d (s : ℝ≥0) := g s i.succ - g s i.castSucc
    have hd : Continuous d := ((continuous_apply i.succ).comp hg).sub ((continuous_apply i.castSucc).comp hg)
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hd.continuousOn
    have hspos : 0 < d s := sub_pos.mpr (hstrict s hs.2 i.castSucc_lt_succ)
    have hh : ∀ᶠ j in atTop, δ j < d s / 2 := hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj q hq
    exact (show 2*δ j ≤ d s by linarith).trans (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Exact strict survival, simultaneously at all observation times. -/
theorem lt_lifetime_iff_no_collision (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime G ω ↔
      ω ∉ collisionEvent (path G) t ∧ ∀ i, (t : WithTop ℝ≥0) < (G i).lifetime ω := by
  filter_upwards [physicalClock_ae_monotone G,physicalClock_covers_before_lifetimes G,
    path_eq_raw_on_common_prefix G] with ω hmono hcover hp t
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff G ω t).mp ht
    have hjp : t < physicalClock F j ω := hj.trans_le (stageClock_le_physical F j ω)
    refine ⟨?_,(hcover t).mpr ⟨j,hjp⟩⟩
    rintro ⟨s,hs,hcoll⟩
    rw [hp j s (hs.trans hjp.le), ←walls_eq_raw F j ω (hs.trans hj.le)] at hcoll
    exact hcoll (walls_strictMono F j ω s (hy ω) (fun i => (G i).initial_mem j ω)).injective
  · rintro ⟨hnc,hlife⟩
    obtain ⟨j,hj⟩ := (hcover t).mp hlife
    have hstrict : ∀ s ≤ t, StrictMono (raw F j s ω) := by
      intro s hs
      apply strictMono_of_no_collision (fun r => raw F j r ω) (raw_continuous F j ω)
      · rw [raw_initial]
        exact hy ω
      · intro r hr
        rw [← hp j r (hr.trans (hs.trans hj.le))]
        by_contra he
        exact hnc ⟨r,hr.trans hs,he⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_adjacentGaps_least (fun m => RandomInitialWalls.gapParameter y m ω)
        (fun r => raw F j r ω) (raw_continuous F j ω) t hstrict
        (RandomInitialWalls.gapParameter_tendsto y ω))
    let l := max j k
    have hjl : j ≤ l := le_max_left _ _
    have hkl : k ≤ l := le_max_right _ _
    have hl : t < physicalClock F l ω := hj.trans_le (hmono hjl)
    apply (lt_lifetime_iff G ω t).mpr
    refine ⟨l,?_⟩
    rw [stageClock_eq_min]
    refine lt_min hl ?_
    by_contra! hq
    let u := gapExit F l ω
    have hut : u ≤ t := hq
    have huT := (hut.trans_lt hl).trans_le (physicalClock_le_horizon F l ω)
    have htouch := boundedClosedExitTime_touch
      (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y l) (raw F l))
      (scalarInteriorHorizon l) ω (RandomInitialWalls.gapSensor_continuous _ _ (raw_continuous F l ω)) huT
    have hsame : raw F l u ω = raw F j u ω :=
      (hp l u (hut.trans hl.le)).symm.trans (hp j u (hut.trans hj.le))
    change 1 - adjacentGapControl (RandomInitialWalls.gapParameter y l ω) (raw F l u ω) ≤ 0 at htouch
    rw [hsame,(adjacentGapControl_properties _ (RandomInitialWalls.gapParameter_pos (hy ω) l) _).2.1
      (hk l hkl u hut),sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

theorem lifetimeCollisionKilledLaw_eq_of_clock (hy : ∀ ω, StrictMono (y ω)) (t : ℝ≥0) :
    ScalarStartLaw.lifetimeCollisionKilledLaw P (path G) (fun i => (G i).lifetime) t =
      Measure.map (path G t) (P.restrict {ω | (t : WithTop ℝ≥0) < lifetime G ω}) := by
  unfold ScalarStartLaw.lifetimeCollisionKilledLaw
  have hEvents : ((collisionEvent (path G) t)ᶜ ∩
      {ω | ∀ i, (t : WithTop ℝ≥0) < (G i).lifetime ω}) =ᵐ[P]
        {ω | (t : WithTop ℝ≥0) < lifetime G ω} :=
    (lt_lifetime_iff_no_collision G hy).mono fun _ hω => propext (hω t).symm
  rw [Measure.restrict_congr_set hEvents]

end InterlacingDiffusions.Stochastic.RandomInitialDualClock
