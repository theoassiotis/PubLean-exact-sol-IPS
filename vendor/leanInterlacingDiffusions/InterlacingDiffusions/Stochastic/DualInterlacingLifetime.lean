module

public import InterlacingDiffusions.Stochastic.DualInterlacingStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeCollision

/-! The common compact stages exhaust exactly the collision- and
physical-lifetime-killed Y row. Every clock is a genuine stopping time,
and the closed-prefix collision convention is retained at equality. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (x i)}
  (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))

theorem physicalClock_ae_monotone : ∀ᵐ ω ∂P, Monotone (fun j => physicalClock F j ω) := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).consistency_event] with ω hω j k hjk
  exact (le_physicalClock_iff F k ω _).mpr fun i =>
    (physicalClock_le F j ω i).trans (hω i j k hjk).1

theorem physicalClock_covers_before_lifetimes :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω) ↔
      ∃ j, t < physicalClock F j ω := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).consistency_event] with ω hω t
  constructor
  · intro ht
    choose j hj using fun i => ((F i).clock_lt_lifetime_coverage ω t).mp (ht i)
    let k := Finset.univ.sup j
    exact ⟨k,(lt_physicalClock_iff F k ω t).mpr fun i =>
      (hj i).trans_le (hω i (j i) k (Finset.le_sup (Finset.mem_univ i))).1⟩
  · rintro ⟨j,hj⟩ i
    exact ((F i).clock_lt_lifetime_coverage ω t).mpr
      ⟨j,(lt_physicalClock_iff F j ω t).mp hj i⟩

private theorem adjacentGapControl_le_of_gapParameter_le {δ ε : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

variable (δ : ℕ → ℝ)

theorem stageClock_ae_monotone (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc) :
    ∀ᵐ ω ∂P, Monotone (fun j => stageClock F (δ j) j ω) := by
  filter_upwards [physicalClock_ae_monotone F, path_eq_raw_on_common_prefix F]
    with ω hpc hp j k hjk
  apply le_min ((stageClock_le_physical F _ j ω).trans (hpc hjk))
  by_contra! hbad
  let u := interlacingGapExit (δ k) (raw F k) (scalarInteriorHorizon k) ω
  have huj : u < stageClock F (δ j) j ω := hbad
  have hup : u ≤ physicalClock F j ω :=
    huj.le.trans (stageClock_le_physical F _ j ω)
  have hRaw : raw F j u ω = raw F k u ω :=
    (hp j u hup).symm.trans (hp k u (hup.trans (hpc hjk)))
  have hmono : StrictMono (raw F j u ω) := by
    rw [← walls_eq_raw F (δ j) j ω huj.le]
    exact walls_strictMono F (hδ j) (hinit j) j ω u
  have hbefore := boundedClosedExitTime_before
    (interlacingGapSensor (δ j) (raw F j)) (scalarInteriorHorizon j) ω u
    (huj.trans_le (min_le_right _ _))
  have huT : u < scalarInteriorHorizon k :=
    (huj.trans_le (stageClock_le_horizon F _ j ω)).trans_le (scalarInteriorHorizon_monotone hjk)
  have htouch := boundedClosedExitTime_touch
    (interlacingGapSensor (δ k) (raw F k)) (scalarInteriorHorizon k) ω
    ((interlacingGapControl_process ℱ (δ k) _ (raw_adapted F k)
      (raw_continuous F k)).2.2.2 ω) huT
  change 0 < 1 - adjacentGapControl (δ j) (raw F j u ω) at hbefore
  change 1 - adjacentGapControl (δ k) (raw F k u ω) ≤ 0 at htouch
  rw [← hRaw] at htouch
  have hle := adjacentGapControl_le_of_gapParameter_le (hδ k) (hδm hjk) hmono
  linarith

/-- The actual lifetime as the supremum of common exhaustion clocks. Its
strict survival event is proved below to be exactly the old collision-killed
event, including when an observation is on the collision itself. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (stageClock F (δ j) j ω : WithTop ℝ≥0)

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime F δ) := by
  intro t
  have he : {ω | lifetime F δ ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (stageClock F (δ j) j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => stageClock_isStoppingTime F (δ j) j t

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime F δ ω ↔ ∃ j, t < stageClock F (δ j) j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_pos (hδ : 0 < δ 0)
    (hinit : ∀ i : Fin n, 2*δ 0 ≤ x i.succ - x i.castSucc) (ω : Ω) :
    (0 : WithTop ℝ≥0) < lifetime F δ ω :=
  (lt_lifetime_iff F δ ω 0).mpr ⟨0,stageClock_pos F hδ hinit 0 ω⟩

private theorem eventually_adjacentGaps_least
    (g : ℝ≥0 → Fin (n+1) → ℝ) (hg : Continuous g) (t : ℝ≥0)
    (hstrict : ∀ s ≤ t, StrictMono (g s)) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n, 2*δ j ≤ g s i.succ - g s i.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t, 2*δ j ≤ g s i.succ - g s i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let d (s : ℝ≥0) := g s i.succ - g s i.castSucc
    have hd : Continuous d :=
      ((continuous_apply i.succ).comp hg).sub ((continuous_apply i.castSucc).comp hg)
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hd.continuousOn
    have hspos : 0 < d s := sub_pos.mpr (hstrict s hs.2 i.castSucc_lt_succ)
    have hh : ∀ᶠ j : ℕ in atTop, δ j < d s / 2 :=
      hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj q hq
    exact (show 2*δ j ≤ d s by linarith).trans (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Exact characterization of the strict clock event on one full-probability
set, simultaneously at all observation times. -/
theorem lt_lifetime_iff_no_collision (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime F δ ω ↔
      ω ∉ collisionEvent (path F) t ∧ ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω := by
  filter_upwards [physicalClock_ae_monotone F,physicalClock_covers_before_lifetimes F,
    path_eq_raw_on_common_prefix F] with ω hmono hcover hp t
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff F δ ω t).mp ht
    have hjp : t < physicalClock F j ω := hj.trans_le (stageClock_le_physical F _ j ω)
    refine ⟨?_,(hcover t).mpr ⟨j,hjp⟩⟩
    rintro ⟨s,hs,hcoll⟩
    have hs' := hs.trans hj.le
    rw [hp j s (hs.trans hjp.le), ←walls_eq_raw F (δ j) j ω hs'] at hcoll
    exact hcoll (walls_strictMono F (hδ j) (hinit j) j ω s).injective
  · rintro ⟨hnc,hlife⟩
    obtain ⟨j,hj⟩ := (hcover t).mp hlife
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (raw F j s ω) := by
      apply strictMono_of_no_collision (fun r => raw F j r ω) (raw_continuous F j ω)
      · rw [raw_initial]
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (hδ j)).trans_le (hinit j i))
      · intro r hr
        rw [← hp j r (hr.trans (hs.trans hj.le))]
        by_contra he
        exact hnc ⟨r,hr.trans hs,he⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_adjacentGaps_least δ (fun r => raw F j r ω)
        (raw_continuous F j ω) t hstrict hδ0)
    let l := max j k
    have hjl : j ≤ l := le_max_left _ _
    have hkl : k ≤ l := le_max_right _ _
    have hl : t < physicalClock F l ω := hj.trans_le (hmono hjl)
    apply (lt_lifetime_iff F δ ω t).mpr
    refine ⟨l,lt_min hl ?_⟩
    by_contra! hq
    let u := interlacingGapExit (δ l) (raw F l) (scalarInteriorHorizon l) ω
    have hut : u ≤ t := hq
    have huT := (hut.trans_lt hl).trans_le (physicalClock_le_horizon F l ω)
    have htouch := boundedClosedExitTime_touch (interlacingGapSensor (δ l) (raw F l))
      (scalarInteriorHorizon l) ω ((interlacingGapControl_process ℱ (δ l) _
        (raw_adapted F l) (raw_continuous F l)).2.2.2 ω) huT
    have hsame : raw F l u ω = raw F j u ω :=
      (hp l u (hut.trans hl.le)).symm.trans (hp j u (hut.trans hj.le))
    change 1 - adjacentGapControl (δ l) (raw F l u ω) ≤ 0 at htouch
    rw [hsame,(adjacentGapControl_properties (δ l) (hδ l) _).2.1 (hk l hkl u hut),sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

/-- The common killing clock retains exactly the original terminal measure
of the autonomous collision-killed row. -/
theorem lifetimeCollisionKilledLaw_eq_of_clock (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc) (t : ℝ≥0) :
    ScalarStartLaw.lifetimeCollisionKilledLaw P (path F) (fun i => (F i).lifetime) t =
      Measure.map (path F t) (P.restrict {ω | (t : WithTop ℝ≥0) < lifetime F δ ω}) := by
  unfold ScalarStartLaw.lifetimeCollisionKilledLaw
  have hEvents : ((collisionEvent (path F) t)ᶜ ∩
      {ω | ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω}) =ᵐ[P]
        {ω | (t : WithTop ℝ≥0) < lifetime F δ ω} :=
    (lt_lifetime_iff_no_collision F δ hδ hδ0 hinit).mono fun _ hω => propext (hω t).symm
  rw [Measure.restrict_congr_set hEvents]

end InterlacingDiffusions.Stochastic.DualInterlacingClock
