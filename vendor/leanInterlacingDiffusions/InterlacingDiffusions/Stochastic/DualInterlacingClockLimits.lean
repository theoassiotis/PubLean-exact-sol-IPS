module

public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime
public import InterlacingDiffusions.Analysis.ScalarDiffusionEndpoint

/-! Exact observation-clock limits of the autonomous Y row. Live
observations are eventually reached. At a finite interior collision an
actual pair collapses, while a physical death retains the extended-real
trace of the dying scalar coordinate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (x i)}
  (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))
  (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hinit : ∀ j (i : Fin n), 2*δ j ≤ x i.succ - x i.castSucc)

theorem lifetime_le_coordinate (ω : Ω) (i : Fin (n+1)) :
    lifetime F δ ω ≤ (F i).lifetime ω := by
  refine iSup_le fun j => (WithTop.coe_le_coe.mpr (stageClock_le_coordinate F _ j ω i)).trans ?_
  exact le_iSup (fun j => ((F i).clock j ω : WithTop ℝ≥0)) j

include hδ hδ0 hinit in
theorem stageClock_strict_lt_lifetime :
    ∀ᵐ ω ∂P, ∀ j, (stageClock F (δ j) j ω : WithTop ℝ≥0) < lifetime F δ ω := by
  filter_upwards [lt_lifetime_iff_no_collision F δ hδ hδ0 hinit, path_eq_raw_on_common_prefix F,
    ae_all_iff.mpr fun i => (F i).clock_strict_lt_lifetime] with ω hs hp hphys j
  apply (hs _).mpr
  refine ⟨?_,fun i =>
    (WithTop.coe_le_coe.mpr (stageClock_le_coordinate F _ j ω i)).trans_lt (hphys i j)⟩
  rintro ⟨r,hr,hno⟩
  have heq := (hp j r (hr.trans (stageClock_le_physical F _ j ω))).trans
    (walls_eq_raw F (δ j) j ω hr).symm
  exact hno (heq.symm ▸ (walls_strictMono F (hδ j) (hinit j) j ω r).injective)

include hδ hδm hδ0 hinit in
theorem stageClock_tendsto_finite_lifetime :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime F δ ω = (u : WithTop ℝ≥0) →
      Tendsto (fun j => stageClock F (δ j) j ω) atTop (𝓝[<] u) := by
  filter_upwards [stageClock_ae_monotone F δ hδ hδm hinit,
    stageClock_strict_lt_lifetime F δ hδ hδ0 hinit] with ω hmono hstrict u hu
  have hlt (j : ℕ) : stageClock F (δ j) j ω < u :=
    WithTop.coe_lt_coe.mp ((hstrict j).trans_eq hu)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,Eventually.of_forall hlt⟩
  · intro r hr
    have hr' : (r : WithTop ℝ≥0) < lifetime F δ ω := (WithTop.coe_lt_coe.mpr hr).trans_eq hu.symm
    obtain ⟨j,hj⟩ := (lt_lifetime_iff F δ ω r).mp hr'
    exact eventually_atTop.mpr ⟨j,fun k hjk => hj.trans_le (hmono hjk)⟩
  · intro r hr
    exact Eventually.of_forall fun j => (hlt j).trans hr

include hδ hδm hinit in
theorem eventually_observe_live :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < lifetime F δ ω →
      ∀ᶠ j : ℕ in atTop, T < stageClock F (δ j) j ω ∧
        raw F j (min T (stageClock F (δ j) j ω)) ω = path F T ω := by
  filter_upwards [stageClock_ae_monotone F δ hδ hδm hinit, path_eq_raw_on_common_prefix F]
    with ω hmono hp T hT
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F δ ω T).mp hT
  refine eventually_atTop.mpr ⟨j,fun k hjk => ?_⟩
  have hk := hj.trans_le (hmono hjk)
  refine ⟨hk,?_⟩
  rw [min_eq_left hk.le]
  exact (hp k T (hk.le.trans (stageClock_le_physical F _ k ω))).symm

include hδ hδ0 hinit in
theorem not_injective_at_interior_death :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, lifetime F δ ω = (u : WithTop ℝ≥0) →
      (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ¬ Function.Injective (path F u ω) := by
  filter_upwards [lt_lifetime_iff_no_collision F δ hδ hδ0 hinit] with ω he u hu hphys
  have hcoll : ω ∈ collisionEvent (path F) u := by
    by_contra hc
    exact (lt_irrefl (_ : WithTop ℝ≥0)) (((he u).mpr ⟨hc,hphys⟩).trans_eq hu)
  obtain ⟨s,hs,hsno⟩ := hcoll
  have hsu : s = u := by
    apply le_antisymm hs
    by_contra! hbad
    have hS : (s : WithTop ℝ≥0) < lifetime F δ ω :=
      (WithTop.coe_lt_coe.mpr hbad).trans_eq hu.symm
    exact ((he s).mp hS).1 ⟨s,le_rfl,hsno⟩
  simpa only [hsu] using hsno

include hδ hδm hδ0 hinit in
theorem tendsto_gap_zero_at_interior_death :
    ∀ᵐ ω ∂P, ∀ u T : ℝ≥0, u ≤ T → lifetime F δ ω = (u : WithTop ℝ≥0) →
      (∀ i, (u : WithTop ℝ≥0) < (F i).lifetime ω) →
      ∃ i k : Fin (n+1), i ≠ k ∧
        Tendsto (fun j => dist (raw F j (min T (stageClock F (δ j) j ω)) ω i)
          (raw F j (min T (stageClock F (δ j) j ω)) ω k)) atTop (𝓝 0) := by
  filter_upwards [stageClock_tendsto_finite_lifetime F δ hδ hδm hδ0 hinit,
    stageClock_strict_lt_lifetime F δ hδ hδ0 hinit,
    not_injective_at_interior_death F δ hδ hδ0 hinit,
    physicalClock_covers_before_lifetimes F, path_eq_raw_on_common_prefix F]
    with ω hcl hlt hinj hcover hp u T huT hu hphys
  have hn := hinj u hu hphys
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,k,heq,hne⟩ := hn
  refine ⟨i,k,hne,?_⟩
  obtain ⟨m,hm⟩ := (hcover u).mp hphys
  have hequ : raw F m u ω i = raw F m u ω k := by rw [← hp m u hm.le,heq]
  let g (s : ℝ≥0) := dist (raw F m s ω i) (raw F m s ω k)
  have hg : Continuous g := ((continuous_apply i).comp (raw_continuous F m ω)).dist
    ((continuous_apply k).comp (raw_continuous F m ω))
  have hgu : g u = 0 := by simp [g,hequ]
  have h := hg.tendsto u |>.comp ((hcl u hu).mono_right nhdsWithin_le_nhds)
  rw [hgu] at h
  apply h.congr'
  apply Eventually.of_forall
  intro j
  let s := stageClock F (δ j) j ω
  have hsu : s ≤ u := (WithTop.coe_lt_coe.mp ((hlt j).trans_eq hu)).le
  have hsT : s ≤ T := hsu.trans huT
  have hY : raw F m s ω = raw F j s ω := (hp m s (hsu.trans hm.le)).symm.trans
    (hp j s (stageClock_le_physical F _ j ω))
  simp only [Function.comp_def,g,s,min_eq_right hsT,hY]

include hδ hδm hδ0 hinit in
theorem tendsto_coordinate_endpoint_at_physical_death
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ u T : ℝ≥0, u ≤ T → lifetime F δ ω = (u : WithTop ℝ≥0) →
      ∀ i, (F i).lifetime ω = (u : WithTop ℝ≥0) →
      (F i).endpoint ω ∈ closure (((↑) : ℝ → EReal) '' I) ∧
      (F i).endpoint ω ∉ (((↑) : ℝ → EReal) '' I) ∧
      Tendsto (fun j => (raw F j (min T (stageClock F (δ j) j ω)) ω i : EReal))
        atTop (𝓝 ((F i).endpoint ω)) := by
  filter_upwards [stageClock_tendsto_finite_lifetime F δ hδ hδm hδ0 hinit,
    stageClock_strict_lt_lifetime F δ hδ hδ0 hinit,
    path_eq_raw_on_common_prefix F,
    ae_all_iff.mpr fun i => (F i).finite_lifetime_tendsto_endpoint hNull R,
    ae_all_iff.mpr fun i => (F i).finite_lifetime_endpoint_boundary hNull R]
    with ω hcl hlt hp ht hb u T huT hu i hi
  refine ⟨(hb i u hi).1,(hb i u hi).2,?_⟩
  apply ((ht i u hi).comp (hcl u hu)).congr'
  apply Eventually.of_forall
  intro j
  let s := stageClock F (δ j) j ω
  have hsu : s ≤ u := (WithTop.coe_lt_coe.mp ((hlt j).trans_eq hu)).le
  have hsT : s ≤ T := hsu.trans huT
  have heq := congrFun (hp j s (stageClock_le_physical F _ j ω)) i
  change ((F i).path s ω : EReal) = (raw F j (min T s) ω i : EReal)
  rw [min_eq_right hsT]
  exact congrArg (fun r : ℝ => (r : EReal)) heq

end InterlacingDiffusions.Stochastic.DualInterlacingClock
