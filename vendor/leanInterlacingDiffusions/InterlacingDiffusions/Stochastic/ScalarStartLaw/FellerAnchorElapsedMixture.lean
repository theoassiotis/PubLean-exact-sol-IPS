module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAnchorMass
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerStoppedHitMix
public import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic

/-! The actual surviving observation beyond an interior anchor is an
exact subprobability mixture of the anchor's killed rows. The mixture
comes from the stabilized finite compact exit events and elapsed clocks. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ} {E : ScalarInteriorExhaustion I r₀}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hNull

private theorem exists_elapsedMix_of_compact_sequence
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (t : ℝ≥0)
    (U : Set ℝ) (l u : ℕ → ℝ) (hL : Antitone l) (hU : Monotone u)
    (hlx : ∀ n, l n < x.val) (hxu : ∀ n, x.val < u n)
    (hlI : ∀ n, l n ∈ I) (huI : ∀ n, u n ∈ I) (hqWall : ∀ n, q.val = l n ∨ q.val = u n)
    (Q : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) (u n) x.val)
    (hReach : ∀ᵐ ω ∂P, (F.interior x).path t ω ∈ U →
      (t : WithTop ℝ≥0) < (F.interior x).lifetime ω →
      ∀ᶠ n in atTop, (Q n).exitNNReal ω ≤ t ∧ (Q n).exitLocation ω = q.val) :
    ∃ η : Measure ℝ≥0, η univ ≤ P ((F.interior x).hitsInteriorLevelBy q.val t) ∧
      η (Ioi t) = 0 ∧ ∀ A ⊆ U, MeasurableSet A →
        F.kernel R (x,t) A = ∫⁻ s, F.kernel R (q,s) A ∂η := by
  classical
  let X := F.interior x
  have hex (n : ℕ) := (Q n).exists_capped_exit_wall_event R (hlx n) (hxu n) hc hk
    (hlI n) (huI n) (hqWall n) t
  choose r hr D hD hCap hExact using hex
  have hDm (n : ℕ) : MeasurableSet (D n) := (hr n).measurableSpace_le _ (hD n)
  have hrm (n : ℕ) : Measurable (r n) := stopping_time_nnreal_measurable (hr n)
  have hTrace (n : ℕ) := compact_exit_trace_before_interior_lifetime R (hlx n) (hxu n)
    (R.ordConnected.out (hlI n) (huI n)) X (Q n)
  have hHit (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ D n →
      (r n ω : WithTop ℝ≥0) < X.lifetime ω ∧ X.path (r n ω) ω = q.val := by
    filter_upwards [hExact n, hTrace n] with ω hE hTr hw
    have hl := (hE.1.mp hw).2
    rw [hE.2 hw]
    exact ⟨hTr.1, (hTr.2 _ le_rfl).symm.trans hl⟩
  have hBefore (n : ℕ) :=
    (Q n).path_mem_Ioo_of_lt_exitNNReal R (hlx n) (hxu n) hc hk (hlI n) (huI n)
  have hWall (n : ℕ) := (Q n).exitLocation_endpoints R (hlx n) (hxu n) hc hk (hlI n) (huI n)
  have hStable : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → ω ∈ D n → ω ∈ D m ∧ r m ω = r n ω := by
    filter_upwards [ae_all_iff.mpr hExact,ae_all_iff.mpr hTrace,ae_all_iff.mpr hBefore,
      ae_all_iff.mpr hWall] with ω hE hTr hB hW n m hnm hn
    let τ (j : ℕ) := (Q j).exitNNReal ω
    have hnExit : τ n ≤ t ∧ (Q n).exitLocation ω = q.val := (hE n).1.mp hn
    have hnPath : X.path (τ n) ω = q.val := ((hTr n).2 _ le_rfl).symm.trans hnExit.2
    have hmle : τ m ≤ τ n := by
      apply le_of_not_gt
      intro hlt
      have hIn := hB m _ hlt
      rw [(hTr m).2 _ hlt.le, hnPath] at hIn
      rcases hqWall m with h | h
      · exact (ne_of_lt hIn.1) h.symm
      · exact (ne_of_lt hIn.2) h
    have hnle : τ n ≤ τ m := by
      apply le_of_not_gt
      intro hlt
      have hIn := hB n _ hlt
      rw [(hTr n).2 _ hlt.le, ← (hTr m).2 _ le_rfl] at hIn
      change (Q m).exitLocation ω ∈ Ioo (l n) (u n) at hIn
      rcases hW m with h | h
      · rw [h] at hIn
        exact (not_lt_of_ge (hL hnm)) hIn.1
      · rw [h] at hIn
        exact (not_lt_of_ge (hU hnm)) hIn.2
    have hEq := le_antisymm hmle hnle
    have hmPath : (Q m).exitLocation ω = q.val := by
      change (Q m).path (τ m) ω = q.val
      rw [(hTr m).2 _ le_rfl]
      change X.path (τ m) ω = q.val
      rw [hEq,hnPath]
    have hm : ω ∈ D m := (hE m).1.mpr ⟨hmle.trans hnExit.1,hmPath⟩
    exact ⟨hm,((hE m).2 hm).trans (hEq.trans ((hE n).2 hn).symm)⟩
  let D₀ := ⋃ n, D n
  have hD₀m : MeasurableSet D₀ := MeasurableSet.iUnion hDm
  let w (ω : Ω) := (⨆ n, (D n).indicator (fun y => (r n y : ℝ≥0∞)) ω).toNNReal
  have hwm : Measurable w := ENNReal.measurable_toNNReal.comp
    (Measurable.iSup fun n => (ENNReal.continuous_coe.measurable.comp (hrm n)).indicator (hDm n))
  have hwEq : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ D n → w ω = r n ω := by
    filter_upwards [hStable] with ω hS n hn
    have hh : (⨆ j, (D j).indicator (fun y => (r j y : ℝ≥0∞)) ω) = (r n ω : ℝ≥0∞) := by
      apply le_antisymm
      · apply iSup_le
        intro j
        by_cases hj : ω ∈ D j
        · rw [Set.indicator_of_mem hj]
          rcases le_total n j with h | h
          · rw [(hS n j h hn).2]
          · rw [(hS j n h hj).2]
        · rw [Set.indicator_of_notMem hj]
          exact bot_le
      · have h := le_iSup (fun j => (D j).indicator (fun y => (r j y : ℝ≥0∞)) ω) n
        rwa [Set.indicator_of_mem hn] at h
    simp only [w,hh,ENNReal.toNNReal_coe]
  let s (ω : Ω) := t-w ω
  have hsm : Measurable s := measurable_const.sub hwm
  let η := Measure.map s (P.restrict D₀)
  have hMass : η univ ≤ P (X.hitsInteriorLevelBy q.val t) := by
    rw [Measure.map_apply hsm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hHit] with ω hH hω
    obtain ⟨n,hn⟩ := mem_iUnion.mp hω
    exact ⟨r n ω,hCap n ω,(hH n hn).1,(hH n hn).2⟩
  have hTail : η (Ioi t)=0 := by
    rw [Measure.map_apply hsm measurableSet_Ioi]
    suffices s ⁻¹' Ioi t = ∅ by rw [this,measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro ω h
    change t < t-w ω at h
    exact (not_lt_of_ge tsub_le_self) h
  refine ⟨η,hMass,hTail,?_⟩
  intro A hAU hA
  let V := {ω | X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω}
  have hPath : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hVm : MeasurableSet V := (hPath hA).inter
    (measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable')
  have hVn : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ V ∩ D n ↔ ω ∈ V := by
    filter_upwards [hReach,ae_all_iff.mpr hExact] with ω hR hE
    by_cases hω : ω ∈ V
    · filter_upwards [hR (hAU hω.1) hω.2] with n hn
      exact ⟨And.left,fun h => ⟨h,(hE n).1.mpr hn⟩⟩
    · exact Eventually.of_forall fun _ => ⟨And.left,fun h => (hω h).elim⟩
  have hLeft := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hVm
    (fun n => hVm.inter (hDm n)) hVn
  let K (s₀ : ℝ≥0) := F.kernel R (q,s₀) A
  have hKm : Measurable K := ((F.kernel R).measurable_coe hA).comp (measurable_const.prodMk measurable_id)
  have hKb (s₀ : ℝ≥0) : K s₀ ≤ 1 := (measure_mono (subset_univ A)).trans (F.kernel_mass_le_one R (q,s₀))
  have hRight : Tendsto (fun n => ∫⁻ ω in D n, K (t-r n ω) ∂P) atTop
      (𝓝 (∫⁻ ω in D₀, K (s ω) ∂P)) := by
    simp_rw [← lintegral_indicator (hDm _), ← lintegral_indicator hD₀m]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => (hKm.comp (measurable_const.sub (hrm n))).indicator (hDm n))
      (fun n => ae_of_all _ fun ω => ?_) (by simp) ?_
    · by_cases hω : ω ∈ D n
      · rw [Set.indicator_of_mem hω]
        exact hKb _
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    · filter_upwards [hStable,hwEq] with ω hS hW
      apply Tendsto.congr' _ tendsto_const_nhds
      by_cases hω : ω ∈ D₀
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hω
        filter_upwards [eventually_ge_atTop j] with n hn
        have hdn := (hS j n hn hj).1
        rw [Set.indicator_of_mem hω,Set.indicator_of_mem hdn, show s ω = t-r n ω from congrArg (t-·) (hW n hdn)]
      · exact Eventually.of_forall fun n => by
          have hn : ω ∉ D n := fun hn => hω (mem_iUnion.mpr ⟨n,hn⟩)
          simp only [Set.indicator_of_notMem hω,Set.indicator_of_notMem hn]
  have hStep (n : ℕ) : P (V ∩ D n) = ∫⁻ ω in D n, K (t-r n ω) ∂P :=
    F.measure_alive_terminal_inter_stoppedHit_eq_elapsed_mix R hNull x q t hA (hr n) (hD n) (hCap n) (hHit n)
  have hEq : P V = ∫⁻ ω in D₀, K (s ω) ∂P :=
    tendsto_nhds_unique hLeft (by simpa only [hStep] using hRight)
  have hAct : F.kernel R (x,t) A = P V := by
    rw [F.kernel_apply R, ScalarInteriorFamily.killedLaw, Measure.map_apply hPath hA,
      Measure.restrict_apply (hPath hA)]
    rfl
  rw [hAct,hEq,lintegral_map hKm hsm]

/-- Exact elapsed kernel mixture above a fixed interior anchor. -/
theorem exists_kernel_upperSet_eq_hitAnchor_elapsedMix
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (hxq : x.val < q.val) (t : ℝ≥0) :
    ∃ η : Measure ℝ≥0, η univ ≤ P ((F.interior x).hitsInteriorLevelBy q.val t) ∧
      η (Ioi t) = 0 ∧ ∀ A ⊆ Ici q.val, MeasurableSet A →
        F.kernel R (x,t) A = ∫⁻ s, F.kernel R (q,s) A ∂η := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := F.interior x
  have hL (n : ℕ) : J.lower n ∈ I :=
    J.inside n ⟨le_rfl, ((J.lower_initial n).trans (J.upper_initial n)).le⟩
  have hn₀ (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hn₀
    R J.lower (fun _ => q.val) x.val J.lower_initial (fun _ => hxq) hL (fun _ => q.property)
  apply F.exists_elapsedMix_of_compact_sequence R hNull hc hk x q t (Ici q.val)
    J.lower (fun _ => q.val) J.lower_antitone monotone_const J.lower_initial (fun _ => hxq) hL (fun _ => q.property) (fun _ => Or.inr rfl) Q
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    (J.lower_initial n) hxq (R.ordConnected.out (hL n) q.property) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R (J.lower_initial n) hxq hc hk
    (hL n) q.property)
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R
    (J.lower_initial n) hxq hc hk (hL n) q.property)
  filter_upwards [X.path_prefix, hTrace, hEnd, hBefore] with ω hp hTr hEn hB hω hLife
  have hqω : q.val ≤ X.path t ω := hω
  obtain ⟨j,hj⟩ := (X.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hAbove (s : ℝ≥0) (hst : s ≤ t) : J.lower n < X.path s ω := by
    apply (J.lower_antitone hn).trans_lt
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before (scalarInteriorSensor (X.prefix_data j).path
      (J.lower j) (J.upper j)) (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).1
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).2
    rw [(hTr n).2 t hlt.le] at h
    exact (not_lt_of_ge hqω) h
  refine ⟨he, (hEn n).resolve_left fun hl => ?_⟩
  have h := hAbove ((Q n).exitNNReal ω) he
  rw [← (hTr n).2 _ le_rfl] at h
  change J.lower n < (Q n).exitLocation ω at h
  rw [hl] at h
  exact (lt_irrefl _) h

/-- Exact elapsed kernel mixture below a fixed interior anchor. -/
theorem exists_kernel_lowerSet_eq_hitAnchor_elapsedMix
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (hqx : q.val < x.val) (t : ℝ≥0) :
    ∃ η : Measure ℝ≥0, η univ ≤ P ((F.interior x).hitsInteriorLevelBy q.val t) ∧
      η (Ioi t) = 0 ∧ ∀ A ⊆ Iic q.val, MeasurableSet A →
        F.kernel R (x,t) A = ∫⁻ s, F.kernel R (q,s) A ∂η := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := F.interior x
  have hU (n : ℕ) : J.upper n ∈ I :=
    J.inside n ⟨((J.lower_initial n).trans (J.upper_initial n)).le, le_rfl⟩
  have hn₀ (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hn₀
    R (fun _ => q.val) J.upper x.val (fun _ => hqx) J.upper_initial (fun _ => q.property) hU
  apply F.exists_elapsedMix_of_compact_sequence R hNull hc hk x q t (Iic q.val)
    (fun _ => q.val) J.upper antitone_const J.upper_monotone (fun _ => hqx) J.upper_initial (fun _ => q.property) hU (fun _ => Or.inl rfl) Q
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    hqx (J.upper_initial n) (R.ordConnected.out q.property (hU n)) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R hqx (J.upper_initial n) hc hk
    q.property (hU n))
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R
    hqx (J.upper_initial n) hc hk q.property (hU n))
  filter_upwards [X.path_prefix, hTrace, hEnd, hBefore] with ω hp hTr hEn hB hω hLife
  have hqω : X.path t ω ≤ q.val := hω
  obtain ⟨j,hj⟩ := (X.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hBelow (s : ℝ≥0) (hst : s ≤ t) : X.path s ω < J.upper n := by
    apply lt_of_lt_of_le ?_ (J.upper_monotone hn)
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before (scalarInteriorSensor (X.prefix_data j).path
      (J.lower j) (J.upper j)) (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).2
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).1
    rw [(hTr n).2 t hlt.le] at h
    exact (not_lt_of_ge hqω) h
  refine ⟨he, (hEn n).resolve_right fun hu => ?_⟩
  have h := hBelow ((Q n).exitNNReal ω) he
  rw [← (hTr n).2 _ le_rfl] at h
  change (Q n).exitLocation ω < J.upper n at h
  rw [hu] at h
  exact (lt_irrefl _) h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
