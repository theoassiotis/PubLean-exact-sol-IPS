module

public import InterlacingDiffusions.Stochastic.FellerEntranceHitBound
public import InterlacingDiffusions.Stochastic.FellerCompactHitRestart
import Mathlib.Tactic

/-! Uniform local measure envelopes transfer across an assigned interior
anchor via the actual compact stopping times and elapsed restart. -/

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
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ} {E : ScalarInteriorExhaustion I r₀}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

private theorem kernel_le_hitAnchor_of_compact_sequence
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.kernel R (q,s) A ≤ C)
    (l u : ℕ → ℝ) (hlx : ∀ n, l n < x.val) (hxu : ∀ n, x.val < u n)
    (hlI : ∀ n, l n ∈ I) (huI : ∀ n, u n ∈ I) (hqWall : ∀ n, q.val = l n ∨ q.val = u n)
    (Q : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) (u n) x.val)
    (hReach : ∀ᵐ ω ∂P, (F.interior x).path t ω ∈ A →
      (t : WithTop ℝ≥0) < (F.interior x).lifetime ω →
      ∀ᶠ n in atTop, (Q n).exitNNReal ω ≤ t ∧ (Q n).exitLocation ω = q.val) :
    F.kernel R (x,t) A ≤ C * P ((F.interior x).hitsInteriorLevelBy q.val t) := by
  let X := F.interior x
  let V := {ω | X.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < X.lifetime ω}
  have hex (n : ℕ) := (Q n).exists_capped_exit_wall_event R (hlx n) (hxu n) hc hk
    (hlI n) (huI n) (hqWall n) t
  choose r hr D hD hCap hExact using hex
  have hHit (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ D n →
      (r n ω : WithTop ℝ≥0) < X.lifetime ω ∧ X.path (r n ω) ω = q.val := by
    filter_upwards [hExact n, compact_exit_trace_before_interior_lifetime R (hlx n) (hxu n)
      (R.ordConnected.out (hlI n) (huI n)) X (Q n)] with ω hE hTr hw
    have hl := (hE.1.mp hw).2
    rw [hE.2 hw]
    exact ⟨hTr.1, (hTr.2 _ le_rfl).symm.trans hl⟩
  have hDa (n : ℕ) : P (D n) ≤ P (X.hitsInteriorLevelBy q.val t) := by
    apply measure_mono_ae
    filter_upwards [hHit n] with ω hω hw
    exact ⟨r n ω, hCap n ω, (hω hw).1, (hω hw).2⟩
  have hDn (n : ℕ) : 1 * P (V ∩ D n) ≤ C * P (X.hitsInteriorLevelBy q.val t) := by
    rw [one_mul]
    exact (F.measure_alive_terminal_inter_stoppedHit_le R hNull x q t hA C hBnd
      (hr n) (hD n) (hCap n) (hHit n)).trans (mul_le_mul_of_nonneg_left (hDa n) bot_le)
  have hAct : P V ≤ C * P (X.hitsInteriorLevelBy q.val t) := by
    have hEvent : ∀ᵐ ω ∂P, ω ∈ V → ∀ᶠ n in atTop, ω ∈ V ∩ D n := by
      filter_upwards [hReach, ae_all_iff.mpr hExact] with ω hω hE hw
      filter_upwards [hω hw.1 hw.2] with n hn
      exact ⟨hw,(hE n).1.mpr hn⟩
    simpa only [one_mul] using mul_measure_le_of_ae_eventually hEvent hDn
  have hMeas : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  rwa [F.kernel_apply R, ScalarInteriorFamily.killedLaw, Measure.map_apply hMeas hA,
    Measure.restrict_apply (hMeas hA)]

/-- A start to the left of the designated anchor has every upper terminal
set bounded by the actual anchor's local elapsed mass bound times the
probability of its surviving hit by the observation time. -/
theorem kernel_upperSet_le_hitAnchor_mul
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (hxq : x.val < q.val) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (hAq : A ⊆ Ici q.val) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.kernel R (q,s) A ≤ C) :
    F.kernel R (x,t) A ≤ C * P ((F.interior x).hitsInteriorLevelBy q.val t) := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := F.interior x
  have hL (n : ℕ) : J.lower n ∈ I :=
    J.inside n ⟨le_rfl, ((J.lower_initial n).trans (J.upper_initial n)).le⟩
  have hn₀ (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hn₀
    R J.lower (fun _ => q.val) x.val J.lower_initial (fun _ => hxq) hL (fun _ => q.property)
  apply F.kernel_le_hitAnchor_of_compact_sequence R hNull hc hk x q t hA C hBnd
    J.lower (fun _ => q.val) J.lower_initial (fun _ => hxq) hL (fun _ => q.property) (fun _ => Or.inr rfl) Q
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    (J.lower_initial n) hxq (R.ordConnected.out (hL n) q.property) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R (J.lower_initial n) hxq hc hk
    (hL n) q.property)
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R
    (J.lower_initial n) hxq hc hk (hL n) q.property)
  filter_upwards [X.path_prefix, hTrace, hEnd, hBefore] with ω hp hTr hEn hB hω hLife
  have hqω : q.val ≤ X.path t ω := hAq hω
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

/-- The same local terminal mass transfer for a start to the right of
the separating interior anchor. -/
theorem kernel_lowerSet_le_hitAnchor_mul
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (x q : I) (hqx : q.val < x.val) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) (hAq : A ⊆ Iic q.val) (C : ℝ≥0∞)
    (hBnd : ∀ s ≤ t, F.kernel R (q,s) A ≤ C) :
    F.kernel R (x,t) A ≤ C * P ((F.interior x).hitsInteriorLevelBy q.val t) := by
  let J := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let X : ScalarInteriorFamily P B hB ℱ hBa hind a b J := F.interior x
  have hU (n : ℕ) : J.upper n ∈ I :=
    J.inside n ⟨((J.lower_initial n).trans (J.upper_initial n)).le, le_rfl⟩
  have hn₀ (N : Set Ω) (_ : MeasurableSet N) (hN : P N = 0) := hNull N hN
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hn₀
    R (fun _ => q.val) J.upper x.val (fun _ => hqx) J.upper_initial (fun _ => q.property) hU
  apply F.kernel_le_hitAnchor_of_compact_sequence R hNull hc hk x q t hA C hBnd
    (fun _ => q.val) J.upper (fun _ => hqx) J.upper_initial (fun _ => q.property) hU (fun _ => Or.inl rfl) Q
  have hTrace := ae_all_iff.mpr (fun n => compact_exit_trace_before_interior_lifetime R
    hqx (J.upper_initial n) (R.ordConnected.out q.property (hU n)) X (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R hqx (J.upper_initial n) hc hk
    q.property (hU n))
  have hBefore := ae_all_iff.mpr (fun n => (Q n).path_mem_Ioo_of_lt_exitNNReal R
    hqx (J.upper_initial n) hc hk q.property (hU n))
  filter_upwards [X.path_prefix, hTrace, hEnd, hBefore] with ω hp hTr hEn hB hω hLife
  have hqω : X.path t ω ≤ q.val := hAq hω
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
