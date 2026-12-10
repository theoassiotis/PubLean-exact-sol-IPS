module

public import InterlacingDiffusions.Stochastic.FellerEndpoint
public import InterlacingDiffusions.Stochastic.CompactExitScaleBoundaryTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Actual first-level-hit bounds on the lifetime diffusion obtained from
source-local truncated Dynkin and same-basis compact physical exits. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

namespace ScalarCompactHorizonFamily

variable {l u : ℝ} (Q : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

private theorem measure_stopped_time_point_mul_le_of_unit_generator
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    (hl : l ∈ I) (hu : u ∈ I)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I) (hg₀ : ∀ z ∈ I, 0 ≤ g z)
    (hLg : ∀ z ∈ I, scalarDiffusionGenerator a b g z = 1)
    (T : ℝ≥0) (q : ℝ) (hq : q ∈ I) :
    ENNReal.ofReal (g q) * P {ω | Q.path T ω = q} ≤ ENNReal.ofReal (g x + (T : ℝ)) := by
  let D := {ω | Q.path T ω = q}
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers T
  let S := Q.prefix_data n
  have hseg := R.ordConnected.out hl hu
  have hd := S.prefix_dynkin_local (Q.noise_cap n) (Q.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu (fun z hz => (R.positive z (hseg hz)).le)
    R.isOpen g hg hseg T hn.le
  let Z (ω : Ω) := g (Q.path T ω)
  have hZ : (fun ω => g (S.path (min T (Q.clock n ω)) ω)) =ᵐ[P] Z := by
    filter_upwards [Q.path_prefix R hlx hxu hseg] with ω hω
    exact congrArg g (hω n T hn.le)
  have hD (ω : Ω) : (∫ r in Ioc (0 : ℝ) (min T (Q.clock n ω) : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) = (min T (Q.clock n ω) : ℝ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (min T (Q.clock n ω) : ℝ), (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        exact hLg _ (hseg (S.prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω
          ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _))))
      _ = _ := by simp
  have hR (ω : Ω) : (∫ r in Ioc (0 : ℝ) (min T (Q.clock n ω) : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) ≤ (T : ℝ) :=
    (hD ω).trans_le (NNReal.coe_le_coe.mpr (min_le_left _ _))
  have hMean := hd.2.2
  change (∫ ω, g (S.path (min T (Q.clock n ω)) ω) ∂P) - g x =
    ∫ ω, (∫ r in Ioc (0 : ℝ) (min T (Q.clock n ω) : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) ∂P at hMean
  rw [integral_congr_ae hZ] at hMean
  have hM : (∫ ω, Z ω ∂P) ≤ g x + (T : ℝ) := by
    have hM' : (∫ ω, (∫ r in Ioc (0 : ℝ) (min T (Q.clock n ω) : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) ∂P) ≤ (T : ℝ) := by
      have h := integral_mono hd.2.1 (integrable_const (T : ℝ)) hR
      simpa only [integral_const, probReal_univ, one_smul, clock, S] using! h
    linarith only [hMean,hM']
  have hNonneg : 0 ≤ᵐ[P] Z := by
    filter_upwards [Q.path_mem_compact R hlx hxu hseg] with ω hω
    exact hg₀ _ (hseg (hω T))
  have hZint : Integrable Z P := hd.1.congr hZ
  have hb := mul_meas_ge_le_integral_of_nonneg hNonneg hZint (g q)
  have hsub : D ⊆ {ω | g q ≤ Z ω} := by
    intro ω hω
    change Q.path T ω = q at hω
    change g q ≤ g (Q.path T ω)
    rw [hω]
  have hp : g q * P.real D ≤ g x + (T : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (hg₀ q hq)).trans (hb.trans hM)
  change ENNReal.ofReal (g q) * P D ≤ ENNReal.ofReal (g x + (T : ℝ))
  calc
    _ = ENNReal.ofReal (g q * P.real D) := by
      rw [ENNReal.ofReal_mul (hg₀ q hq), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P D)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hp

private theorem path_eq_exitLocation_of_exitNNReal_le
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Q.exitNNReal ω ≤ T → Q.path T ω = Q.exitLocation ω := by
  obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers T
  filter_upwards [Q.path_prefix R hlx hxu (R.ordConnected.out hl hu),
    Q.eventually_clock_eq_exitNNReal R hlx hxu hc hk hl hu] with ω hp hclock hle
  obtain ⟨n,hn,hnj⟩ := (hclock.and (eventually_ge_atTop j)).exists
  have hnT : T ≤ scalarInteriorHorizon n := hj.le.trans (scalarInteriorHorizon_monotone hnj)
  change Q.path T ω = Q.path (Q.exitNNReal ω) ω
  rw [← hp n T hnT, ← hp n (Q.exitNNReal ω) (hle.trans hnT)]
  simp only [stoppedPath, hn, min_eq_right hle, min_self]

theorem path_mem_Ioo_of_lt_exitNNReal
    (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, ∀ t < Q.exitNNReal ω, Q.path t ω ∈ Ioo l u := by
  filter_upwards [Q.before_exit_positive R hlx hxu (R.ordConnected.out hl hu),
    Q.exitTime_lt_top_ae R hlx hxu hc hk hl hu] with ω hbefore hfin t ht
  have ht' : (t : WithTop ℝ≥0) < Q.exitTime ω := by
    rw [← ENNReal.coe_toNNReal hfin.ne]
    exact WithTop.coe_lt_coe.mpr ht
  have h := hbefore t ht'
  change 0 < min (Q.path t ω - l) (u - Q.path t ω) at h
  exact ((lt_min_iff.mp h)).imp sub_pos.mp sub_pos.mp

end ScalarCompactHorizonFamily

omit [IsProbabilityMeasure P] in
theorem mul_measure_le_of_ae_eventually {D : Set Ω} {A : ℕ → Set Ω} {m C : ℝ≥0∞}
    (hD : ∀ᵐ ω ∂P, ω ∈ D → ∀ᶠ n in atTop, ω ∈ A n)
    (hA : ∀ n, m * P (A n) ≤ C) :
    m * P D ≤ C := by
  let S (n : ℕ) := ⋂ j : ℕ, ⋂ (_ : n ≤ j), A j
  have hS : Monotone S := by
    intro n k hnk ω hω
    exact mem_iInter.mpr fun _ => mem_iInter.mpr fun hk =>
      mem_iInter.mp (mem_iInter.mp hω _) (hnk.trans hk)
  have hsub : D ≤ᵐ[P] ⋃ n, S n := by
    filter_upwards [hD] with ω hω hmem
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hω hmem)
    exact mem_iUnion.mpr ⟨n, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => hn j hj⟩
  calc
    m * P D ≤ m * P (⋃ n, S n) := mul_le_mul_of_nonneg_left (measure_mono_ae hsub) bot_le
    _ = ⨆ n, m * P (S n) := by rw [hS.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ C := iSup_le fun n => (mul_le_mul_of_nonneg_left
      (measure_mono (show S n ⊆ A n from iInter₂_subset n le_rfl)) bot_le).trans (hA n)

namespace ScalarInteriorFamily

variable {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The actual lifetime path reaches the specified interior level by the
deterministic time, on a strictly surviving prefix. -/
def hitsInteriorLevelBy (q : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) < F.lifetime ω ∧ F.path t ω = q}

/-- A start to the left must pay the variable-anchored generator-one
potential to hit an upper interior level by time T. -/
theorem upperHitBy_mul_fellerPotential_le
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hxq : x < q) (T : ℝ≥0) :
    ENNReal.ofReal (scalarFellerPotential a b c k x q) * P (F.hitsInteriorLevelBy q T) ≤
      ENNReal.ofReal (T : ℝ) := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hL (n : ℕ) : E.lower n ∈ I :=
    E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R E.lower (fun _ => q) x E.lower_initial (fun _ => hxq) hL (fun _ => hq)
  let g := scalarFellerPotential a b c k x
  let A (n : ℕ) : Set Ω := {ω | (Q n).path T ω = q}
  have hA (n : ℕ) : ENNReal.ofReal (g q) * P (A n) ≤ ENNReal.ofReal (T : ℝ) := by
    have h := (Q n).measure_stopped_time_point_mul_le_of_unit_generator R
      (E.lower_initial n) hxq (hL n) hq g
      (R.fellerPotential_contDiffOn hc hk hx)
      (fun _ hz => R.fellerPotential_nonneg hc hk hx hz)
      (fun _ hz => R.fellerPotential_generator hc hk hx hz) T q hq
    simpa only [g, A, scalarFellerPotential, intervalIntegral.integral_same, zero_add] using h
  refine mul_measure_le_of_ae_eventually ?_ hA
  have hTrace := ae_all_iff.mpr (fun n =>
    compact_exit_trace_before_interior_lifetime R (E.lower_initial n) hxq
      (R.ordConnected.out (hL n) hq) F (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R (E.lower_initial n) hxq hc hk (hL n) hq)
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).path_mem_Ioo_of_lt_exitNNReal R (E.lower_initial n) hxq hc hk (hL n) hq)
  have hFreeze := ae_all_iff.mpr (fun n =>
    (Q n).path_eq_exitLocation_of_exitNNReal_le R (E.lower_initial n) hxq hc hk (hL n) hq T)
  filter_upwards [F.path_prefix, hTrace, hEnd, hBefore, hFreeze] with ω hp hTr hEn hB hFr hω
  obtain ⟨t,ht,hLife,hqω⟩ := hω
  obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hAbove (s : ℝ≥0) (hst : s ≤ t) : E.lower n < F.path s ω := by
    apply (E.lower_antitone hn).trans_lt
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before
      (scalarInteriorSensor (F.prefix_data j).path (E.lower j) (E.upper j))
      (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).1
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).2
    rw [(hTr n).2 t hlt.le, hqω] at h
    exact (lt_irrefl q) h
  have hloc : (Q n).exitLocation ω = q := by
    rcases hEn n with hleft | hright
    · have h := hAbove ((Q n).exitNNReal ω) he
      rw [← (hTr n).2 _ le_rfl] at h
      change E.lower n < (Q n).exitLocation ω at h
      rw [hleft] at h
      exact ((lt_irrefl _) h).elim
    · exact hright
  change (Q n).path T ω = q
  exact (hFr n (he.trans ht)).trans hloc

/-- A start to the right must pay the variable-anchored generator-one
potential to hit a lower interior level by time T. -/
theorem lowerHitBy_mul_fellerPotential_le
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hqx : q < x) (T : ℝ≥0) :
    ENNReal.ofReal (scalarFellerPotential a b c k x q) * P (F.hitsInteriorLevelBy q T) ≤
      ENNReal.ofReal (T : ℝ) := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hU (n : ℕ) : E.upper n ∈ I :=
    E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le, le_rfl⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R (fun _ => q) E.upper x (fun _ => hqx) E.upper_initial (fun _ => hq) hU
  let g := scalarFellerPotential a b c k x
  let A (n : ℕ) : Set Ω := {ω | (Q n).path T ω = q}
  have hA (n : ℕ) : ENNReal.ofReal (g q) * P (A n) ≤ ENNReal.ofReal (T : ℝ) := by
    have h := (Q n).measure_stopped_time_point_mul_le_of_unit_generator R
      hqx (E.upper_initial n) hq (hU n) g
      (R.fellerPotential_contDiffOn hc hk hx)
      (fun _ hz => R.fellerPotential_nonneg hc hk hx hz)
      (fun _ hz => R.fellerPotential_generator hc hk hx hz) T q hq
    simpa only [g, A, scalarFellerPotential, intervalIntegral.integral_same, zero_add] using h
  refine mul_measure_le_of_ae_eventually ?_ hA
  have hTrace := ae_all_iff.mpr (fun n =>
    compact_exit_trace_before_interior_lifetime R hqx (E.upper_initial n)
      (R.ordConnected.out hq (hU n)) F (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R hqx (E.upper_initial n) hc hk hq (hU n))
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).path_mem_Ioo_of_lt_exitNNReal R hqx (E.upper_initial n) hc hk hq (hU n))
  have hFreeze := ae_all_iff.mpr (fun n =>
    (Q n).path_eq_exitLocation_of_exitNNReal_le R hqx (E.upper_initial n) hc hk hq (hU n) T)
  filter_upwards [F.path_prefix, hTrace, hEnd, hBefore, hFreeze] with ω hp hTr hEn hB hFr hω
  obtain ⟨t,ht,hLife,hqω⟩ := hω
  obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hBelow (s : ℝ≥0) (hst : s ≤ t) : F.path s ω < E.upper n := by
    apply lt_of_lt_of_le ?_ (E.upper_monotone hn)
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before
      (scalarInteriorSensor (F.prefix_data j).path (E.lower j) (E.upper j))
      (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).2
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).1
    rw [(hTr n).2 t hlt.le, hqω] at h
    exact (lt_irrefl q) h
  have hloc : (Q n).exitLocation ω = q := by
    rcases hEn n with hleft | hright
    · exact hleft
    · have h := hBelow ((Q n).exitNNReal ω) he
      rw [← (hTr n).2 _ le_rfl] at h
      change (Q n).exitLocation ω < E.upper n at h
      rw [hright] at h
      exact ((lt_irrefl _) h).elim
  change (Q n).path T ω = q
  exact (hFr n (he.trans ht)).trans hloc

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
