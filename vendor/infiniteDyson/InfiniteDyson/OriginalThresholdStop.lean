module

public import InfiniteDyson.ContinuousThresholdStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Original-filtration versions of closed threshold times for adapted processes
with almost surely continuous trajectories. Rational uniformly continuous
prefixes define the stopping rule on the exceptional trajectories as well. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The nonnegative time associated with a rational sample. -/
def rationalSampleTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

@[simp] theorem rationalSampleTime_zero : rationalSampleTime 0 = 0 := by
  simp [rationalSampleTime]

/-- Rational samples approximate a nonnegative endpoint from below. -/
theorem exists_rationalSampleTime_le_close (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, rationalSampleTime q ≤ t ∧ dist (rationalSampleTime q) t < δ := by
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht], by simpa [ht] using hδ⟩
  · have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn
      (show max 0 ((t : ℝ) - δ) < (t : ℝ) from max_lt htpos (by linarith))
    have hqpos : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq.le
    have hcoe : (rationalSampleTime q : ℝ) = (q : ℝ) := by
      simp [rationalSampleTime, Real.toNNReal_of_nonneg hqpos]
    have hle : rationalSampleTime q ≤ t := by
      apply NNReal.coe_le_coe.mp
      rw [hcoe]
      exact hqt.le
    refine ⟨q, hle, ?_⟩
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), hcoe]
    have := (le_max_right 0 ((t : ℝ) - δ)).trans_lt hq
    linarith

/-- Uniform continuity of the rational samples on a compact prefix. -/
def RationalGoodPrefix (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (d : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ p q : ℚ,
    rationalSampleTime p ≤ d → rationalSampleTime q ≤ d →
    dist (rationalSampleTime p) (rationalSampleTime q) < 1 / ((k : ℝ) + 1) →
    |X (rationalSampleTime p) ω - X (rationalSampleTime q) ω| ≤ 1 / ((n : ℝ) + 1)

theorem RationalGoodPrefix.mono {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {d e : ℝ≥0}
    (h : RationalGoodPrefix X ω e) (hde : d ≤ e) : RationalGoodPrefix X ω d := by
  intro n
  obtain ⟨k, hk⟩ := h n
  exact ⟨k, fun p q hp hq => hk p q (hp.trans hde) (hq.trans hde)⟩

/-- Continuous paths have every rational prefix good. -/
theorem rationalGoodPrefix_of_continuous {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) (d : ℝ≥0) : RationalGoodPrefix X ω d := by
  intro n
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) d) hc.continuousOn
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp hu
    (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun p q hp hq hpq => ?_⟩
  have := hcont _ ⟨zero_le, hp⟩ _ ⟨zero_le, hq⟩ (hpq.trans hk)
  simpa only [Real.dist_eq] using this.le

/-- Threshold detection uses only rational samples whose whole prefix is good. -/
def RationalThresholdDetected (X : ℝ≥0 → Ω → ℝ) (R : ℝ) (ω : Ω) (t : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, rationalSampleTime q ≤ t ∧
    RationalGoodPrefix X ω (rationalSampleTime q) ∧
    R - 1 / ((n : ℝ) + 1) < X (rationalSampleTime q) ω

theorem RationalThresholdDetected.mono_time {X : ℝ≥0 → Ω → ℝ} {R : ℝ} {ω : Ω}
    {s t : ℝ≥0} (h : RationalThresholdDetected X R ω s) (hst : s ≤ t) :
    RationalThresholdDetected X R ω t := by
  intro n
  obtain ⟨q, hq, hg, hv⟩ := h n
  exact ⟨q, hq.trans hst, hg, hv⟩

theorem RationalThresholdDetected.anti_level {X : ℝ≥0 → Ω → ℝ} {R S : ℝ} {ω : Ω}
    {t : ℝ≥0} (h : RationalThresholdDetected X S ω t) (hRS : R ≤ S) :
    RationalThresholdDetected X R ω t := by
  intro n
  obtain ⟨q, hq, hg, hv⟩ := h n
  exact ⟨q, hq, hg, by linarith⟩

/-- The rational good-prefix test is measurable at the end of that prefix. -/
theorem measurableSet_rationalGoodPrefix {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X) (d : ℝ≥0) :
    MeasurableSet[F d] {ω | RationalGoodPrefix X ω d} := by
  classical
  let : MeasurableSpace Ω := F d
  have heq : {ω | RationalGoodPrefix X ω d} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋂ p : ℚ, ⋂ q : ℚ,
        {ω | rationalSampleTime p ≤ d → rationalSampleTime q ≤ d →
          dist (rationalSampleTime p) (rationalSampleTime q) < 1 / ((k : ℝ) + 1) →
          |X (rationalSampleTime p) ω - X (rationalSampleTime q) ω| ≤ 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [RationalGoodPrefix, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
  by_cases hp : rationalSampleTime p ≤ d
  · by_cases hq : rationalSampleTime q ≤ d
    · by_cases hdist : dist (rationalSampleTime p) (rationalSampleTime q) < 1 / ((k : ℝ) + 1)
      · simp only [hp, hq, hdist, true_implies]
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using measurableSet_le
          ((((ha _).mono (F.mono hp) le_rfl).sub ((ha _).mono (F.mono hq) le_rfl)).norm)
          (measurable_const (a := 1 / ((n : ℝ) + 1)))
      · simp only [hdist, false_implies, implies_true, ofPred_true]
        exact MeasurableSet.univ
    · simp only [hq, false_implies, implies_true, ofPred_true]
      exact MeasurableSet.univ
  · simp only [hp, false_implies, ofPred_true]
    exact MeasurableSet.univ

/-- Detection is an event of the original filtration, including on exceptional paths. -/
theorem measurableSet_rationalThresholdDetected {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X) (R : ℝ) (t : ℝ≥0) :
    MeasurableSet[F t] {ω | RationalThresholdDetected X R ω t} := by
  classical
  let : MeasurableSpace Ω := F t
  have heq : {ω | RationalThresholdDetected X R ω t} =
      ⋂ n : ℕ, ⋃ q : ℚ, {ω | rationalSampleTime q ≤ t ∧
        RationalGoodPrefix X ω (rationalSampleTime q) ∧
        R - 1 / ((n : ℝ) + 1) < X (rationalSampleTime q) ω} := by
    ext ω
    simp only [RationalThresholdDetected, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  by_cases hq : rationalSampleTime q ≤ t
  · simp only [hq, true_and, ofPred_and]
    have hG : MeasurableSet[F t] {ω | RationalGoodPrefix X ω (rationalSampleTime q)} :=
      F.mono hq _ (measurableSet_rationalGoodPrefix ha _)
    exact hG.inter
      (measurableSet_lt measurable_const ((ha _).mono (F.mono hq) le_rfl))
  · simp only [hq, false_and, ofPred_false]
    exact @MeasurableSet.empty Ω (F t)

/-- Failure of detection persists for some strictly longer prefix on every path. -/
theorem exists_gt_not_rationalThresholdDetected {X : ℝ≥0 → Ω → ℝ} {R : ℝ} {ω : Ω}
    {t : ℝ≥0} (h : ¬ RationalThresholdDetected X R ω t) :
    ∃ s : ℝ≥0, t < s ∧ ¬ RationalThresholdDetected X R ω s := by
  classical
  unfold RationalThresholdDetected at h
  push Not at h
  obtain ⟨n, hn⟩ := h
  by_cases hgood : ∃ q₀ : ℚ, t < rationalSampleTime q₀ ∧
      RationalGoodPrefix X ω (rationalSampleTime q₀)
  · obtain ⟨q₀, htq, hgood⟩ := hgood
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨k, hk⟩ := hgood j
    let δ : ℝ≥0 := ⟨(1 / ((k : ℝ) + 1)) / 4, by positivity⟩
    have hδ : 0 < (δ : ℝ) := by
      change 0 < (1 / ((k : ℝ) + 1)) / 4
      positivity
    obtain ⟨p, hpt, hpclose⟩ := exists_rationalSampleTime_le_close t hδ
    have hpgood := hgood.mono (hpt.trans htq.le)
    have hpbound := hn p hpt hpgood
    let s : ℝ≥0 := min (t + δ) (rationalSampleTime q₀)
    have hts : t < s := lt_min (lt_add_of_pos_right t (NNReal.coe_pos.mp hδ)) htq
    have hbound : ∀ q : ℚ, rationalSampleTime q ≤ s →
        RationalGoodPrefix X ω (rationalSampleTime q) →
        X (rationalSampleTime q) ω ≤ R - ε / 2 := by
      intro q hqs hqgood
      by_cases hqt : rationalSampleTime q ≤ t
      · have hqbound := hn q hqt hqgood
        dsimp only [ε] at *
        linarith
      · have htq' : t ≤ rationalSampleTime q := le_of_not_ge hqt
        have hqtδ : rationalSampleTime q ≤ t + δ := hqs.trans (min_le_left _ _)
        have hdistqt : dist (rationalSampleTime q) t ≤ (δ : ℝ) := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htq'))]
          have hcoele : (rationalSampleTime q : ℝ) ≤ (t : ℝ) + (δ : ℝ) := by
            exact_mod_cast hqtδ
          linarith
        have hdist : dist (rationalSampleTime q) (rationalSampleTime p) <
            1 / ((k : ℝ) + 1) := by
          have htri := dist_triangle (rationalSampleTime q) t (rationalSampleTime p)
          rw [dist_comm t (rationalSampleTime p)] at htri
          have hδeq : (δ : ℝ) = (1 / ((k : ℝ) + 1)) / 4 := rfl
          linarith
        have hdiff := hk q p (hqs.trans (min_le_right _ _))
          (hpt.trans htq.le) hdist
        have hval : X (rationalSampleTime q) ω - X (rationalSampleTime p) ω ≤
            1 / ((j : ℝ) + 1) := (le_abs_self _).trans hdiff
        dsimp only [ε] at *
        linarith
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨s, hts, ?_⟩
    intro hdet
    obtain ⟨q, hq, hg, hv⟩ := hdet l
    have hb := hbound q hq hg
    linarith
  · refine ⟨t + 1, by simp, ?_⟩
    intro hdet
    obtain ⟨q, _, hg, hv⟩ := hdet n
    have hqt : rationalSampleTime q ≤ t := by
      by_contra hqt
      exact hgood ⟨q, lt_of_not_ge hqt, hg⟩
    exact (not_lt.mpr (hn q hqt hg)) hv

/-- On every path the set of detected times is closed. -/
theorem isClosed_rationalThresholdDetected (X : ℝ≥0 → Ω → ℝ) (R : ℝ) (ω : Ω) :
    IsClosed {t : ℝ≥0 | RationalThresholdDetected X R ω t} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨s, hts, hs⟩ := exists_gt_not_rationalThresholdDetected ht
  refine ⟨Iio s, ?_, isOpen_Iio, hts⟩
  intro u hu hdet
  exact hs (hdet.mono_time hu.le)

/-- On continuous paths rational detection is precisely meeting the closed level. -/
theorem rationalThresholdDetected_iff_of_continuous {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) (R : ℝ) (t : ℝ≥0) :
    RationalThresholdDetected X R ω t ↔ ∃ s ≤ t, R ≤ X s ω := by
  constructor
  · intro h
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ t from zero_le)) hc.continuousOn
    refine ⟨s, hs.2, ?_⟩
    have hlim : Tendsto (fun n : ℕ => R - 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := R)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    apply le_of_tendsto_of_tendsto' hlim tendsto_const_nhds
    intro n
    obtain ⟨q, hq, _, hv⟩ := h n
    exact hv.le.trans (hmax ⟨zero_le, hq⟩)
  · rintro ⟨s, hst, hR⟩ n
    have heps : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc.continuousAt
      (1 / ((n : ℝ) + 1)) heps
    obtain ⟨q, hqs, hdist⟩ := exists_rationalSampleTime_le_close s hδ
    refine ⟨q, hqs.trans hst, rationalGoodPrefix_of_continuous hc _, ?_⟩
    have hdiff := hcont hdist
    rw [Real.dist_eq] at hdiff
    have hneg := neg_le_abs (X (rationalSampleTime q) ω - X s ω)
    linarith

/-- A closed-level stopping rule defined on all paths using rational good prefixes. -/
def originalUpperThresholdTime (X : ℝ≥0 → Ω → ℝ) (R : ℝ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if {t : ℝ≥0 | RationalThresholdDetected X R ω t}.Nonempty then
    (sInf {t : ℝ≥0 | RationalThresholdDetected X R ω t} : ℝ≥0) else ⊤

/-- The stopping event is exactly the adapted rational detection event on every path. -/
theorem originalUpperThresholdTime_le_iff {X : ℝ≥0 → Ω → ℝ} {R : ℝ}
    {ω : Ω} {t : ℝ≥0} :
    originalUpperThresholdTime X R ω ≤ (t : WithTop ℝ≥0) ↔
      RationalThresholdDetected X R ω t := by
  classical
  let A : Set ℝ≥0 := {s | RationalThresholdDetected X R ω s}
  have hA : IsClosed A := isClosed_rationalThresholdDetected X R ω
  by_cases hn : A.Nonempty
  · unfold originalUpperThresholdTime
    rw [ite_eq_left hn, WithTop.coe_le_coe]
    have hmin := hA.isLeast_csInf hn (OrderBot.bddBelow _)
    exact ⟨fun ht => hmin.1.mono_time ht, fun h => hmin.2 h⟩
  · unfold originalUpperThresholdTime
    rw [ite_eq_right hn]
    exact ⟨fun h => (WithTop.not_top_le_coe t h).elim, fun h => (hn ⟨t, h⟩).elim⟩

/-- Adaptedness suffices for the actual original-filtration stopping property. -/
theorem originalUpperThresholdTime_isStoppingTime {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X) (R : ℝ) :
    IsStoppingTime F (originalUpperThresholdTime X R) := by
  intro t
  have heq : {ω | originalUpperThresholdTime X R ω ≤ (t : WithTop ℝ≥0)} =
      {ω | RationalThresholdDetected X R ω t} := by
    ext ω
    exact originalUpperThresholdTime_le_iff
  rw [heq]
  exact measurableSet_rationalThresholdDetected ha R t

/-- The stopping rule agrees with the actual first closed-level meeting time
on each continuous path. -/
theorem originalUpperThresholdTime_eq_of_continuous {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) (R : ℝ) :
    originalUpperThresholdTime X R ω = upperThresholdTime X R ω := by
  apply eq_of_forall_ge_iff
  intro c
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [originalUpperThresholdTime_le_iff, rationalThresholdDetected_iff_of_continuous hc,
      upperThresholdTime_le_iff hc]

/-- Level monotonicity holds even on the exceptional paths. -/
theorem originalUpperThresholdTime_mono (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun R => originalUpperThresholdTime X R ω) := by
  intro R S hRS
  change originalUpperThresholdTime X R ω ≤ originalUpperThresholdTime X S ω
  by_cases htop : originalUpperThresholdTime X S ω = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    have hdet : RationalThresholdDetected X S ω t :=
      originalUpperThresholdTime_le_iff.mp ht.ge
    rw [← ht]
    exact originalUpperThresholdTime_le_iff.mpr (hdet.anti_level hRS)

/-- Almost surely continuous adapted monitors admit closed-threshold stopping
times in the original filtration, simultaneously for all real levels. -/
theorem exists_original_upperThresholdTime_version {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∃ τ : ℝ → Ω → WithTop ℝ≥0,
      (∀ R, IsStoppingTime F (τ R)) ∧
      (∀ ω, Monotone (fun R => τ R ω)) ∧
      ∀ᵐ ω ∂P, ∀ R, τ R ω = upperThresholdTime X R ω := by
  refine ⟨originalUpperThresholdTime X, originalUpperThresholdTime_isStoppingTime ha,
    originalUpperThresholdTime_mono X, ?_⟩
  filter_upwards [hc] with ω hω
  exact originalUpperThresholdTime_eq_of_continuous hω

end
end InfiniteDyson
