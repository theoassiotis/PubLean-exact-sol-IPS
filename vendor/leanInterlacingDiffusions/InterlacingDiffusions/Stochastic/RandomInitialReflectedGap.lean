module

public import InterlacingDiffusions.Stochastic.StoppedInterlacingWalls
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A time-zero measurable cutoff scale for a strictly ordered random row.
A fixed upper start bounds the lower fibre in the unequal orientation, but
the initial lower gaps on that fibre are allowed to be arbitrarily small. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialWalls

/-- Half the least initial gap, capped by one. The dummy entry also handles a
singleton lower row. -/
def gapSeed {n : ℕ} (z : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (Fin.cases 1 fun i : Fin n => (z i.succ - z i.castSucc) / 2)

theorem continuous_gapSeed (n : ℕ) : Continuous (@gapSeed n) := by
  unfold gapSeed
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cases_zero] using
      (continuous_const : Continuous (fun _ : Fin (n+1) → ℝ => (1 : ℝ)))
  · simpa only [Fin.cases_succ, Pi.sub_apply] using
      ((continuous_apply j.succ).sub (continuous_apply j.castSucc)).div_const 2

theorem gapSeed_pos {n : ℕ} {z : Fin (n+1) → ℝ} (hz : StrictMono z) : 0 < gapSeed z := by
  unfold gapSeed
  rw [Finset.lt_inf'_iff]
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cases_zero] using (zero_lt_one : (0 : ℝ) < 1)
  · rw [Fin.cases_succ]
    exact div_pos (sub_pos.mpr (hz j.castSucc_lt_succ)) (by norm_num)

theorem two_mul_gapSeed_le_gap {n : ℕ} (z : Fin (n+1) → ℝ) (i : Fin n) :
    2 * gapSeed z ≤ z i.succ - z i.castSucc := by
  have h : gapSeed z ≤ Fin.cases 1 (fun j : Fin n => (z j.succ-z j.castSucc)/2) i.succ :=
    Finset.inf'_le _ (Finset.mem_univ i.succ)
  rw [Fin.cases_succ] at h
  linarith only [h]

/-- Inverse-linear deterministic decay, multiplied by the initial gap scale
of the sample. -/
def gapParameter {Ω : Type*} {n : ℕ} (y : Ω → Fin (n+1) → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  gapSeed (y ω) * (1 / ((j : ℝ) + 1))

theorem measurable_gapParameter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {y : Ω → Fin (n+1) → ℝ} (hy : Measurable y) (j : ℕ) :
    Measurable (gapParameter y j) :=
  ((continuous_gapSeed n).measurable.comp hy).mul measurable_const

theorem gapParameter_pos {Ω : Type*} {n : ℕ} {y : Ω → Fin (n+1) → ℝ}
    {ω : Ω} (hy : StrictMono (y ω)) (j : ℕ) : 0 < gapParameter y j ω := by
  exact mul_pos (gapSeed_pos hy) (one_div_pos.mpr (by positivity))

theorem gapParameter_antitone {Ω : Type*} {n : ℕ} {y : Ω → Fin (n+1) → ℝ}
    {ω : Ω} (hy : StrictMono (y ω)) : Antitone (fun j => gapParameter y j ω) := by
  intro j k hjk
  have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left h 1)) (gapSeed_pos hy).le

theorem gapParameter_tendsto {Ω : Type*} {n : ℕ} (y : Ω → Fin (n+1) → ℝ)
    (ω : Ω) : Tendsto (fun j => gapParameter y j ω) atTop (𝓝 0) := by
  simpa only [gapParameter, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (gapSeed (y ω))

theorem two_mul_gapParameter_le_gap {Ω : Type*} {n : ℕ} {y : Ω → Fin (n+1) → ℝ}
    {ω : Ω} (hy : StrictMono (y ω)) (j : ℕ) (i : Fin n) :
    2 * gapParameter y j ω ≤ y ω i.succ - y ω i.castSucc := by
  have h := gapParameter_antitone hy (Nat.zero_le j)
  simp only [gapParameter, Nat.cast_zero, zero_add, div_one, mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
    (two_mul_gapSeed_le_gap _ i)

theorem adjacentGapControl_mono_at_ordered {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

/-- The usual closed gap-exit sensor, with its scale read at time zero. -/
def gapSensor {Ω : Type*} {n : ℕ} (δ : Ω → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  1 - adjacentGapControl (δ ω) (Y t ω)

theorem gapSensor_continuous {Ω : Type*} {n : ℕ} (δ : Ω → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) {ω : Ω} (hY : Continuous (fun t => Y t ω)) :
    Continuous (fun t => gapSensor δ Y t ω) :=
  continuous_const.sub ((adjacentGapControl_continuous _).comp hY)

theorem gapSensor_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (δ : Ω → ℝ) (hδ : Measurable[ℱ 0] δ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (gapSensor δ Y) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hδt : Measurable δ := hδ.mono (ℱ.mono bot_le) le_rfl
  have hM (i : Fin (n+1)) : Measurable (fun ω => Y t ω i) :=
    (measurable_pi_apply i).comp (hY t).measurable
  apply Measurable.stronglyMeasurable
  exact measurable_const.sub (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.max (measurable_const.sub (((hM i.succ).sub (hM i.castSucc)).div hδt)))

theorem gapSensor_initial {Ω : Type*} {n : ℕ} (δ : Ω → ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ω : Ω) (hδ : 0 < δ ω)
    (hGap : ∀ i : Fin n, 2 * δ ω ≤ Y 0 ω i.succ - Y 0 ω i.castSucc) :
    gapSensor δ Y 0 ω = 1 := by
  simp only [gapSensor, (adjacentGapControl_properties (δ ω) hδ _).2.1 hGap, sub_zero]

theorem strictMono_of_nonneg_gapSensor {Ω : Type*} {n : ℕ} {δ : Ω → ℝ}
    {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {ω : Ω} {t : ℝ≥0} (hδ : 0 < δ ω)
    (h : 0 ≤ gapSensor δ Y t ω) : StrictMono (Y t ω) := by
  have hC : adjacentGapControl (δ ω) (Y t ω) ≤ 1 := sub_nonneg.mp h
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact sub_pos.mp (hδ.trans_le
    ((adjacentGapControl_properties (δ ω) hδ _).2.2.2 hC i))

end InterlacingDiffusions.Stochastic.RandomInitialWalls
