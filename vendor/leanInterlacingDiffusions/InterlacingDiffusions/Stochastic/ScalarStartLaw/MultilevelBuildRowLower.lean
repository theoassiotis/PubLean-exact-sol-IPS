module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularWallCompactClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLiveLowerCharts

/-! Freeze the supplied lower row at a compact stopping time. Its
actual strict ordering persists through the closed cutoff, including
the terminal time. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ} {c : ℝ}

/-- The nested interior charts of the fixed lower row. Outside an
initial chart we only need an ordered fallback for the zero prefix. -/
structure MultilevelBuildRowLower (I : Set ℝ) (c : ℝ) (n : ℕ) where
  charts : ScalarInteriorExhaustion I c
  fallback : Fin (n+1) → ℝ
  fallback_order : StrictMono fallback
  fallback_mem : ∀ k, fallback k ∈ Ioo (charts.lower 0) (charts.upper 0)

namespace MultilevelBuildRowLower

theorem exists_of_exhaustion (E : ScalarInteriorExhaustion I c) :
    ∃ L : MultilevelBuildRowLower I c n, L.charts = E := by
  obtain ⟨z,hz,hzI⟩ := exists_orderedLower_in_Ioo
    ((E.lower_initial 0).trans (E.upper_initial 0)) (n+1)
  exact ⟨⟨E,z,hz,hzI⟩,rfl⟩

variable (L : MultilevelBuildRowLower I c n) (Z : ℝ≥0 → Ω → Fin (n+1) → ℝ)

def q (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  compactVectorSensor (L.charts.lower j) (L.charts.upper j) (Z t ω)

theorem q_adapted (ℱ : Filtration ℝ≥0 mΩ) (hZA : StronglyAdapted ℱ Z) (j : ℕ) :
    StronglyAdapted ℱ (L.q Z j) := fun t =>
  (compactVectorSensor_continuous _ _).comp_stronglyMeasurable (hZA t)

theorem q_continuous (hZC : ∀ ω, Continuous (fun t => Z t ω)) (j : ℕ) (ω : Ω) :
    Continuous (fun t => L.q Z j t ω) :=
  (compactVectorSensor_continuous _ _).comp (hZC ω)

theorem q_monotone (t : ℝ≥0) (ω : Ω) : Monotone (fun j => L.q Z j t ω) := by
  intro j m hjm
  unfold q compactVectorSensor
  refine (Finset.le_inf'_iff _ _).mpr fun i hi => ?_
  exact (Finset.inf'_le _ hi).trans (min_le_min
    (sub_le_sub_left (L.charts.lower_antitone hjm) _)
    (sub_le_sub_right (L.charts.upper_monotone hjm) _))

def clock (j : ℕ) (ω : Ω) : ℝ≥0 := boundedClosedExitTime (L.q Z j) (scalarInteriorHorizon j) ω

theorem clock_stop (ℱ : Filtration ℝ≥0 mΩ) (hZA : StronglyAdapted ℱ Z)
    (hZC : ∀ ω, Continuous (fun t => Z t ω)) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (L.clock Z j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (L.q_adapted Z ℱ hZA j)
    (L.q_continuous Z hZC j) _

theorem clock_monotone (hZC : ∀ ω, Continuous (fun t => Z t ω)) (ω : Ω) :
    Monotone (fun j => L.clock Z j ω) := by
  intro j m hjm
  by_contra! h
  have hT : L.clock Z m ω < scalarInteriorHorizon m :=
    h.trans_le ((boundedClosedExitTime_le (L.q Z j) (scalarInteriorHorizon j) ω).trans
      (scalarInteriorHorizon_monotone hjm))
  have h₁ := boundedClosedExitTime_before (L.q Z j) _ ω _ h
  have h₂ := boundedClosedExitTime_touch (L.q Z m) _ ω (L.q_continuous Z hZC m ω) hT
  exact (not_le_of_gt (h₁.trans_le (L.q_monotone Z (L.clock Z m ω) ω hjm))) h₂

/-- Only an initial point outside the closed lower chart needs the
fallback. Every positive prefix uses the prescribed lower path. -/
def frozen (j : ℕ) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  if 0 ≤ L.q Z j 0 ω then Z (min t (L.clock Z j ω)) ω else L.fallback

theorem frozen_continuous (hZC : ∀ ω, Continuous (fun t => Z t ω)) (j : ℕ) (ω : Ω) :
    Continuous (fun t => L.frozen Z j t ω) := by
  by_cases h : 0 ≤ L.q Z j 0 ω
  · simp only [frozen,ite_eq_left h]
    exact (hZC ω).comp (continuous_id.min continuous_const)
  · simp only [frozen,ite_eq_right h,continuous_const]

theorem frozen_adapted (ℱ : Filtration ℝ≥0 mΩ) (hZA : StronglyAdapted ℱ Z)
    (hZC : ∀ ω, Continuous (fun t => Z t ω)) (j : ℕ) :
    StronglyAdapted ℱ (L.frozen Z j) := by
  have hZA' := hZA.stoppedProcess hZC (L.clock_stop Z ℱ hZA hZC j)
  intro t
  let : MeasurableSpace Ω := ℱ t
  have h0 : Measurable[ℱ t] (L.q Z j 0) :=
    ((L.q_adapted Z ℱ hZA j) 0).measurable.mono (ℱ.mono bot_le) le_rfl
  exact (Measurable.ite (measurableSet_le measurable_const h0) (hZA' t).measurable
    measurable_const).stronglyMeasurable

theorem frozen_mem (hZC : ∀ ω, Continuous (fun t => Z t ω))
    (hZS : ∀ ω t, StrictMono (Z t ω)) (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    StrictMono (L.frozen Z j t ω) ∧
      ∀ k, L.frozen Z j t ω k ∈ Icc (L.charts.lower j) (L.charts.upper j) := by
  by_cases h : 0 ≤ L.q Z j 0 ω
  · simp only [frozen,ite_eq_left h]
    refine ⟨hZS ω _,compactVectorSensor_nonneg_iff.mp ?_⟩
    exact closedExit_sensor_nonneg_through (L.q Z j) _ ω (L.q_continuous Z hZC j ω) h
      (min t (L.clock Z j ω)) (min_le_right _ _)
  · simp only [frozen,ite_eq_right h]
    refine ⟨L.fallback_order,fun k => ?_⟩
    exact ⟨(L.charts.lower_antitone (Nat.zero_le j)).trans (L.fallback_mem k).1.le,
      (L.fallback_mem k).2.le.trans (L.charts.upper_monotone (Nat.zero_le j))⟩

theorem frozen_eq (j : ℕ) (ω : Ω) (h : 0 < L.clock Z j ω) {t : ℝ≥0}
    (ht : t ≤ L.clock Z j ω) : L.frozen Z j t ω = Z t ω := by
  have hq := boundedClosedExitTime_before (L.q Z j) (scalarInteriorHorizon j) ω 0 h
  simp only [frozen,ite_eq_left hq.le,min_eq_left ht]

/-- A fixed finite horizon eventually precedes the actual lower chart
clock. No upper-row assertion is needed for this cofinality. -/
theorem eventually_lt_clock (hZC : ∀ ω, Continuous (fun t => Z t ω))
    (hZI : ∀ ω t k, Z t ω k ∈ I) (ω : Ω) (T : ℝ≥0) :
    ∀ᶠ j : ℕ in atTop, T < L.clock Z j ω := by
  let K := ⋃ k : Fin (n+1), (fun t => Z t ω k) '' Icc (0 : ℝ≥0) T
  have hK : IsCompact K := isCompact_iUnion fun k =>
    isCompact_Icc.image ((continuous_apply k).comp (hZC ω))
  have hKI : K ⊆ I := by
    intro x hx
    obtain ⟨k,t,_,rfl⟩ := mem_iUnion.mp hx
    exact hZI ω t k
  obtain ⟨J,hJ⟩ := L.charts.eventually_contains_compact hK hKI
  obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers T
  refine eventually_atTop.mpr ⟨max J M,fun j hj => lt_of_not_ge fun hh => ?_⟩
  have hCap := hM.trans_le (scalarInteriorHorizon_monotone ((le_max_right _ _).trans hj))
  have hTouch := boundedClosedExitTime_touch (L.q Z j) _ ω (L.q_continuous Z hZC j ω)
    (hh.trans_lt hCap)
  have hPos : 0 < L.q Z j (L.clock Z j ω) ω :=
    compactVectorSensor_pos_iff.mpr fun k => hJ j ((le_max_left _ _).trans hj)
      (mem_iUnion.mpr ⟨k, L.clock Z j ω, ⟨zero_le,hh⟩,rfl⟩)
  exact not_le_of_gt hPos hTouch

end MultilevelBuildRowLower

end InterlacingDiffusions.Stochastic.ScalarStartLaw
