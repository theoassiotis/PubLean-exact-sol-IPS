module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallCharts

/-! The actual maximal one-wall laws and the compact-kernel exhaustion,
with no Lipschitz drift or Yamada–Watanabe premise. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

variable (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)

private theorem oneWallLifetimeChartLaw_eq_zero_of_notMem (n : ℕ)
    (q : ℝ × ℝ≥0) (hq : q.1 ∉ Icc (E.lower n) (E.upper n)) :
    oneWallLifetimeChartLaw C n q = 0 := by
  have he : {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω} = ∅ := by
    ext ω
    simp only [oneWallLifetimeChartClock,dite_eq_right hq,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
  simp only [oneWallLifetimeChartLaw,he,Measure.restrict_empty,Measure.map_zero]

private theorem oneWallLifetimeChartLaw_eq_zero_of_horizon (n : ℕ)
    (q : ℝ × ℝ≥0) (ht : scalarInteriorHorizon n ≤ q.2) :
    oneWallLifetimeChartLaw C n q = 0 := by
  have he : {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω} = ∅ := by
    ext ω
    exact iff_false_intro (not_lt_of_ge ((oneWallLifetimeChartClock_le_horizon C n q.1 ω).trans ht))
  simp only [oneWallLifetimeChartLaw,he,Measure.restrict_empty,Measure.map_zero]

include hNull R D in
theorem measurable_oneWallLifetimeChartLaw_of_regular (n : ℕ) : Measurable (oneWallLifetimeChartLaw C n) := by
  let K : Kernel (Icc (E.lower n) (E.upper n) × ℝ≥0) ℝ :=
    ⟨fun q => compactScalarOneWallKernel (C n) q.1 q.2,
      (compactScalarOneWall_original_properties (hNull := hNull)
        (E.exists_twoRegularExtension_of_bcPlus R D n).some (E.lower_lt_upper n) (C n)).1⟩
  let U : Set (ℝ × ℝ≥0) := {q | q.2 < scalarInteriorHorizon n}
  have hU : MeasurableSet U := measurableSet_lt measurable_snd measurable_const
  have he : oneWallLifetimeChartLaw C n =
      U.piecewise (extendStartKernel measurableSet_Icc K) (fun _ => 0) := by
    funext q
    by_cases ht : q.2 < scalarInteriorHorizon n
    · rw [piecewise_eq_of_mem _ _ _ (show q ∈ U from ht)]
      by_cases hq : q.1 ∈ Icc (E.lower n) (E.upper n)
      · rw [extendStartKernel_apply_of_mem measurableSet_Icc K _ hq]
        exact oneWallLifetimeChartLaw_eq_of_mem C n q hq ht
      · rw [extendStartKernel_apply_of_notMem measurableSet_Icc K _ hq]
        exact oneWallLifetimeChartLaw_eq_zero_of_notMem C n q hq
    · rw [piecewise_eq_of_notMem _ _ _ (show q ∉ U from ht)]
      exact oneWallLifetimeChartLaw_eq_zero_of_horizon C n q (le_of_not_gt ht)
  rw [he]
  exact (extendStartKernel measurableSet_Icc K).measurable.piecewise hU measurable_const

include R D in
theorem oneWallLifetimeChartLaw_monotone_of_regular : Monotone (oneWallLifetimeChartLaw C) := by
  intro n m hnm q
  apply Measure.le_iff.mpr
  intro S hS
  rw [oneWallLifetimeChartLaw_apply C n q hS,oneWallLifetimeChartLaw_apply C m q hS]
  apply measure_mono_ae
  filter_upwards [oneWallLifetimeChart_consistent_of_regular R D C q.1 hnm] with ω he hω
  exact ⟨(he.2 q.2 hω.2.le) ▸ hω.1,hω.2.trans_le he.1⟩


namespace OneWallLifetimeKernelFamily

variable (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

include R D in
theorem law_apply_eq_iSup_chart_of_regular (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.law x t S = ⨆ n, oneWallLifetimeChartLaw F.charts n (x.1,t) S := by
  let X := F.actual x
  let κ (n : ℕ) := oneWallLifetimeChartClock F.charts n x.1
  let Z (n : ℕ) := oneWallLifetimeChartPath F.charts n x.1
  let A (n : ℕ) := {ω | Z n t ω ∈ S ∧ t < κ n ω}
  let A' (n : ℕ) := {ω | X.path t ω ∈ S ∧ t < κ n ω}
  have hRec := oneWallLifetimeChart_recovers_source_of_regular R D F.charts X
  have hCon : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → κ n ω ≤ κ m ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · exact (oneWallLifetimeChart_consistent_of_regular R D F.charts x.1 hnm).mono
        fun _ h _ => h.1
    · exact Eventually.of_forall fun _ h => (hnm h).elim
  have he (n : ℕ) : A n =ᵐ[P] A' n := by
    filter_upwards [hRec] with ω heω
    change (Z n t ω ∈ S ∧ t < κ n ω) = (X.path t ω ∈ S ∧ t < κ n ω)
    exact propext (and_congr_left fun ht => by
      change oneWallLifetimeChartPath F.charts n x.1 t ω ∈ S ↔ _
      rw [heω.2 n t ht.le])
  have hUnion : (⋃ n, A' n) =ᵐ[P] {ω | X.path t ω ∈ S ∧ (t : WithTop ℝ≥0) < X.lifetime ω} := by
    filter_upwards [hRec] with ω h
    simp only [A',mem_iUnion,mem_ofPred_eq]
    rw [← h.1,lt_iSup_iff]
    exact propext (by simp only [WithTop.coe_lt_coe,exists_and_left]; rfl)
  rw [F.law_apply x t hS]
  change P {ω | X.path t ω ∈ S ∧ (t : WithTop ℝ≥0) < X.lifetime ω} = _
  rw [← measure_congr hUnion,measure_iUnion_eq_iSup_accumulate]
  have hEval (n : ℕ) : oneWallLifetimeChartLaw F.charts n (x.1,t) S = P (A' n) :=
    (oneWallLifetimeChartLaw_apply F.charts n (x.1,t) hS).trans (measure_congr (he n))
  apply iSup_congr
  intro n
  rw [hEval]
  apply measure_congr
  filter_upwards [hCon] with ω he
  simp only [mem_accumulate,A',mem_ofPred_eq]
  apply propext
  constructor
  · rintro ⟨m,hm,hs,ht⟩
    exact ⟨hs,ht.trans_le (he m n hm)⟩
  · rintro ⟨hs,ht⟩
    exact ⟨n,le_rfl,hs,ht⟩

include hNull R D in
theorem measurable_law_of_regular : Measurable (fun q : ↑(insert wall I : Set ℝ) × ℝ≥0 => F.law q.1 q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [F.law_apply_eq_iSup_chart_of_regular R D _ _ hS]
  exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp
    ((measurable_oneWallLifetimeChartLaw_of_regular R D hNull F.charts n).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

/-- The actual source half-closed lifetime kernel. -/
def kernel_of_regular : Kernel (↑(insert wall I : Set ℝ) × ℝ≥0) ℝ :=
  ⟨fun q => F.law q.1 q.2,F.measurable_law_of_regular R D hNull⟩

/-- Use the real observation of the stopping position directly, with zero
measure outside the source state space. -/
def realStartKernel_of_regular : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel (R.isOpen.measurableSet.insert wall) (F.kernel_of_regular R D hNull)

theorem realStartKernel_of_regular_apply_eq_iSup_chart (q : ℝ × ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.realStartKernel_of_regular R D hNull q S =
      ⨆ n, oneWallLifetimeChartLaw F.charts n q S := by
  by_cases hq : q.1 ∈ insert wall I
  · rw [realStartKernel_of_regular,extendStartKernel_apply_of_mem _ _ q hq]
    exact F.law_apply_eq_iSup_chart_of_regular R D ⟨q.1,hq⟩ q.2 hS
  · rw [realStartKernel_of_regular,extendStartKernel_apply_of_notMem _ _ q hq]
    have hstage (n : ℕ) : oneWallLifetimeChartLaw F.charts n q = 0 :=
      oneWallLifetimeChartLaw_eq_zero_of_notMem F.charts n q (fun h => hq (E.chart_subset_state n h))
    simp [hstage]


end OneWallLifetimeKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
