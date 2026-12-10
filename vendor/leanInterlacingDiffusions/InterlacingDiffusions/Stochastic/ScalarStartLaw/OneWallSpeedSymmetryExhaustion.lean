module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryExhaustion

/-! Genuine uncapped compact one-wall laws converge to the actual lifetime
law. Deterministic time caps disappear eventually at each observation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

/-- The uncapped kernel kills at the actual artificial-wall hit. -/
def uncappedChartKernel (n : ℕ) : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel measurableSet_Icc
    ⟨fun q => compactScalarOneWallKernel (F.charts n) q.1 q.2,
      measurable_compactScalarOneWallKernel_of_bcPlus hNull R (E.lower_lt_upper n)
        ((E.physical_wall n).symm ▸ D) ((E.physical_wall n).symm ▸ E.chart_subset n)
        L hb hρ hnoise (F.charts n)⟩

theorem uncappedChartKernel_apply_of_mem (n : ℕ) (q : ℝ × ℝ≥0)
    (hq : q.1 ∈ Icc (E.lower n) (E.upper n)) :
    F.uncappedChartKernel hNull R D L hb hρ hnoise n q =
      compactScalarOneWallKernel (F.charts n) ⟨q.1,hq⟩ q.2 :=
  extendStartKernel_apply_of_mem measurableSet_Icc _ q hq

theorem uncappedChartKernel_apply_of_notMem (n : ℕ) (q : ℝ × ℝ≥0)
    (hq : q.1 ∉ Icc (E.lower n) (E.upper n)) :
    F.uncappedChartKernel hNull R D L hb hρ hnoise n q = 0 :=
  extendStartKernel_apply_of_notMem measurableSet_Icc _ q hq

theorem uncappedChartKernel_mass_le_one (n : ℕ) (q : ℝ × ℝ≥0) :
    F.uncappedChartKernel hNull R D L hb hρ hnoise n q univ ≤ 1 := by
  by_cases hq : q.1 ∈ Icc (E.lower n) (E.upper n)
  · rw [F.uncappedChartKernel_apply_of_mem hNull R D L hb hρ hnoise n q hq]
    let S := F.charts n ⟨q.1,hq⟩
    unfold compactScalarOneWallKernel
    rw [Measure.map_apply ((S.adapted q.2).mono (ℱ.le q.2)).measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
    exact prob_le_one
  · simp [F.uncappedChartKernel_apply_of_notMem hNull R D L hb hρ hnoise n q hq]

theorem eventually_uncappedChartKernel_eq (q : ℝ × ℝ≥0) :
    ∀ᶠ n in atTop, F.uncappedChartKernel hNull R D L hb hρ hnoise n q =
      oneWallLifetimeChartLaw F.charts n q := by
  obtain ⟨j,hj⟩ := scalarInteriorHorizon_covers q.2
  filter_upwards [eventually_ge_atTop j] with n hn
  have ht := hj.trans_le (scalarInteriorHorizon_monotone hn)
  by_cases hq : q.1 ∈ Icc (E.lower n) (E.upper n)
  · rw [F.uncappedChartKernel_apply_of_mem hNull R D L hb hρ hnoise n q hq,
      oneWallLifetimeChartLaw_eq_of_mem F.charts n q hq ht]
  · rw [F.uncappedChartKernel_apply_of_notMem hNull R D L hb hρ hnoise n q hq]
    unfold oneWallLifetimeChartLaw
    have he : {ω | q.2 < oneWallLifetimeChartClock F.charts n q.1 ω} = ∅ := by
      ext ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hq,mem_ofPred_eq,not_lt_zero,
        mem_empty_iff_false]
    rw [he,Measure.restrict_empty,Measure.map_zero]

/-- Signed bounded continuous terminal tests converge along the actual
uncapped chart laws for every start and observation time. -/
theorem integral_uncappedChartKernel_tendsto (q : ℝ × ℝ≥0) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, g y ∂F.uncappedChartKernel hNull R D L hb hρ hnoise n q) atTop
      (𝓝 (∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise q)) := by
  let μ (n : ℕ) := oneWallLifetimeChartLaw F.charts n q
  let ν := F.realStartKernel hNull R D L hb hρ hnoise q
  have hν : ν univ < ⊤ :=
    (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise q).trans_lt ENNReal.one_lt_top
  let : IsFiniteMeasure ν := ⟨hν⟩
  have hsub (n : ℕ) : μ n ≤ ν := by
    apply Measure.le_iff.mpr
    intro S hS
    change μ n S ≤ F.realStartKernel hNull R D L hb hρ hnoise q S
    rw [F.realStartKernel_apply_eq_iSup_chart hNull R D L hb hρ hnoise q hS]
    exact le_iSup (fun j => μ j S) n
  have hmon : Monotone μ := fun n m hnm =>
    oneWallLifetimeChartLaw_monotone F.charts R D L hb hρ hnoise hnm q
  have hm : Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)) := by
    change Tendsto (fun n => μ n univ) atTop
      (𝓝 (F.realStartKernel hNull R D L hb hρ hnoise q univ))
    rw [F.realStartKernel_apply_eq_iSup_chart hNull R D L hb hρ hnoise q MeasurableSet.univ]
    exact tendsto_atTop_iSup (fun n m hnm => (hmon hnm) univ)
  have hr : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) :=
    (ENNReal.continuousAt_toReal hν.ne).tendsto.comp hm
  have hh : Tendsto (fun n => ‖g‖ * (ν.real univ - (μ n).real univ)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x := ν.real univ)).sub hr).const_mul ‖g‖
  have hμ : Tendsto (fun n => ∫ y, g y ∂μ n) atTop (𝓝 (∫ y, g y ∂ν)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
    rw [dist_eq_norm]
    let : IsFiniteMeasure (μ n) := ⟨((hsub n) univ).trans_lt hν⟩
    exact LifetimeScalarKernelFamily.norm_integral_sub_integral_le_mass_sub (hsub n) g
  refine hμ.congr' ?_
  filter_upwards [F.eventually_uncappedChartKernel_eq hNull R D L hb hρ hnoise q] with n hn
  rw [hn]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
