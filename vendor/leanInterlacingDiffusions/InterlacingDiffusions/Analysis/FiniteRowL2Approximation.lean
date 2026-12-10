module

public import InterlacingDiffusions.Analysis.L2BoundedIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Finite transition rows can share one bounded continuous approximation
with their original reference measure. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Analysis

private theorem tends_boundedContinuous_rowLp
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) (fs : ℕ → ℝ →ᵇ ℝ)
    (h : Tendsto (fun n => BoundedContinuousFunction.toLp 2 ν ℝ (fs n))
      atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => BoundedContinuousFunction.toLp 2 μ ℝ (fs n))
      atTop (𝓝 ((hg.mono_measure hμν).toLp g)) := by
  have hle : μ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using hμν
  let D : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have hEval (n : ℕ) : D (BoundedContinuousFunction.toLp 2 ν ℝ (fs n)) =
      BoundedContinuousFunction.toLp 2 μ ℝ (fs n) := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle _).trans
      (((BoundedContinuousFunction.coeFn_toLp 2 ν ℝ (fs n)).filter_mono
        (Measure.absolutelyContinuous_of_le hμν).ae_le).trans
          (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (fs n)).symm)
  have hLim : D (hg.toLp g) = (hg.mono_measure hμν).toLp g := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle _).trans
      ((hg.coeFn_toLp.filter_mono (Measure.absolutelyContinuous_of_le hμν).ae_le).trans
        (hg.mono_measure hμν).coeFn_toLp.symm)
  have hD : Tendsto (fun n => D (BoundedContinuousFunction.toLp 2 ν ℝ (fs n))) atTop
      (𝓝 (D (hg.toLp g))) := (D.continuous.tendsto (hg.toLp g)).comp h
  simpa only [hEval, hLim] using hD

/-- Bounds on continuous real tests pass through the L² closures for
two actual rows and the same finite reference measure. -/
theorem finite_rows_bounds_of_boundedContinuous
    (ν μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (M D : ℝ)
    (hBounds : ∀ f : ℝ →ᵇ ℝ,
      ‖∫ y, f y ∂μ₁‖ ≤ M * ‖BoundedContinuousFunction.toLp 2 ν ℝ f‖ ∧
      ‖(∫ y, f y ∂μ₁) - ∫ y, f y ∂μ₂‖ ≤
        M * ‖BoundedContinuousFunction.toLp 2 ν ℝ f‖ * D)
    (g : ℝ → ℝ) (hg : Measurable g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    (gν : Lp ℝ 2 ν) (hν : (fun y => gν y) =ᵐ[ν] g) :
    ‖∫ y, g y ∂μ₁‖ ≤ M * ‖gν‖ ∧
      ‖(∫ y, g y ∂μ₁) - ∫ y, g y ∂μ₂‖ ≤ M * ‖gν‖ * D := by
  let ν' := ν + μ₁ + μ₂
  let _ : IsFiniteMeasure ν' := inferInstanceAs (IsFiniteMeasure (ν + μ₁ + μ₂))
  have hνle : ν ≤ ν' := Measure.le_add_right (Measure.le_add_right le_rfl)
  have h₁le : μ₁ ≤ ν' := Measure.le_add_right (Measure.le_add_left le_rfl)
  have h₂le : μ₂ ≤ ν' := Measure.le_add_left le_rfl
  have hp : MemLp g 2 ν' :=
    (memLp_top_of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)).mono_exponent le_top
  let g' := hp.toLp g
  let toLp := BoundedContinuousFunction.toLp (E := ℝ) 2 ν' ℝ
  have hd : DenseRange toLp := BoundedContinuousFunction.toLp_denseRange ℝ ν' ℝ (by norm_num)
  obtain ⟨zs, hz, ht⟩ := mem_closure_iff_seq_limit.mp (hd g')
  choose fs hfs using hz
  have ht' : Tendsto (fun n => toLp (fs n)) atTop (𝓝 (hp.toLp g)) := by simp only [hfs]; exact ht
  have hνeq : (hp.mono_measure hνle).toLp g = gν :=
    Lp.ext ((hp.mono_measure hνle).coeFn_toLp.trans hν.symm)
  have hNorm := (tends_boundedContinuous_rowLp hνle hp fs ht').norm
  rw [hνeq] at hNorm
  have hInt (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≤ ν') :
      Tendsto (fun n => ∫ y, fs n y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
    have hL := (continuous_l2_integral_of_finite μ).tendsto ((hp.mono_measure hμ).toLp g)
    have h := hL.comp (tends_boundedContinuous_rowLp hμ hp fs ht')
    have he (n : ℕ) : (∫ y, BoundedContinuousFunction.toLp 2 μ ℝ (fs n) y ∂μ) =
        ∫ y, fs n y ∂μ :=
      integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (fs n))
    have he' : (∫ y, (hp.mono_measure hμ).toLp g y ∂μ) = ∫ y, g y ∂μ :=
      integral_congr_ae (hp.mono_measure hμ).coeFn_toLp
    change Tendsto (fun n => ∫ y, BoundedContinuousFunction.toLp 2 μ ℝ (fs n) y ∂μ)
      atTop (𝓝 (∫ y, (hp.mono_measure hμ).toLp g y ∂μ)) at h
    simpa only [he, he'] using h
  exact ⟨le_of_tendsto_of_tendsto (hInt μ₁ h₁le).norm (hNorm.const_mul M)
      (Eventually.of_forall fun n => (hBounds (fs n)).1),
    le_of_tendsto_of_tendsto ((hInt μ₁ h₁le).sub (hInt μ₂ h₂le)).norm
      ((hNorm.const_mul M).mul_const D) (Eventually.of_forall fun n => (hBounds (fs n)).2)⟩

end InterlacingDiffusions.Analysis
