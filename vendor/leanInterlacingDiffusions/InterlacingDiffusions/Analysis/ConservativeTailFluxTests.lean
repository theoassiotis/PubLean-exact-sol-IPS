module

public import InterlacingDiffusions.Analysis.ScalarDiffusionBoundedTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integrated compact tests for the probability flux of a conservative
scalar diffusion. The test primitive may be nonzero at one end. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Function
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions

/-- Integrating a compact test's primitive against a finite law equals
integrating the test against the law's upper tails. -/
theorem integral_lowerPrimitive_eq_integral_upperTail
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ψ : ℝ → ℝ) (hψ : Integrable ψ) :
    (∫ y, (∫ x in Iic y, ψ x) ∂μ) = ∫ x, ψ x * μ.real (Ici x) := by
  let A : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  let f : ℝ × ℝ → ℝ := A.indicator (ψ ∘ Prod.fst)
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hf : Integrable f (volume.prod μ) := (hψ.comp_fst μ).indicator hA
  calc
    _ = ∫ y, (∫ x, f (x,y)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (∫ x in Iic y, ψ x) = ∫ x, f (x,y)
        rw [← integral_indicator measurableSet_Iic]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by rfl
    _ = ∫ x, (∫ y, f (x,y) ∂μ) := by
      have hi : Integrable (uncurry (fun x y => f (x,y))) (volume.prod μ) := hf
      exact (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (∫ y, (Ici x).indicator (fun _ => ψ x) y ∂μ) = _
        rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]

section CompactPrimitive

variable {ψ : ℝ → ℝ} {l u : ℝ}

theorem integral_lowerPrimitive_eq_interval
    (hl : ∀ x ≤ l, ψ x = 0) (y : ℝ) :
    (∫ x in Iic y, ψ x) = ∫ x in l..y, ψ x := by
  by_cases h : l ≤ y
  · rw [intervalIntegral.integral_of_le h,← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ≤ l
      · simp only [indicator_apply,hl x hx,ite_self]
      · have he : x ∈ Iic y ↔ x ∈ Ioc l y := ⟨fun hy => ⟨lt_of_not_ge hx,hy⟩,fun hy => hy.2⟩
        by_cases ht : x ∈ Iic y
        · rw [indicator_of_mem ht,indicator_of_mem (he.mp ht)]
        · rw [indicator_of_notMem ht,indicator_of_notMem (mt he.mpr ht)]
  · rw [intervalIntegral.integral_of_ge (le_of_not_ge h)]
    have hL : (∫ x in Iic y, ψ x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Iic y) measurableSet_Iic] with x hx
      exact hl x (hx.trans (le_of_not_ge h))
    have hR : (∫ x in Ioc y l, ψ x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc y l) measurableSet_Ioc] with x hx
      exact hl x hx.2
    rw [hL,hR,neg_zero]

theorem hasDerivAt_integral_lowerPrimitive
    (hψ : Continuous ψ) (hl : ∀ x ≤ l, ψ x = 0) (y : ℝ) :
    HasDerivAt (fun y => ∫ x in Iic y, ψ x) (ψ y) y := by
  simp_rw [integral_lowerPrimitive_eq_interval hl]
  exact intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable l y)
    hψ.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt

theorem contDiff_integral_lowerPrimitive
    (hψ : ContDiff ℝ 1 ψ) (hl : ∀ x ≤ l, ψ x = 0) :
    ContDiff ℝ 2 (fun y => ∫ x in Iic y, ψ x) := by
  have hD (y : ℝ) := hasDerivAt_integral_lowerPrimitive hψ.continuous hl y
  change ContDiff ℝ (1+1) (fun y => ∫ x in Iic y, ψ x)
  refine contDiff_succ_iff_deriv.mpr ⟨fun y => (hD y).differentiableAt,by norm_num,?_⟩
  simpa only [show deriv (fun y => ∫ x in Iic y, ψ x) = ψ from funext fun y => (hD y).deriv] using hψ

end CompactPrimitive

theorem integral_generator_primitive_eq_flux_test
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (p dp : ℝ → ℝ) (hP : ContinuousOn p I) (hDP : ContinuousOn dp I)
    (hDeriv : ∀ x ∈ I, HasDerivAt p (dp x) x)
    {l u : ℝ} (hlu : l ≤ u) (hI : Icc l u ⊆ I)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hSupp : tsupport ψ ⊆ Ioo l u) :
    let W (x : ℝ) := (b x-deriv a x) * p x - a x * dp x
    (∫ x in l..u, p x * (a x * deriv ψ x + b x * ψ x)) = ∫ x in l..u, ψ x * W x := by
  intro W
  have hA (x : ℝ) (hx : x ∈ I) : HasDerivAt a (deriv a x) x :=
    ((R.diffusion.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hDA : ContinuousOn (deriv a) I := by
    have hd : ContDiffOn ℝ 0 (derivWithin a I) I :=
      R.diffusion.derivWithin R.isOpen.uniqueDiffOn (by norm_num)
    exact hd.continuousOn.congr
      (fun x hx => ((hA x hx).hasDerivWithinAt.derivWithin (R.isOpen.uniqueDiffOn x hx)).symm)
  have hABox := R.diffusion.continuousOn.mono hI
  have hBBox := R.drift.mono hI
  have hPBox := hP.mono hI
  have hDPBox := hDP.mono hI
  have hDABox := hDA.mono hI
  have hψBox := hψ.continuous.continuousOn (s := Icc l u)
  have hDψBox := (hψ.continuous_deriv (by norm_num)).continuousOn (s := Icc l u)
  have hX l₀ (hl₀ : l₀ ∉ Ioo l u) : ψ l₀ = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hl => hl₀ (hSupp hl))
  have hb0 : ψ l = 0 := hX l (by simp)
  have hb1 : ψ u = 0 := hX u (by simp)
  have hW : ContinuousOn W (Icc l u) := (((hBBox.sub hDABox).mul hPBox).sub (hABox.mul hDPBox))
  let f (x : ℝ) := a x * p x
  let df (x : ℝ) := deriv a x * p x + a x * dp x
  have hf : ContinuousOn f (Icc l u) := hABox.mul hPBox
  have hdf : ContinuousOn df (Icc l u) := (hDABox.mul hPBox).add (hABox.mul hDPBox)
  have hDf (x : ℝ) (hx : x ∈ Icc l u) : HasDerivAt f (df x) x :=
    (hA x (hI hx)).mul (hDeriv x (hI hx))
  have hIBP : (∫ x in l..u, f x * deriv ψ x) = -(∫ x in l..u, df x * ψ x) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by simpa only [uIcc_of_le hlu] using hf) (by simpa only [uIcc_of_le hlu] using hψBox)
      (fun x hx => hDf x (Ioo_subset_Icc_self (by simpa only [min_eq_left hlu,max_eq_right hlu] using hx)))
      (fun x _ => (hψ.differentiable (by norm_num) x).hasDerivAt)
      (hdf.intervalIntegrable_of_Icc hlu) (hDψBox.intervalIntegrable_of_Icc hlu)
    simpa only [hb0,hb1,mul_zero,sub_zero,zero_sub] using h
  have hInt₁ : IntervalIntegrable (fun x => f x * deriv ψ x) volume l u :=
    (hf.mul hDψBox).intervalIntegrable_of_Icc hlu
  have hInt₂ : IntervalIntegrable (fun x => p x * b x * ψ x) volume l u :=
    ((hPBox.mul hBBox).mul hψBox).intervalIntegrable_of_Icc hlu
  have hInt₃ : IntervalIntegrable (fun x => -(df x * ψ x)) volume l u :=
    (hdf.mul hψBox).neg.intervalIntegrable_of_Icc hlu
  calc
    _ = (∫ x in l..u, f x * deriv ψ x) + (∫ x in l..u, p x * b x * ψ x) := by
      rw [← intervalIntegral.integral_add hInt₁ hInt₂]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [f]
      ring
    _ = _ := by
      rw [hIBP,← intervalIntegral.integral_neg,← intervalIntegral.integral_add hInt₃ hInt₂]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [df,W]
      ring

end InterlacingDiffusions
