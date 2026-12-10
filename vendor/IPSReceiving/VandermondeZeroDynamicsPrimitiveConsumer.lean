import VandermondeZeroDynamicsConsumer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

/-- Literal Lebesgue drift primitive from time zero. -/
def vandermondeTimePrimitive {Ω : Type*} (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal ω

theorem vandermondeTimePrimitive_adapted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {g : ℝ≥0 → Ω → ℝ} (hg : IsStronglyProgressive F g) :
    StronglyAdapted F (vandermondeTimePrimitive g) := by
  intro t
  let clip (r : ℝ) : Iic t := ⟨min r.toNNReal t,mem_Iic.mpr (min_le_right _ _)⟩
  have hClip : Measurable clip := (measurable_real_toNNReal.min measurable_const).subtype_mk
  let m := F t
  let G (z : ℝ × Ω) := g (clip z.1) z.2
  have hMap : @Measurable (ℝ × Ω) (Iic t × Ω) ((borel ℝ).prod m)
      (Subtype.instMeasurableSpace.prod m) (fun z => (clip z.1,z.2)) :=
    (hClip.comp (@measurable_fst ℝ Ω _ m)).prodMk (@measurable_snd ℝ Ω _ m)
  have hG : @StronglyMeasurable (ℝ × Ω) ℝ _ ((borel ℝ).prod m) G := by
    exact (hg t).comp_measurable hMap
  have hInt := hG.integral_prod_left' (μ := volume.restrict (Ioc 0 (t : ℝ)))
  have he : vandermondeTimePrimitive g t = fun ω => ∫ r in Ioc 0 (t : ℝ), G (r,ω) := by
    funext ω
    rw [vandermondeTimePrimitive,intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ hr.1.le]
      exact hr.2)
    simp only [G,clip,min_eq_left hrt]
  exact he ▸ hInt

theorem vandermondeState_isStronglyProgressive
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [BorelSpace E] {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) {g : E → ℝ} (hg : Measurable g) :
    IsStronglyProgressive F (fun t ω => g (X t ω)) :=
  fun t => (hg.comp ((hXa.isStronglyProgressive_of_continuous hXc) t).measurable).stronglyMeasurable

/-- Interval integrability of a nonnegative-time path from zero suffices
for the primitive's continuity. The real-to-NNReal extension is constant
on the negative half-line. -/
theorem vandermondeTimePrimitive_continuous
    {Ω : Type*} {g : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hI : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => g r.toNNReal ω) volume 0 (t : ℝ)) :
    Continuous (fun t => vandermondeTimePrimitive g t ω) := by
  have hI₀ (r : ℝ) : IntervalIntegrable (fun u : ℝ => g u.toNNReal ω) volume 0 r := by
    by_cases hr : 0 ≤ r
    · simpa only [Real.coe_toNNReal _ hr] using hI r.toNNReal
    · have he : EqOn (fun u : ℝ => g u.toNNReal ω) (fun _ => g 0 ω) (uIoc 0 r) := by
        intro u hu
        rw [uIoc_of_ge (le_of_not_ge hr)] at hu
        change g u.toNNReal ω = g 0 ω
        rw [Real.toNNReal_eq_zero.mpr hu.2]
      exact (intervalIntegrable_congr he).mpr (continuous_const.intervalIntegrable 0 r)
  exact (intervalIntegral.continuous_primitive (fun a b => (hI₀ a).symm.trans (hI₀ b)) 0).comp
    NNReal.continuous_coe

theorem vandermondeTimePrimitive_zero {Ω : Type*} (g : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    vandermondeTimePrimitive g 0 ω = 0 := by simp [vandermondeTimePrimitive]

/-- Product rule for two Lebesgue primitives with arbitrary constants of
integration. The derivatives are recovered a.e. from interval integrability. -/
theorem integral_product_primitive_rule {g h : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) (hh : IntervalIntegrable h volume 0 t)
    (c d : ℝ) :
    let G := fun r => c + ∫ v in (0 : ℝ)..r, g v
    let H := fun r => d + ∫ v in (0 : ℝ)..r, h v
    (∫ r in (0 : ℝ)..t, g r * H r + G r * h r) = G t * H t - c * d := by
  intro G H
  have hConst (k : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => k) 0 t := by
    unfold AbsolutelyContinuousOnInterval
    simpa only [dist_self,Finset.sum_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ)) _ (𝓝 0))
  have hG : AbsolutelyContinuousOnInterval G 0 t :=
    (hConst c).fun_add
      (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hH : AbsolutelyContinuousOnInterval H 0 t :=
    (hConst d).fun_add
      (hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hEq := hG.integral_deriv_mul_eq_sub hH
  have hD₁ : ∀ᵐ r : ℝ, r ∈ uIcc 0 t → HasDerivAt G (g r) r := by
    filter_upwards [hg.ae_hasDerivAt_integral] with r hr hrt
    exact (hasDerivAt_const _ _).add (hr hrt 0 (by simp)) |>.congr_deriv (zero_add _)
  have hD₂ : ∀ᵐ r : ℝ, r ∈ uIcc 0 t → HasDerivAt H (h r) r := by
    filter_upwards [hh.ae_hasDerivAt_integral] with r hr hrt
    exact (hasDerivAt_const _ _).add (hr hrt 0 (by simp)) |>.congr_deriv (zero_add _)
  have he : (∫ r in (0 : ℝ)..t, g r * H r + G r * h r) =
      (∫ r in (0 : ℝ)..t, deriv G r * H r + G r * deriv H r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD₁,hD₂] with r hr₁ hr₂ hr
    rw [(hr₁ (uIoc_subset_uIcc hr)).deriv,(hr₂ (uIoc_subset_uIcc hr)).deriv]
  rw [he,hEq]
  simp [G,H]

#print axioms vandermondeTimePrimitive_adapted
#print axioms vandermondeTimePrimitive_continuous
#print axioms integral_product_primitive_rule

end ExactSolIPS
