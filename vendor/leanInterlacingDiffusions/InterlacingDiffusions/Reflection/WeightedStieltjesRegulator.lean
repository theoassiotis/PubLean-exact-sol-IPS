module

public import InterlacingDiffusions.Reflection.StieltjesPrimitive
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The Stieltjes regulator after multiplication by a continuous
nonnegative coordinate derivative has exactly the weighted measure. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- The normalized primitive of an actual Stieltjes regulator, after
multiplying by a nonnegative continuous weight. -/
def weightedStieltjesRegulator (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) : StieltjesFunction ℝ≥0 where
  toFun := stieltjesPrimitive k w
  mono' := by
    intro s t hst
    apply sub_nonneg.mp
    rw [stieltjesPrimitive_increment k hw.continuousOn hst le_rfl]
    exact integral_nonneg hw₀
  right_continuous' _ :=
    (continuous_stieltjesPrimitive k hk hw).continuousAt.continuousWithinAt

@[simp] theorem weightedStieltjesRegulator_apply (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) (t : ℝ≥0) :
    weightedStieltjesRegulator k hk w hw hw₀ t = stieltjesPrimitive k w t := rfl

theorem continuous_weightedStieltjesRegulator (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) :
    Continuous (weightedStieltjesRegulator k hk w hw hw₀) :=
  continuous_stieltjesPrimitive k hk hw

/-- The transformed regulator has precisely the original measure weighted
by the derivative. Every original no-charge condition persists. -/
theorem weightedStieltjesRegulator_measure (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) :
    (weightedStieltjesRegulator k hk w hw hw₀).measure =
      k.measure.withDensity (fun t => ENNReal.ofReal (w t)) := by
  let k' := weightedStieltjesRegulator k hk w hw hw₀
  have hk' := continuous_weightedStieltjesRegulator k hk w hw hw₀
  apply Measure.ext_of_Icc
  intro s t hst
  have hn : k.measure {s} = 0 := by
    rw [← Icc_self,StieltjesFunction.measure_Icc,
      hk.continuousAt.continuousWithinAt.leftLim_eq,sub_self,ENNReal.ofReal_zero]
  have hi : IntegrableOn w (Icc s t) k.measure := hw.continuousOn.integrableOn_Icc
  change k'.measure (Icc s t) = _
  rw [StieltjesFunction.measure_Icc,hk'.continuousAt.continuousWithinAt.leftLim_eq,
    withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hw₀)]
  change ENNReal.ofReal (stieltjesPrimitive k w t - stieltjesPrimitive k w s) = _
  rw [stieltjesPrimitive_increment k hw.continuousOn hst le_rfl,
    integral_Icc_eq_integral_Ioc' hn]

/-- A positive lower bound on the continuous coordinate derivative
controls the original physical push by the accumulated transformed push. -/
theorem stieltjesPrimitive_increment_ge_of_weight_lower (k : StieltjesFunction ℝ≥0)
    {w : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t) (hw : ContinuousOn w (Icc 0 t))
    {m : ℝ} (hm : ∀ r ∈ Ioc s t, m ≤ w r) :
    m * (k t-k s) ≤ stieltjesPrimitive k w t - stieltjesPrimitive k w s := by
  rw [stieltjesPrimitive_increment k hw hst le_rfl]
  have hInt : IntegrableOn w (Ioc s t) k.measure :=
    (integrableOn_stieltjesPrefix k hw).mono_set (fun r hr => ⟨zero_le,hr.2⟩)
  let : IsFiniteMeasure (k.measure.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, k.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h := integral_mono_ae (integrable_const m) hInt ((ae_restrict_mem measurableSet_Ioc).mono hm)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,k.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hst)),smul_eq_mul,mul_comm] at h
  exact h

end InterlacingDiffusions.Reflection
