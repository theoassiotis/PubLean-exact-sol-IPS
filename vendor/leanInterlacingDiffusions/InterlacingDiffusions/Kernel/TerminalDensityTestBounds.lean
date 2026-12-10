module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Tactic

/-! Bounded source tests against a terminal subprobability density. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal

namespace InterlacingDiffusions

/-- Equality of the signed real mass with the positive density's mass
recovers almost everywhere positivity from the integral statement. -/
theorem ae_nonneg_of_integral_eq_withDensity_real_mass {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (q : X → ℝ) (hq : Integrable q μ)
    (hMass : (∫ x, q x ∂μ) = (μ.withDensity (fun x => ENNReal.ofReal (q x))).real univ) :
    ∀ᵐ x ∂μ, 0 ≤ q x := by
  have hPos : (∫ x, (Real.toNNReal (q x) : ℝ) ∂μ) =
      (μ.withDensity (fun x => ENNReal.ofReal (q x))).real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => NNReal.coe_nonneg _)
      hq.real_toNNReal.aestronglyMeasurable, measureReal_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    simp only [ENNReal.ofReal, Real.toNNReal_coe]
  have hParts := integral_eq_integral_pos_part_sub_integral_neg_part hq
  rw [hPos, hMass] at hParts
  have hZero : (∫ x, (Real.toNNReal (-q x) : ℝ) ∂μ) = 0 := by
    linarith only [hParts]
  have hNeg := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => NNReal.coe_nonneg _) hq.neg.real_toNNReal).mp hZero
  filter_upwards [hNeg] with x hx
  exact neg_nonpos.mp (Real.toNNReal_eq_zero.mp (NNReal.coe_eq_zero.mp hx))

/-- The mass form of the terminal projection also supplies the sign of
the literal density on its reference measure. -/
theorem ae_nonneg_of_integral_eq_projected_density_mass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (law : Measure Y)
    (q : X → ℝ) (s : X → Y) (hs : Measurable s) (hq : Integrable q μ)
    (hMap : Measure.map s (μ.withDensity (fun x => ENNReal.ofReal (q x))) = law)
    (hMass : (∫ x, q x ∂μ) = law.real univ) :
    ∀ᵐ x ∂μ, 0 ≤ q x := by
  apply ae_nonneg_of_integral_eq_withDensity_real_mass μ q hq
  rw [hMass, ← hMap, measureReal_def, Measure.map_apply hs MeasurableSet.univ, preimage_univ]
  rfl

/-- Uniform bound on every bounded test action, with absolute integrability
of the tested density. The constant is the test bound alone. -/
theorem integrable_mul_and_norm_integral_le_of_terminal_submass {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (q : X → ℝ)
    (hq : Integrable q μ) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hMass : (∫ x, q x ∂μ) ≤ 1)
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    Integrable (fun x => q x * f x) μ ∧
      (∫ x, ‖q x * f x‖ ∂μ) ≤ M ∧ ‖∫ x, q x * f x ∂μ‖ ≤ M := by
  have hPoint : ∀ᵐ x ∂μ, ‖q x * f x‖ ≤ M * q x := by
    filter_upwards [hNonneg,hBound] with x hqX hfX
    rw [norm_mul, Real.norm_of_nonneg hqX, mul_comm M]
    exact mul_le_mul_of_nonneg_left hfX hqX
  have hi := (hq.const_mul M).mono' (hq.aestronglyMeasurable.mul hf) hPoint
  have hIntNorm : (∫ x, ‖q x * f x‖ ∂μ) ≤ M := by
    calc
      _ ≤ ∫ x, M * q x ∂μ := integral_mono_ae hi.norm (hq.const_mul M) hPoint
      _ = M * ∫ x, q x ∂μ := integral_const_mul _ _
      _ ≤ M := mul_le_of_le_one_right hM hMass
  exact ⟨hi, hIntNorm, (norm_integral_le_integral_norm _).trans hIntNorm⟩

/-- The same uniform absolute bound with the sup norm of a compactly
supported continuous test. -/
theorem integrable_mul_and_norm_integral_le_of_compact_terminal_test {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (q : X → ℝ) (hq : Integrable q μ) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hMass : (∫ x, q x ∂μ) ≤ 1) (f : C_c(X, ℝ)) :
    Integrable (fun x => q x * f x) μ ∧
      (∫ x, ‖q x * f x‖ ∂μ) ≤ ‖f.toBoundedContinuousFunction‖ ∧
      ‖∫ x, q x * f x ∂μ‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
  integrable_mul_and_norm_integral_le_of_terminal_submass μ q hq hNonneg hMass
    f f.continuous.measurable.aestronglyMeasurable (norm_nonneg _)
    (Eventually.of_forall (fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x))

/-- The measured second marginal gives the source test equation for each
Borel function of the second coordinate. -/
theorem integral_mul_snd_eq_of_terminal_density_pushforward {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure (X × Y)) (ν : Measure Y)
    (q : X × Y → ℝ) (hq : AEMeasurable q μ) (hn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hMap : Measure.map Prod.snd (μ.withDensity (fun x => ENNReal.ofReal (q x))) = ν)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ x, q x * f x.2 ∂μ) = ∫ y, f y ∂ν := by
  rw [← hMap, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hq.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

end InterlacingDiffusions
