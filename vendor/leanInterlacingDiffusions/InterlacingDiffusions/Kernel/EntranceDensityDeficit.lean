module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A local one-sided comparison to a reference measure survives taking a
pointwise limit of densities. The error is the mass of the positive part of
the density difference on the observation set. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal Topology

namespace InterlacingDiffusions

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- An additive comparison on all measurable subsets of `S` controls the
integrated density deficit on `S`. -/
theorem density_deficit_le_of_local_comparison {S : Set A} (hS : MeasurableSet S)
    {f b : A → ℝ≥0∞} (hf : Measurable f) (hb : Measurable b)
    (hMass : (μ.withDensity f) S ≠ ∞) {δ : ℝ≥0∞}
    (hComp : ∀ T ⊆ S, MeasurableSet T → (μ.withDensity b) T ≤ (μ.withDensity f) T + δ) :
    (∫⁻ y in S, (b y - f y) ∂μ) ≤ δ := by
  let U := {y | f y < b y}
  let T := U ∩ S
  have hTS : T ⊆ S := inter_subset_right
  have hU : MeasurableSet U := measurableSet_lt hf hb
  have hT : MeasurableSet T := hU.inter hS
  have hSupport : support (fun y => b y - f y) ⊆ U := by
    intro y hy
    exact lt_of_not_ge (fun h => hy (tsub_eq_zero_iff_le.2 h))
  have hEq : (∫⁻ y in T, (b y - f y) ∂μ) + (∫⁻ y in T, f y ∂μ) = ∫⁻ y in T, b y ∂μ := by
    rw [← lintegral_add_right _ hf]
    exact lintegral_congr_ae ((ae_restrict_mem hT).mono fun _ hy => tsub_add_cancel_of_le hy.1.le)
  have hFinite : (∫⁻ y in T, f y ∂μ) ≠ ∞ := by
    rw [← withDensity_apply _ hT]
    exact ne_top_of_le_ne_top hMass (measure_mono hTS)
  have hBound := hComp T hTS hT
  rw [withDensity_apply _ hT, withDensity_apply _ hT, ← hEq, add_comm _ δ] at hBound
  have hRestore : (∫⁻ y in U, (b y - f y) ∂(μ.restrict S)) = ∫⁻ y in T, (b y - f y) ∂μ := by
    rw [Measure.restrict_restrict hU]
  rw [← setLIntegral_eq_of_support_subset (μ := μ.restrict S) hSupport, hRestore]
  exact (ENNReal.add_le_add_iff_right hFinite).mp hBound

/-- A local density deficit remains bounded under almost-everywhere limits,
so it bounds the mass lost relative to the limiting reference measure. -/
theorem density_lower_mass_of_ae_limits_of_deficit {S : Set A} (hS : MeasurableSet S)
    (F B : ℕ → A → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) (hB : ∀ j, Measurable (B j))
    {f b : A → ℝ≥0∞} (hf : Measurable f)
    (hLimit : ∀ᵐ y ∂μ.restrict S, Tendsto (fun j => F j y) atTop (𝓝 (f y)) ∧
      Tendsto (fun j => B j y) atTop (𝓝 (b y)) ∧ b y ≠ ∞)
    {δ : ℝ≥0∞} (hDef : ∀ᶠ j in atTop, (∫⁻ y in S, (B j y - F j y) ∂μ) ≤ δ) :
    (μ.withDensity b) S ≤ (μ.withDensity f) S + δ := by
  have hDefLim : (∫⁻ y in S, (b y - f y) ∂μ) ≤ δ := calc
    _ = ∫⁻ y in S, liminf (fun j => B j y - F j y) atTop ∂μ :=
      lintegral_congr_ae (hLimit.mono fun _ h =>
        (ENNReal.Tendsto.sub h.2.1 h.1 (Or.inl h.2.2)).liminf_eq.symm)
    _ ≤ liminf (fun j => ∫⁻ y in S, (B j y - F j y) ∂μ) atTop :=
      lintegral_liminf_le (fun j => (hB j).sub (hF j))
    _ ≤ δ := by simpa only [liminf_const] using liminf_le_liminf hDef
  rw [withDensity_apply _ hS, withDensity_apply _ hS]
  calc
    _ ≤ ∫⁻ y in S, (f y + (b y - f y)) ∂μ := lintegral_mono (fun _ => le_add_tsub)
    _ = _ + ∫⁻ y in S, (b y - f y) ∂μ := lintegral_add_left hf _
    _ ≤ _ := add_le_add_right hDefLim _

end InterlacingDiffusions
