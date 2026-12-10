module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.UrysohnsLemma

/-! Bounded continuous comparisons imply the corresponding comparison
on Borel events, with the same additive error. -/

@[expose] public section
open Set Function MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions

/-- An additive comparison for continuous tests in `[0,1]` controls the
measures of all Borel sets with the same error. -/
theorem measure_le_add_of_bounded_continuous_tests
    {A : Type*} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ ν : Measure A)
    [μ.InnerRegular] [ν.OuterRegular] (δ : ℝ≥0∞)
    (hTest : ∀ f : A → ℝ≥0∞, Continuous f → (∀ x, f x ≤ 1) →
      (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ∂ν) + δ)
    (S : Set A) (hS : MeasurableSet S) : μ S ≤ ν S + δ := by
  have hCompact (K : Set A) (hK : IsCompact K) : μ K ≤ ν K + δ := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨U,hKU,hU,hνU⟩ := K.exists_isOpen_le_add ν (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨f,hfK,_,hfU,hfBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let H (x : A) := ENNReal.ofReal (f x)
    have hH : Continuous H := ENNReal.continuous_ofReal.comp f.continuous
    have hH₁ (x : A) : H x ≤ 1 := ENNReal.ofReal_le_one.mpr (hfBound x).2
    have hKle (x : A) : K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ H x := by
      by_cases hx : x ∈ K
      · simp [H,indicator_of_mem hx,hfK hx]
      · rw [indicator_of_notMem hx]
        exact bot_le
    have hUle (x : A) : H x ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hH₁ x
      · have hz : f x = 0 := notMem_support.mp fun h => hx (hfU (subset_tsupport _ h))
        simp [H,hz,indicator_of_notMem hx]
    calc
      μ K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, H x ∂μ := lintegral_mono hKle
      _ ≤ (∫⁻ x, H x ∂ν) + δ := hTest H hH hH₁
      _ ≤ ν U + δ := add_le_add
        ((lintegral_mono hUle).trans_eq (lintegral_indicator_one hU.measurableSet)) le_rfl
      _ ≤ (ν K + δ) + ε := by
        rw [add_right_comm]
        exact add_le_add hνU le_rfl
  rw [hS.measure_eq_iSup_isCompact μ]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK =>
    (hCompact K hK).trans (add_le_add (measure_mono hKS) le_rfl)

end InterlacingDiffusions
