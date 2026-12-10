module

public import InfiniteDyson.FiniteDysonGaussianBackward
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint terminal-time continuity of the actual finite Gaussian Dyson action. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology CompactlySupported

set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000

namespace InfiniteDyson
noncomputable section
open InterlacingDiffusions

/-- A fixed standard Gaussian product probability measure. -/
def finiteStandardGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (finiteStandardGaussian n) := by
  unfold finiteStandardGaussian
  infer_instance

/-- Gaussian action in fixed standard coordinates. -/
def finiteGaussianStandardAction {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ z, F (fun i => Real.sqrt t * z i + x i) ∂finiteStandardGaussian n

/-- Bounded measurable tests continuous at the terminal point have the genuine
joint zero-time limit, by dominated convergence under a fixed probability law. -/
theorem tendsto_finiteGaussianStandardAction_zero {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀ y, ‖F y‖ ≤ C) {x : Fin n → ℝ} (hx : ContinuousAt F x) :
    Tendsto (fun q : ℝ × (Fin n → ℝ) => finiteGaussianStandardAction F q.1 q.2)
      (𝓝 (0, x)) (𝓝 (F x)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := finiteStandardGaussian n) (l := 𝓝 ((0 : ℝ), x))
    (F := fun q z => F (fun i => Real.sqrt q.1 * z i + q.2 i))
    (f := fun _ => F x) (fun _ => C)
    (Filter.Eventually.of_forall fun q =>
      (hF.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q =>
      Filter.Eventually.of_forall fun z => hbound _)
    (integrable_const C)
    (Filter.Eventually.of_forall fun z => by
      have hc : Continuous (fun q : ℝ × (Fin n → ℝ) =>
          fun i => Real.sqrt q.1 * z i + q.2 i) := by fun_prop
      have hlc : Tendsto (fun q : ℝ × (Fin n → ℝ) =>
          fun i => Real.sqrt q.1 * z i + q.2 i) (𝓝 (0, x)) (𝓝 x) := by
        simpa only [Real.sqrt_zero, zero_mul, zero_add] using
          (hc.continuousAt (x := ((0 : ℝ), x))).tendsto
      exact hx.tendsto.comp hlc)
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul, finiteGaussianStandardAction] using h

/-- The actual scalar affine standardization of the Gaussian law. -/
theorem map_standardGaussian_affine {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt t * z + a) =
      gaussianReal a t.toNNReal := by
  have hv : (NNReal.mk (Real.sqrt t ^ 2) (sq_nonneg _) : ℝ≥0) = t.toNNReal := by
    apply NNReal.coe_injective
    change Real.sqrt t ^ 2 = max t 0
    rw [Real.sq_sqrt ht.le, max_eq_left ht.le]
  change Measure.map ((fun z : ℝ => z + a) ∘ (fun z : ℝ => Real.sqrt t * z))
    (gaussianReal 0 1) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one, hv, gaussianReal_map_add_const, zero_add]

/-- The exact finite product change of Gaussian coordinates. -/
theorem map_finiteStandardGaussian_affine {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) :
    (finiteStandardGaussian n).map (fun z i => Real.sqrt t * z i + x i) =
      Measure.pi (fun i => gaussianReal (x i) t.toNNReal) := by
  have hm (i : Fin n) : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt t * z + x i) =
      gaussianReal (x i) t.toNNReal := map_standardGaussian_affine ht (x i)
  have (i : Fin n) : IsProbabilityMeasure
      ((gaussianReal 0 1).map (fun z : ℝ => Real.sqrt t * z + x i)) := by
    rw [hm i]
    infer_instance
  rw [finiteStandardGaussian]
  rw [Measure.pi_map_pi (f := fun i : Fin n => fun z : ℝ => Real.sqrt t * z + x i)
    (μ := fun _ : Fin n => gaussianReal 0 1) (fun i => by fun_prop)]
  congr 1
  funext i
  exact hm i

/-- A genuine product Gaussian action equals its actual product-density integral. -/
theorem finiteGaussianStandardAction_eq_density {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) :
    finiteGaussianStandardAction F t x =
      ∫ y, (∏ i, gaussianHeatPDF t (x i) (y i)) * F y := by
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hp : Measure.pi (fun i : Fin n => gaussianReal (x i) t.toNNReal) =
      volume.withDensity (fun y : Fin n → ℝ =>
        ∏ i, ENNReal.ofReal (gaussianHeatPDF t (x i) (y i))) := by
    have hscalar (i : Fin n) : gaussianReal (x i) t.toNNReal =
        volume.withDensity (fun y => ENNReal.ofReal (gaussianHeatPDF t (x i) y)) := by
      exact gaussianReal_of_var_ne_zero (x i) hv
    have (i : Fin n) : IsProbabilityMeasure
        (volume.withDensity (fun y => ENNReal.ofReal (gaussianHeatPDF t (x i) y))) := by
      rw [← hscalar i]
      infer_instance
    simp_rw [hscalar]
    exact pi_withDensity_scalar volume _ (fun i =>
      (measurable_gaussianPDFReal (x i) t.toNNReal).ennreal_ofReal)
  have he := integral_map (μ := finiteStandardGaussian n)
    (φ := fun z : Fin n → ℝ => fun i => Real.sqrt t * z i + x i)
    (show AEMeasurable (fun z : Fin n → ℝ => fun i => Real.sqrt t * z i + x i)
      (finiteStandardGaussian n) from (by fun_prop : Measurable
        (fun z : Fin n → ℝ => fun i => Real.sqrt t * z i + x i)).aemeasurable)
    hF.aestronglyMeasurable
  rw [map_finiteStandardGaussian_affine ht x, hp] at he
  rw [integral_withDensity_eq_integral_toReal_smul] at he
  · simpa only [finiteGaussianStandardAction, ENNReal.toReal_prod, gaussianHeatPDF,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using he.symm
  · exact Finset.measurable_prod _ (fun i hi =>
      ((measurable_gaussianPDFReal (x i) t.toNNReal).comp (measurable_pi_apply i)).ennreal_ofReal)
  · exact Filter.Eventually.of_forall fun y =>
      ENNReal.prod_lt_top (fun i hi => ENNReal.ofReal_lt_top)

/-- A compact Vandermonde-weighted ambient terminal test. -/
def finiteVandermondeTest {n : ℕ} (f : C_c((Fin n → ℝ), ℝ)) :
    C_c((Fin n → ℝ), ℝ) where
  toFun y := vandermonde y * f y
  continuous_toFun := continuous_vandermonde.mul f.continuous
  hasCompactSupport' := f.hasCompactSupport.mul_left

/-- At any tuple of distinct coordinates, chamber membership is locally constant. -/
theorem chamber_indicator_continuousAt_of_injective {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) {x : Fin n → ℝ}
    (hx : Function.Injective x) : ContinuousAt ((strictChamber n).indicator F) x := by
  classical
  by_cases hm : x ∈ strictChamber n
  · have he : (strictChamber n).indicator F =ᶠ[𝓝 x] F :=
      Filter.Eventually.mono ((isOpen_strictChamber n).mem_nhds hm)
        (fun y hy => indicator_of_mem hy F)
    exact hF.continuousAt.congr_of_eventuallyEq he
  · have hr : ∃ i j : Fin n, i < j ∧ x j < x i := by
      by_contra hn
      push Not at hn
      apply hm
      intro i j hij
      exact lt_of_le_of_ne (hn i j hij) (hx.ne (ne_of_lt hij))
    obtain ⟨i, j, hij, hr⟩ := hr
    have hn : ∀ᶠ y in 𝓝 x, y j < y i :=
      (isOpen_lt (continuous_apply j) (continuous_apply i)).mem_nhds hr
    have he : (strictChamber n).indicator F =ᶠ[𝓝 x] (fun _ => 0) := hn.mono fun y hy => by
      apply indicator_of_notMem
      intro horder
      exact (horder hij).not_gt hy
    exact continuousAt_const.congr_of_eventuallyEq he

/-- The actual alternating extension is continuous at every distinct tuple. -/
theorem chamberAlternatingExtension_continuousAt_of_injective {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) {x : Fin n → ℝ}
    (hx : Function.Injective x) : ContinuousAt (chamberAlternatingExtension F) x := by
  classical
  unfold chamberAlternatingExtension
  change Tendsto _ (𝓝 x) _
  apply tendsto_finsetSum
  intro σ hσ
  apply continuousAt_const.mul
  have hc : Continuous (fun y : Fin n → ℝ => y ∘ σ) := by fun_prop
  have hi : ContinuousAt ((strictChamber n).indicator F) (x ∘ σ) :=
    chamber_indicator_continuousAt_of_injective F hF (hx.comp σ.injective)
  exact hi.comp (f := fun y : Fin n → ℝ => y ∘ σ) (x := x)
    (hc.continuousAt (x := x))

/-- Reflection/antisymmetrization gives the exact numerator as a standard
Gaussian action of the alternating Vandermonde-weighted terminal test. -/
theorem finiteGaussianNumerator_eq_standardAction {n : ℕ}
    (f : C_c((Fin n → ℝ), ℝ)) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    finiteGaussianNumerator f t x =
      finiteGaussianStandardAction (chamberAlternatingExtension (finiteVandermondeTest f)) t x := by
  have hm : Measurable (chamberAlternatingExtension (finiteVandermondeTest f)) := by
    exact measurable_chamberAlternatingExtension (finiteVandermondeTest f).continuous.measurable
  rw [finiteGaussianStandardAction_eq_density _ hm ht x]
  symm
  have h := integral_scalarProduct_mul_chamberAlternatingExtension volume
    (fun a b => gaussianHeatPDF t a b) x (finiteVandermondeTest f) (fun σ =>
      integrable_scalarProduct_chamberTest volume
        (fun i y => gaussianHeatPDF t (x (σ i)) y)
        (fun i => integrable_gaussianPDFReal (x (σ i)) t.toNNReal)
        (finiteVandermondeTest f) (finiteVandermondeTest f).continuous.measurable
        ‖(finiteVandermondeTest f).toBoundedContinuousFunction‖ (norm_nonneg _)
        (fun y => (finiteVandermondeTest f).toBoundedContinuousFunction.norm_coe_le_norm y))
  simpa only [finiteGaussianNumerator, finiteGaussianDeterminant,
    CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
    finiteVandermondeTest, mul_assoc, volume_pi] using h

/-- The exact numerator has the joint terminal limit, for every ambient
compact continuous test and every strictly ordered terminal point. -/
theorem tendsto_finiteGaussianNumerator_zero {n : ℕ}
    (f : C_c((Fin n → ℝ), ℝ)) {x : Fin n → ℝ} (hx : StrictMono x) :
    Tendsto (fun q : ℝ × (Fin n → ℝ) => finiteGaussianNumerator f q.1 q.2)
      (𝓝[finiteGaussianPositiveDomain n] (0, x))
      (𝓝 (vandermonde x * f x)) := by
  let w := finiteVandermondeTest f
  have hw : ∀ y, ‖w y‖ ≤ ‖w.toBoundedContinuousFunction‖ :=
    w.toBoundedContinuousFunction.norm_coe_le_norm
  have h := tendsto_finiteGaussianStandardAction_zero
    (chamberAlternatingExtension w)
    (measurable_chamberAlternatingExtension w.continuous.measurable)
    ((n.factorial : ℝ) * ‖w.toBoundedContinuousFunction‖)
    (norm_chamberAlternatingExtension_le w _ (norm_nonneg _) hw)
    (chamberAlternatingExtension_continuousAt_of_injective w w.continuous hx.injective)
  rw [chamberAlternatingExtension_eq w hx] at h
  have h' := h.mono_left (nhdsWithin_le_nhds
    (s := finiteGaussianPositiveDomain n) (a := ((0 : ℝ), x)))
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (finiteGaussianNumerator_eq_standardAction f hq.1 q.2).symm

/-- The actual Gaussian Dyson backward test has joint terminal-time
continuity at every strict state, with no differentiability imposed on the test. -/
theorem tendsto_finiteGaussianBackward_zero {n : ℕ}
    (f : C_c((Fin n → ℝ), ℝ)) {x : Fin n → ℝ} (hx : StrictMono x) :
    Tendsto (fun q : ℝ × (Fin n → ℝ) => finiteGaussianBackward f q.1 q.2)
      (𝓝[finiteDysonPositiveDomain n] (0, x)) (𝓝 (f x)) := by
  have hsub : finiteDysonPositiveDomain n ⊆ finiteGaussianPositiveDomain n := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hN := (tendsto_finiteGaussianNumerator_zero f hx).mono_left
    (nhdsWithin_mono (0, x) hsub)
  have hD : Tendsto (fun q : ℝ × (Fin n → ℝ) => vandermonde q.2)
      (𝓝[finiteDysonPositiveDomain n] (0, x)) (𝓝 (vandermonde x)) :=
    (continuous_vandermonde.comp continuous_snd).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hdiv := hN.div hD (vandermonde_pos hx).ne'
  have hv : vandermonde x * f x / vandermonde x = f x :=
    mul_div_cancel_left₀ _ (vandermonde_pos hx).ne'
  rw [hv] at hdiv
  convert! hdiv using 1

end
end InfiniteDyson
