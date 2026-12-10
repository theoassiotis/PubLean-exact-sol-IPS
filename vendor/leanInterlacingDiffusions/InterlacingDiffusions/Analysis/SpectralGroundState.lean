module

public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import InterlacingDiffusions.Kernel.DensityComposition
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Ordered Andréief eigenrelations for the literal determinants of selected
scalar eigenfunctions in Section3.9.1, equation(41), arXiv:1607.07182v3.
Scalar eigenrelations and signed pair-product integrability are supplied;
no spectral expansion, completeness, lowest-eigenvalue assertion or automatic
positivity of an arbitrarily selected eigenfunction tuple is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
namespace InterlacingDiffusions

/-- Rows index the selected eigenfunctions and columns the particle positions. -/
def spectralDeterminant {n : ℕ} (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => φ i (x j))).det

lemma measurable_spectralDeterminant {n : ℕ} (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, Measurable (φ i)) : Measurable (spectralDeterminant φ) := by
  change Measurable (fun x : Fin n → ℝ => (Matrix.of (fun i j => φ i (x j))).det)
  simp_rw [Matrix.det_apply',Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  exact Finset.measurable_fun_prod _ fun i _ => (hφ (σ i)).comp (measurable_pi_apply i)

/-- Actual diffuse product speed measure restricted to the strict chamber. -/
def orderedSpectralMeasure (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  (Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)

instance orderedSpectralMeasure_sigmaFinite (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) :
    SigmaFinite (orderedSpectralMeasure μ n) := by
  unfold orderedSpectralMeasure
  infer_instance

/-- Actual signed integrability; it is proved from scalar pair products. -/
theorem integrable_spectralDeterminant_km {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (q : ℝ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ) :
    Integrable (fun y => determinantKernel q x y * spectralDeterminant φ y) (orderedSpectralMeasure μ n) :=
  integrableOn_ordered_andreief μ (fun i y => q (x i) y) φ hint

/-- Ordered Karlin–McGregor Andréief eigenrelation for any chosen scalar
eigenfunction tuple, with the actual product eigenvalue and no factorial. -/
theorem integral_spectralDeterminant_km_eigen {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    (q : ℝ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (ρ : Fin n → ℝ) (x : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ)
    (heigen : ∀ i j, ∫ y, q (x i) y * φ j y ∂μ = ρ j * φ j (x i)) :
    (∫ y, determinantKernel q x y * spectralDeterminant φ y ∂orderedSpectralMeasure μ n) =
      (∏ j, ρ j) * spectralDeterminant φ x := by
  rw [show (∫ y, determinantKernel q x y * spectralDeterminant φ y ∂orderedSpectralMeasure μ n) =
    (∫ y in strictChamber n, (Matrix.of (fun i j => q (x i) (y j))).det *
      (Matrix.of (fun i j => φ i (y j))).det ∂Measure.pi (fun _ : Fin n => μ)) from rfl]
  rw [integral_ordered_andreief μ (fun i y => q (x i) y) φ hint]
  simp_rw [heigen]
  calc
    _ = (∏ j, ρ j) * (Matrix.of (fun i j => φ j (x i))).det :=
      Matrix.det_mul_row ρ (Matrix.of (fun i j => φ j (x i)))
    _ = _ := congrArg (fun a => (∏ j, ρ j)*a) (Matrix.det_transpose (Matrix.of (fun i j => φ i (x j))))

lemma prod_exp_spectralEigenvalue {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    (∏ j, Real.exp (-lam j*t)) = Real.exp (-(∑ j, lam j)*t) := by
  rw [← Real.exp_sum]
  congr 1
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib,← Finset.sum_mul]

/-- The exponential factor in Section3.9 is exp(-(sum of selected lam_i)t). -/
theorem integral_spectralDeterminant_km_exp {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    (q : ℝ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (lam : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ)
    (heigen : ∀ i j, ∫ y, q (x i) y * φ j y ∂μ = Real.exp (-lam j*t) * φ j (x i)) :
    (∫ y, determinantKernel q x y * spectralDeterminant φ y ∂orderedSpectralMeasure μ n) =
      Real.exp (-(∑ j, lam j)*t) * spectralDeterminant φ x := by
  rw [integral_spectralDeterminant_km_eigen μ q φ (fun j => Real.exp (-lam j*t)) x hint heigen,
    prod_exp_spectralEigenvalue]

lemma measurable_uncurry_spectralKM_determinant {n : ℕ} {q : ℝ → ℝ → ℝ}
    (hq : Measurable (Function.uncurry q)) : Measurable (Function.uncurry (determinantKernel (n := n) q)) := by
  change Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
    (Matrix.of (fun i j => q (z.1 i) (z.2 j))).det)
  simp_rw [Matrix.det_apply',Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro i _
  have hm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 (σ i),z.2 i)) :=
    ((measurable_pi_apply (σ i)).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hq.comp hm

/-- The actual ordered density kernel; nonnegativity and stochastic
identification of the real determinant are not built into its definition. -/
def spectralKMKernel {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (q : ℝ → ℝ → ℝ) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  densityKernel (orderedSpectralMeasure μ n) (fun x y => ENNReal.ofReal (determinantKernel q x y))

instance spectralKMKernel_isSFinite {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (q : ℝ → ℝ → ℝ) :
    IsSFiniteKernel (spectralKMKernel (n := n) μ q) :=
  densityKernel_isSFinite _ _ (fun _ _ => ENNReal.ofReal_ne_top)

lemma spectralKMKernel_apply {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] {q : ℝ → ℝ → ℝ}
    (hq : Measurable (Function.uncurry q)) (x : Fin n → ℝ) :
    spectralKMKernel μ q x = (orderedSpectralMeasure μ n).withDensity
      (fun y => ENNReal.ofReal (determinantKernel q x y)) :=
  densityKernel_apply _ (measurable_uncurry_spectralKM_determinant hq).ennreal_ofReal x

/-- The actual signed eigenfunction is integrable under the nonnegative KM
density. Nonnegativity is required only almost everywhere at this start. -/
theorem integrable_spectralDeterminant_kernel {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q))
    (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ)
    (hqnonneg : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel q x y) :
    Integrable (spectralDeterminant φ) (spectralKMKernel μ q x) := by
  rw [spectralKMKernel_apply μ hq x]
  have hqm : Measurable (fun y => ENNReal.ofReal (determinantKernel q x y)) :=
    ((measurable_uncurry_spectralKM_determinant hq).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hqm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  apply (integrable_spectralDeterminant_km μ q φ x hint).congr
  filter_upwards [hqnonneg] with y hy
  simp only [ENNReal.toReal_ofReal hy,smul_eq_mul]

/-- Eigenrelation for the actual ordered KM density measure, retaining signed
integrability and requiring the real density to be nonnegative a.e. -/
theorem integral_spectralDeterminant_kernel_eigen {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q))
    (φ : Fin n → ℝ → ℝ) (ρ : Fin n → ℝ) (x : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ)
    (heigen : ∀ i j, ∫ y, q (x i) y * φ j y ∂μ = ρ j * φ j (x i))
    (hqnonneg : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ determinantKernel q x y) :
    (∫ y, spectralDeterminant φ y ∂spectralKMKernel μ q x) = (∏ j, ρ j) * spectralDeterminant φ x := by
  rw [spectralKMKernel_apply μ hq x]
  have hqm : Measurable (fun y => ENNReal.ofReal (determinantKernel q x y)) :=
    ((measurable_uncurry_spectralKM_determinant hq).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hqm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hh : (∫ y, (ENNReal.ofReal (determinantKernel q x y)).toReal • spectralDeterminant φ y
      ∂orderedSpectralMeasure μ n) = ∫ y, determinantKernel q x y * spectralDeterminant φ y ∂orderedSpectralMeasure μ n := by
    apply integral_congr_ae
    filter_upwards [hqnonneg] with y hy
    simp only [ENNReal.toReal_ofReal hy,smul_eq_mul]
  rw [hh]
  exact integral_spectralDeterminant_km_eigen μ q φ ρ x hint heigen

/-- Ordered determinant Gram identity with actual signed integrability. -/
theorem integral_spectralDeterminant_mul {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    (φ ψ : Fin n → ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun y => φ i y * ψ j y) μ) :
    (∫ y, spectralDeterminant φ y * spectralDeterminant ψ y ∂orderedSpectralMeasure μ n) =
      (Matrix.of (fun i j => ∫ y, φ i y * ψ j y ∂μ)).det :=
  integral_ordered_andreief μ φ ψ hint

/-- A scalar orthonormal tuple gives chamber norm exactly one: the ordered
Andréief identity has already cancelled the full-space factorial. -/
theorem integral_spectralDeterminant_sq_eq_one {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (φ : Fin n → ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun y => φ i y * φ j y) μ)
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂μ = if i = j then 1 else 0) :
    (∫ y, (spectralDeterminant φ y)^2 ∂orderedSpectralMeasure μ n) = 1 := by
  simp_rw [pow_two]
  rw [integral_spectralDeterminant_mul μ φ φ hint]
  have hm : (Matrix.of (fun i j => ∫ y, φ i y * φ j y ∂μ)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [horth,Matrix.one_apply]
  rw [hm,Matrix.det_one]

/-- The same normalization for any injective selection from a supplied scalar
orthonormal family. No completeness or eigenvalue ordering is required. -/
theorem integral_selected_spectralDeterminant_sq_eq_one {n : ℕ} {κ : Type*}
    [DecidableEq κ] (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (φ : κ → ℝ → ℝ) (a : Fin n → κ) (ha : Function.Injective a)
    (hint : ∀ i j, Integrable (fun y => φ i y * φ j y) μ)
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂μ = if i = j then 1 else 0) :
    (∫ y, (spectralDeterminant (fun i => φ (a i)) y)^2 ∂orderedSpectralMeasure μ n) = 1 := by
  apply integral_spectralDeterminant_sq_eq_one μ _ (fun i j => hint (a i) (a j))
  intro i j
  simpa only [ha.eq_iff] using horth (a i) (a j)

/-- Strict positivity from an actual positive integral kernel and a
nonnegative, nonzero eigenfunction. Nonnegativity is an explicit premise. -/
theorem pos_of_positive_kernel_eigenrelation {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (H k : α → ℝ) (ρ a : ℝ)
    (hH : ∀ᵐ y ∂ν, 0 ≤ H y) (hHne : ¬ H =ᵐ[ν] 0)
    (hk : ∀ᵐ y ∂ν, 0 < k y)
    (hint : Integrable (fun y => k y * H y) ν)
    (heigen : ∫ y, k y * H y ∂ν = ρ * a) (hρ : 0 < ρ) : 0 < a := by
  have hnonneg : ∀ᵐ y ∂ν, 0 ≤ k y * H y := by
    filter_upwards [hH,hk] with y hy hky
    exact mul_nonneg hky.le hy
  have hpos : 0 < ∫ y, k y * H y ∂ν := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnonneg)
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hz.symm
    apply hHne
    filter_upwards [hzero,hk] with y hy hky
    exact (mul_eq_zero.mp hy).resolve_left hky.ne'
  rw [heigen] at hpos
  exact pos_of_mul_pos_right hpos hρ.le

/-- Chamber normalization rules out almost-everywhere vanishing. -/
theorem spectralDeterminant_not_ae_zero_of_normalized {n : ℕ} (μ : Measure ℝ)
    (φ : Fin n → ℝ → ℝ)
    (hnorm : (∫ y, (spectralDeterminant φ y)^2 ∂orderedSpectralMeasure μ n) = 1) :
    ¬ spectralDeterminant φ =ᵐ[orderedSpectralMeasure μ n] 0 := by
  intro hz
  have hi : (∫ y, (spectralDeterminant φ y)^2 ∂orderedSpectralMeasure μ n) = 0 := by
    calc
      _ = ∫ _ : Fin n → ℝ, (0 : ℝ) ∂orderedSpectralMeasure μ n := by
        apply integral_congr_ae
        filter_upwards [hz] with y hy
        simp only [hy,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _
  rw [hnorm] at hi
  exact one_ne_zero hi

/-- The strict-positivity step used in the ground-state argument of Section3.9.
The scalar orthonormality and eigenrelations are genuine inputs; the chosen
determinant's nonnegativity and strict KM positivity remain explicit. -/
theorem spectralDeterminant_pos_of_km_eigen {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    (q : ℝ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (lam : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hφint : ∀ i j, Integrable (fun y => φ i y * φ j y) μ)
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂μ = if i = j then 1 else 0)
    (hint : ∀ i j, Integrable (fun y => q (x i) y * φ j y) μ)
    (heigen : ∀ i j, ∫ y, q (x i) y * φ j y ∂μ = Real.exp (-lam j*t) * φ j (x i))
    (hnonneg : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 ≤ spectralDeterminant φ y)
    (hqpos : ∀ᵐ y ∂orderedSpectralMeasure μ n, 0 < determinantKernel q x y) :
    0 < spectralDeterminant φ x := by
  apply pos_of_positive_kernel_eigenrelation (orderedSpectralMeasure μ n)
    (spectralDeterminant φ) (determinantKernel q x) (Real.exp (-(∑ j, lam j)*t))
    (spectralDeterminant φ x) hnonneg
    (spectralDeterminant_not_ae_zero_of_normalized μ φ
      (integral_spectralDeterminant_sq_eq_one μ φ hφint horth)) hqpos
    (integrable_spectralDeterminant_km μ q φ x hint)
    (integral_spectralDeterminant_km_exp μ q φ lam t x hint heigen)
    (Real.exp_pos _)

end InterlacingDiffusions
