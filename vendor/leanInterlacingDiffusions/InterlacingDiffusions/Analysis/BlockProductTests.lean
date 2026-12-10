module

public import InterlacingDiffusions.Analysis.BrownianBlockProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Instances.Matrix

/-! Compact product tests for block determinants. An integration by
parts expresses the differentiated terminal column as a scalar
transition probability acting on the derivative of the test. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Matrix
open scoped Interval Topology

namespace InterlacingDiffusions.Analysis

/-- Integrate each column against its own scalar measure and test. -/
theorem integral_productTest_det_columns_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : ι → ℝ → ℝ) (K : ι → ι → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun z => f j z * K i j z) (μ j)) :
    (∫ z : ι → ℝ, (∏ j, f j (z j)) * (Matrix.of fun i j => K i j (z j)).det ∂Measure.pi μ) =
      (Matrix.of fun i j => ∫ u, f j u * K i j u ∂μ j).det := by
  have he (z : ι → ℝ) : (∏ j, f j (z j)) * (Matrix.of fun i j => K i j (z j)).det =
      (Matrix.of fun i j => f j (z j) * K i j (z j)).det := by
    exact (Matrix.det_mul_row (fun j => f j (z j)) (Matrix.of fun i j => K i j (z j))).symm
  simp_rw [he,Matrix.det_apply',Matrix.of_apply]
  rw [integral_finsetSum _ (fun σ _ =>
    (Integrable.fintype_prod (fun j => h (σ j) j)).const_mul _)]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_fintype_prod_eq_prod (fun j z => f j z * K (σ j) j z)]

/-- Scalar terminal integration by parts on a compact interval. The
boundary term vanishes because the terminal test is zero at both ends. -/
theorem setIntegral_mul_terminalDeriv_eq_neg {l u : ℝ} (hlu : l ≤ u)
    (f f' q q' : ℝ → ℝ)
    (hf : ∀ x ∈ Icc l u, HasDerivAt f (f' x) x)
    (hq : ∀ x ∈ Icc l u, HasDerivAt q (q' x) x)
    (hfd : ContinuousOn f' (Icc l u)) (hqd : ContinuousOn q' (Icc l u))
    (hl : f l = 0) (hu : f u = 0) :
    (∫ x in Icc l u, f x * q' x) = -(∫ x in Icc l u, f' x * q x) := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlu,← intervalIntegral.integral_of_le hlu]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => hf x (by rwa [uIcc_of_le hlu] at hx))
    (fun x hx => hq x (by rwa [uIcc_of_le hlu] at hx))
    ((by rwa [uIcc_of_le hlu] : ContinuousOn f' (uIcc l u)).intervalIntegrable)
    ((by rwa [uIcc_of_le hlu] : ContinuousOn q' (uIcc l u)).intervalIntegrable)
  simpa only [hl,hu,zero_mul,sub_zero,zero_sub] using h

/-- Bound a weighted column entry by the absolute mass of its scalar row
on the test interval. -/
theorem norm_setIntegral_mul_le_mul_absMass {l u M : ℝ} (f p : ℝ → ℝ)
    (hf : ∀ z ∈ Icc l u, ‖f z‖ ≤ M)
    (hi : IntegrableOn p (Icc l u) volume) :
    ‖∫ z in Icc l u, f z * p z‖ ≤ M * ∫ z in Icc l u, |p z| := by
  calc
    _ ≤ ∫ z in Icc l u, M * |p z| := by
      apply norm_integral_le_of_norm_le (hi.abs.const_mul M)
      filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Icc l u))] with z hz
      rw [norm_mul,Real.norm_eq_abs (p z)]
      exact mul_le_mul_of_nonneg_right (hf z hz) (abs_nonneg _)
    _ = _ := integral_const_mul M _

/-- One bound applies to every determinant whose entries lie in the
same bounded interval. -/
theorem exists_det_norm_bound_of_entry_norm_le (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ A : Matrix ι ι ℝ, (∀ i j, ‖A i j‖ ≤ M) → ‖A.det‖ ≤ N := by
  let H : Set (Matrix ι ι ℝ) := univ.pi fun _ => univ.pi fun _ => Icc (-M) M
  have hH : IsCompact H := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hd : Continuous (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det
  obtain ⟨N,hN⟩ := hH.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max N 0,le_max_right _ _,fun A hA => (hN A ?_).trans (le_max_left _ _)⟩
  exact mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j => abs_le.mp (hA i j)

end InterlacingDiffusions.Analysis
