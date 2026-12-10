module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerDriftLikelihoodBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerGaussianSkeletonLaw

/-! An actual one-sided comparison of finite additive-noise Euler laws
against Brownian skeletons, on every nonnegative measurable path test. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def eulerSkeletonState {N : ℕ} (x : ℝ) (y : Fin N → ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => if h : i < N then y ⟨i, h⟩ else x

private def eulerSkeletonVariance {N : ℕ} (v : Fin N → ℝ≥0) (i : ℕ) : ℝ≥0 :=
  if h : i < N then v ⟨i, h⟩ else 0

/-- The lower factor on the reference skeleton, retaining displacement,
quadratic variation and elapsed time before passing to the mesh limit. -/
def eulerGaussianSkeletonLikelihoodLower {N : ℕ} (L M : ℝ≥0) (x : ℝ)
    (v : Fin N → ℝ≥0) (y : Fin N → ℝ) : ℝ≥0∞ :=
  let q : Fin (N + 1) → ℝ := Fin.cons x y
  ENNReal.ofReal (Real.exp (-(M : ℝ) * |q (Fin.last N) - x| - (L : ℝ) *
    (∑ i : Fin N, (q i.succ - q i.castSucc) ^ 2) - (M : ℝ) ^ 2 / 2 * (∑ i : Fin N, (v i : ℝ))))

theorem measurable_eulerGaussianSkeletonLikelihoodLower {N : ℕ} (L M : ℝ≥0) (x : ℝ)
    (v : Fin N → ℝ≥0) : Measurable (eulerGaussianSkeletonLikelihoodLower L M x v) := by
  let q (y : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.cons x y
  have hQ (i : Fin (N + 1)) : Measurable (fun y => q y i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [q, Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin N → ℝ => x))
    · simpa only [q, Fin.cons_succ] using measurable_pi_apply j
  have hQuadratic : Measurable (fun y => ∑ i : Fin N, (q y i.succ - q y i.castSucc) ^ 2) :=
    Finset.univ.measurable_sum (fun i _ => ((hQ i.succ).sub (hQ i.castSucc)).pow_const _)
  have hDisp : Measurable (fun y => |q y (Fin.last N) - x|) :=
    continuous_abs.measurable.comp ((hQ (Fin.last N)).sub_const x)
  have h : Measurable (fun y => -(M : ℝ) * |q y (Fin.last N) - x| - (L : ℝ) *
      (∑ i : Fin N, (q y i.succ - q y i.castSucc) ^ 2) - (M : ℝ) ^ 2 / 2 * (∑ i : Fin N, (v i : ℝ))) :=
    ((measurable_const.mul hDisp).sub (measurable_const.mul hQuadratic)).sub measurable_const
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h)

/-- Pointwise dominance of the actual Euler trajectory density by the
weighted Brownian trajectory density. -/
theorem eulerGaussianSkeleton_density_comparison {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    {N : ℕ} (x : ℝ) (v : Fin N → ℝ≥0) (hv : ∀ i, 0 < v i) (y : Fin N → ℝ) :
    eulerGaussianSkeletonLikelihoodLower L M x v y *
        eulerGaussianSkeletonDensity (fun _ => 0) N x v y ≤ eulerGaussianSkeletonDensity β N x v y := by
  let q := eulerSkeletonState x y
  let u := eulerSkeletonVariance v
  have hq0 : q 0 = x := rfl
  have hq (i : Fin N) : q (i.val + 1) = y i := by simp [q, eulerSkeletonState, i.isLt]
  have hu (i : Fin N) : u i.val = v i := by simp [u, eulerSkeletonVariance, i.isLt]
  have huPos (i : ℕ) (hi : i < N) : 0 < u i := by simpa [u, eulerSkeletonVariance, hi] using hv ⟨i, hi⟩
  have hProd (b : ℝ → ℝ) : eulerGaussianSkeletonDensity b N x v y = ENNReal.ofReal
      (∏ i ∈ Finset.range N, gaussianPDFReal (q i + b (q i) * (u i : ℝ)) (u i) (q (i + 1))) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
    simpa only [gaussianPDF_def, hq0, hu, hq] using eulerGaussianSkeletonDensity_eq_prod_range b q u N
  let z : Fin (N + 1) → ℝ := Fin.cons x y
  have hExt (i : Fin (N + 1)) : q i.val = z i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [z, Fin.cons_zero, Fin.val_zero] using hq0
    · simpa only [z, Fin.cons_succ, Fin.val_succ] using hq j
  have hQ : (∑ i ∈ Finset.range N, (q (i + 1) - q i) ^ 2) =
      ∑ i : Fin N, (z i.succ - z i.castSucc) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [← hExt i.succ, ← hExt i.castSucc]; rfl
  have hT : (∑ i ∈ Finset.range N, (u i : ℝ)) = ∑ i : Fin N, (v i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hu]
  rw [hProd β, hProd (fun _ => 0)]
  have h := ENNReal.ofReal_le_ofReal (gaussian_euler_density_lower_bound hβ hM q u N huPos)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  simpa only [← hExt (Fin.last N), eulerGaussianSkeletonLikelihoodLower, z, hQ, hT,
    Fin.val_last, hq0, zero_mul, add_zero] using h

/-- For the same independent Gaussian increments, the Euler expectation
dominates the weighted expectation on the driftless trajectory. Both sides
use the same measurable test of the successive states. -/
theorem lintegral_eulerGaussianSkeleton_likelihood_comparison {β : ℝ → ℝ} {L M : ℝ≥0}
    (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (N : ℕ) (x : ℝ) (v : Fin N → ℝ≥0) (hv : ∀ i, 0 < v i)
    (G : (Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ e, eulerGaussianSkeletonLikelihoodLower L M x v (eulerGaussianSkeleton (fun _ => 0) N x v e) *
      G (eulerGaussianSkeleton (fun _ => 0) N x v e) ∂Measure.pi (fun i => gaussianReal 0 (v i))) ≤
    ∫⁻ e, G (eulerGaussianSkeleton β N x v e) ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  let F (y : Fin N → ℝ) := eulerGaussianSkeletonLikelihoodLower L M x v y * G y
  have hF : Measurable F := (measurable_eulerGaussianSkeletonLikelihoodLower L M x v).mul hG
  change (∫⁻ e, F (eulerGaussianSkeleton (fun _ => 0) N x v e) ∂Measure.pi _) ≤ _
  rw [lintegral_eulerGaussianSkeleton_eq_density measurable_const N x v (fun i => (hv i).ne') F hF,
    lintegral_eulerGaussianSkeleton_eq_density hβ.continuous.measurable N x v (fun i => (hv i).ne') G hG]
  apply lintegral_mono
  intro y
  dsimp [F]
  rw [← mul_assoc, mul_comm (eulerGaussianSkeletonDensity (fun _ => 0) N x v y)]
  exact mul_le_mul' (eulerGaussianSkeleton_density_comparison hβ hM x v hv y) le_rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
