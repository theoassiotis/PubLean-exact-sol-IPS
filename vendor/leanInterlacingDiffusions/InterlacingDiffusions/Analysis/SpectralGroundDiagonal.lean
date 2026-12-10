module

public import InterlacingDiffusions.Analysis.SpectralGroundSign
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! The diagonal of the actual many-particle spectral kernel is
strictly positive. Small-time testing separates the scalar point
evaluations, and each positive-time scalar kernel matrix is a Gram matrix. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace InterlacingDiffusions

private theorem exists_continuous_spectral_separating_test
    {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (j : Fin n) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ i, g (x i) = if i = j then 1 else 0 := by
  classical
  let U := Finset.univ.erase j
  let f (i : Fin n) (z : ℝ) := min 1 (dist z (x i) / dist (x j) (x i))
  let g (z : ℝ) := ∏ i ∈ U, f i z
  refine ⟨g,?_,?_,?_⟩
  · apply continuous_finsetProd
    intro i _
    exact continuous_const.min ((continuous_id.dist continuous_const).div_const _)
  · intro z
    have hnonneg (i : Fin n) : 0 ≤ f i z := le_min zero_le_one
      (div_nonneg dist_nonneg dist_nonneg)
    have hbound (i : Fin n) : f i z ≤ 1 := min_le_left _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun i _ => hnonneg i)]
    change (∏ i ∈ U, f i z) ≤ _
    calc
      _ ≤ ∏ i ∈ U, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => hbound i)
      _ = _ := by simp
  · intro i
    by_cases h : i = j
    · subst i
      rw [ite_eq_left rfl]
      apply Finset.prod_eq_one
      intro k hk
      have hjk : k ≠ j := (Finset.mem_erase.mp hk).1
      have hdist : dist (x j) (x k) ≠ 0 :=
        (dist_pos.mpr (fun he => hjk (hx he.symm))).ne'
      simp only [f,div_self hdist,min_self]
    · rw [ite_eq_right h]
      apply Finset.prod_eq_zero (i := i)
      · exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
      · simp [f]

/-- The scalar spectral evaluations at distinct points span the finite
coordinate space, because positive-time scalar rows approximate their
different starts at time zero. This uses the original scalar rows. -/
theorem exists_spectralEvaluation_nonzero_of_scalar_initial_trace
    {n : ℕ} (μ : Measure ℝ) (I : Set ℝ) (hI : ∀ᵐ x ∂μ, x ∈ I)
    (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hxI : ∀ i, x i ∈ I)
    (hExpansion : ∀ t > 0, ∀ u ∈ I, ∀ z ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k u*φ k z) (q t u z))
    (hRows : ∀ t > 0, ∀ i, Integrable (q t (x i)) μ)
    (hTrace : ∀ i (g : ℝ → ℝ), Continuous g → (∀ y, ‖g y‖ ≤ 1) →
      Tendsto (fun t => ∫ y, q t (x i) y * g y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (g (x i))))
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ k : ℕ, (∑ i, v i * φ k (x i)) ≠ 0 := by
  classical
  by_contra! h
  apply hv
  funext j
  change v j = 0
  obtain ⟨g,hg,hb,hgj⟩ := exists_continuous_spectral_separating_test x hx j
  let H (t : ℝ) := ∑ i, v i * ∫ y, q t (x i) y * g y ∂μ
  have hline (t : ℝ) (ht : 0 < t) : ∀ᵐ y ∂μ, (∑ i, v i * q t (x i) y) = 0 := by
    filter_upwards [hI] with y hy
    have hs : HasSum (fun k => ∑ i, v i * (Real.exp (-lam k*t)*φ k (x i)*φ k y))
        (∑ i, v i * q t (x i) y) :=
      hasSum_sum (s := Finset.univ) fun i _ => (hExpansion t ht (x i) (hxI i) y hy).mul_left (v i)
    have he (k : ℕ) :
        (∑ i, v i * (Real.exp (-lam k*t)*φ k (x i)*φ k y)) =
        (Real.exp (-lam k*t)*φ k y) * (∑ i, v i * φ k (x i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simpa only [he,h,mul_zero,tsum_zero] using hs.tsum_eq.symm
  have hZero (t : ℝ) (ht : 0 < t) : H t = 0 := by
    have hInt (i : Fin n) : Integrable (fun y => v i * (q t (x i) y*g y)) μ := by
      apply Integrable.const_mul _ (v i)
      apply (hRows t ht i).norm.mono'
        ((hRows t ht i).aestronglyMeasurable.mul hg.measurable.aestronglyMeasurable)
      exact .of_forall fun y => by
        change ‖q t (x i) y * g y‖ ≤ ‖q t (x i) y‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg (q t (x i) y)) (hb y)
    have hIntZero : (∫ y, (∑ i, v i * q t (x i) y)*g y ∂μ) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hline t ht] with y hy
      rw [hy,zero_mul]
    have hEq : (∫ y, (∑ i, v i * q t (x i) y)*g y ∂μ) = H t := by
      simp_rw [Finset.sum_mul,mul_assoc]
      rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
      simp_rw [integral_const_mul]
      rfl
    exact hEq.symm.trans hIntZero
  have h0 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hZero t ht).symm
  have hl : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, v i*g (x i))) :=
    tendsto_finsetSum Finset.univ fun i _ => (hTrace i g hg hb).const_mul (v i)
  simpa only [hgj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    tendsto_nhds_unique hl h0

/-- The scalar spectral expansion at any positive time makes the
many-particle diagonal a positive Gram determinant. -/
theorem determinantKernel_diag_pos_of_spectral_evaluations
    {n : ℕ} (I : Set ℝ) (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (hxI : ∀ i, x i ∈ I)
    (hExpansion : ∀ t > 0, ∀ u ∈ I, ∀ z ∈ I,
      HasSum (fun k => Real.exp (-lam k*t)*φ k u*φ k z) (q t u z))
    (hRank : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ k : ℕ, (∑ i, v i * φ k (x i)) ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    0 < determinantKernel (q t) x x := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => q t (x i) (x j))
  change 0 < M.det
  apply Matrix.PosDef.det_pos
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change star (q t (x j) (x i)) = q t (x i) (x j)
    rw [star_trivial]
    have hsum (i j : Fin n) := (hExpansion t ht _ (hxI i) _ (hxI j)).tsum_eq
    rw [← hsum j i,← hsum i j]
    apply tsum_congr
    intro k
    ring
  · intro v hv
    obtain ⟨k,hk⟩ := hRank v hv
    have hsum (i : Fin n) :
        HasSum (fun k => ∑ j, v j * (Real.exp (-lam k*t)*φ k (x i)*φ k (x j)))
          (∑ j, v j*q t (x i) (x j)) :=
      hasSum_sum (s := Finset.univ) fun j _ =>
        (hExpansion t ht _ (hxI i) _ (hxI j)).mul_left (v j)
    have hquad :
        HasSum (fun k => ∑ i, v i * ∑ j, v j * (Real.exp (-lam k*t)*φ k (x i)*φ k (x j)))
          (star v ⬝ᵥ (M *ᵥ v)) := by
      simpa only [dotProduct,Matrix.mulVec,star_trivial,M,Matrix.of_apply,mul_comm] using
        (hasSum_sum (s := Finset.univ) fun i _ => (hsum i).mul_left (v i))
    let a : ℕ → ℝ := fun k => Real.exp (-lam k*t)*(∑ i, v i*φ k (x i))^2
    have hMode (k : ℕ) :
        a k = ∑ i, v i * ∑ j, v j * (Real.exp (-lam k*t)*φ k (x i)*φ k (x j)) := by
      simp only [a,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have ha := hquad.congr_fun hMode
    rw [← ha.tsum_eq]
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hk))
      (ha.summable.le_tsum k (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))

end InterlacingDiffusions
