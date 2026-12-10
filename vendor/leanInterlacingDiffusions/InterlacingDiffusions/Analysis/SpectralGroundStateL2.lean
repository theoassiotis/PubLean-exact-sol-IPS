module

public import InterlacingDiffusions.Analysis.SpectralGroundState
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! A positive eigenfunction of a symmetric nonnegative kernel gives the
sharp L² norm bound by a weighted Cauchy–Schwarz inequality. This identifies
the ground eigenvalue without any completeness claim for chamber modes. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BigOperators

namespace InterlacingDiffusions

private theorem integral_sq_mul_le_of_memLp_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu₀ : 0 ≤ᵐ[μ] u) (hv₀ : 0 ≤ᵐ[μ] v) :
    (∫ y, u y * v y ∂μ)^2 ≤ (∫ y, (u y)^2 ∂μ) * (∫ y, (v y)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hu₀ hv₀
    (by simpa using hu) (by simpa using hv)
  simp_rw [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  have hpos : 0 ≤ ∫ y, u y * v y ∂μ :=
    integral_nonneg_of_ae (by
      filter_upwards [hu₀,hv₀] with y hy hz
      exact mul_nonneg hy hz)
  calc
    _ ≤ (Real.sqrt (∫ y, (u y)^2 ∂μ) * Real.sqrt (∫ y, (v y)^2 ∂μ))^2 :=
      pow_le_pow_left₀ hpos h 2
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

set_option maxHeartbeats 1700000 in
/-- The weighted Cauchy–Schwarz estimate for a symmetric density with a
positive ground function. The density action is the actual Bochner integral
on all L² inputs, and its rows are integrable almost everywhere. -/
theorem memLp_symmetric_density_action_and_integral_sq_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {k : α → α → ℝ} (hkm : Measurable (uncurry k))
    (hk₀ : ∀ x y, 0 ≤ k x y)
    (hSym : ∀ᵐ z ∂μ.prod μ, k z.1 z.2 = k z.2 z.1)
    {H : α → ℝ} (hHm : AEStronglyMeasurable H μ) (hH : ∀ᵐ x ∂μ, 0 < H x)
    {ρ : ℝ}
    (hEig : ∀ᵐ x ∂μ, Integrable (fun y => k x y * H y) μ ∧
      (∫ y, k x y * H y ∂μ) = ρ * H x)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => k x y * f y) μ) ∧
      MemLp (fun x => ∫ y, k x y * f y ∂μ) 2 μ ∧
      (∫ x, (∫ y, k x y * f y ∂μ)^2 ∂μ) ≤ ρ^2 * (∫ x, (f x)^2 ∂μ) := by
  let G (z : α × α) := k z.1 z.2 * H z.1 / H z.2 * (f z.2)^2
  have hGm : AEStronglyMeasurable G (μ.prod μ) :=
    (((hkm.aemeasurable.mul hHm.comp_fst.aemeasurable).div hHm.comp_snd.aemeasurable).mul
      (hf.aestronglyMeasurable.comp_snd.aemeasurable.pow_const 2)).aestronglyMeasurable
  have hGcol : ∀ᵐ y ∂μ, Integrable (fun x => G (x,y)) μ ∧
      (∫ x, G (x,y) ∂μ) = ρ*(f y)^2 := by
    filter_upwards [hH,hEig,Measure.ae_ae_of_ae_prod hSym] with y hy hE hSymY
    have he : (fun x => G (x,y)) =ᵐ[μ] (fun x => (k y x * H x) * ((f y)^2 / H y)) := by
      filter_upwards [hSymY] with x hx
      simp only [G,← hx,div_eq_mul_inv]
      ring
    refine ⟨(hE.1.mul_const _).congr he.symm,?_⟩
    rw [integral_congr_ae he,integral_mul_const,hE.2]
    field_simp
  have hGpos : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, 0 ≤ G (x,y) := by
    filter_upwards [hH] with y hy
    filter_upwards [hH] with x hx
    exact mul_nonneg (div_nonneg (mul_nonneg (hk₀ x y) hx.le) hy.le) (sq_nonneg _)
  have hGint : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff' hGm).2 ⟨hGcol.mono fun _ h => h.1,?_⟩
    apply (hf.integrable_sq.const_mul ρ).congr
    filter_upwards [hGcol,hGpos] with y hcol hg
    rw [← hcol.2]
    exact integral_congr_ae (hg.mono fun x hx => (Real.norm_of_nonneg hx).symm)
  have hGmean : (∫ x, ∫ y, G (x,y) ∂μ ∂μ) = ρ * (∫ y, (f y)^2 ∂μ) := by
    rw [← integral_prod _ hGint,integral_prod_symm _ hGint,← integral_const_mul]
    exact integral_congr_ae (hGcol.mono fun _ h => h.2)
  have hRow : ∀ᵐ x ∂μ, Integrable (fun y => k x y * f y) μ ∧
      (∫ y, k x y * f y ∂μ)^2 ≤ ρ * (∫ y, G (x,y) ∂μ) := by
    filter_upwards [hH,hEig,hGint.prod_right_ae] with x hx he hg
    let u (y : α) := Real.sqrt (k x y * H y / H x)
    let v (y : α) := Real.sqrt (G (x,y))
    have hKrow : Measurable (k x) := hkm.comp measurable_prodMk_left
    have huMeas : AEStronglyMeasurable u μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((hKrow.aemeasurable.mul hHm.aemeasurable).div_const _).aestronglyMeasurable)
    have hvMeas : AEStronglyMeasurable v μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable
    have huEq : (fun y => (u y)^2) =ᵐ[μ] (fun y => k x y * H y / H x) := by
      filter_upwards [hH] with y hy
      exact Real.sq_sqrt (div_nonneg (mul_nonneg (hk₀ x y) hy.le) hx.le)
    have hvEq : (fun y => (v y)^2) =ᵐ[μ] (fun y => G (x,y)) := by
      filter_upwards [hH] with y hy
      exact Real.sq_sqrt (mul_nonneg
        (div_nonneg (mul_nonneg (hk₀ x y) hx.le) hy.le) (sq_nonneg _))
    have hu : MemLp u 2 μ :=
      (memLp_two_iff_integrable_sq huMeas).2 ((he.1.div_const _).congr huEq.symm)
    have hv : MemLp v 2 μ :=
      (memLp_two_iff_integrable_sq hvMeas).2 (hg.congr hvEq.symm)
    have huMean : (∫ y, (u y)^2 ∂μ) = ρ := by
      rw [integral_congr_ae huEq,integral_div,he.2,mul_div_cancel_right₀ _ hx.ne']
    have hp : (fun y => u y * v y) =ᵐ[μ] (fun y => ‖k x y * f y‖) := by
      filter_upwards [hH] with y hy
      dsimp [u,v]
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (hk₀ x y) hy.le) hx.le)]
      have hprod : k x y * H y / H x * G (x,y) = (k x y * f y)^2 := by
        dsimp [G]
        field_simp
      rw [hprod,Real.sqrt_sq_eq_abs]
    have hProd : Integrable (fun y => u y * v y) μ := hu.integrable_mul hv
    have hKi : Integrable (fun y => k x y * f y) μ :=
      (integrable_norm_iff ((hKrow.aestronglyMeasurable).mul hf.aestronglyMeasurable)).1
        (hProd.congr hp)
    refine ⟨hKi,?_⟩
    have hA := norm_integral_le_integral_norm (μ := μ) (f := fun y => k x y * f y)
    rw [← integral_congr_ae hp] at hA
    have hCS := integral_sq_mul_le_of_memLp_two hu hv
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    rw [huMean,integral_congr_ae hvEq] at hCS
    have hA₂ := pow_le_pow_left₀ (norm_nonneg _) hA 2
    rw [Real.norm_eq_abs,sq_abs] at hA₂
    exact hA₂.trans hCS
  have hActionM : AEStronglyMeasurable (fun x => ∫ y, k x y * f y ∂μ) μ :=
    (hkm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hSquare : Integrable (fun x => (∫ y, k x y * f y ∂μ)^2) μ := by
    have hm : AEStronglyMeasurable (fun x => (∫ y, k x y * f y ∂μ)^2) μ :=
      (continuous_id.pow 2).comp_aestronglyMeasurable hActionM
    apply (hGint.integral_prod_left.const_mul ρ).mono' hm
    filter_upwards [hRow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.2
  refine ⟨hRow.mono fun _ h => h.1,(memLp_two_iff_integrable_sq hActionM).2 hSquare,?_⟩
  have hb := integral_mono_ae hSquare (hGint.integral_prod_left.const_mul ρ) (hRow.mono fun _ h => h.2)
  rw [integral_const_mul,hGmean] at hb
  simpa [pow_two,mul_assoc] using hb

/-- The scalar expansion in §3.9.1 gives speed symmetry on the interval. -/
theorem scalar_spectral_kernel_symmetric_of_expansion (I : Set ℝ) (lam : ℕ → ℝ)
    (φ : ℕ → ℝ → ℝ) (q : ℝ → ℝ → ℝ → ℝ)
    (hExpansion : ∀ t > 0, ∀ x ∈ I, ∀ y ∈ I,
      Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, Real.exp (-lam j*t)*φ j x*φ j y)
        atTop (nhds (q t x y)))
    {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ I, ∀ y ∈ I, q t x y = q t y x := by
  intro x hx y hy
  have hEq :
      (fun m : ℕ => ∑ j ∈ Finset.range m, Real.exp (-lam j*t)*φ j x*φ j y) =
      (fun m : ℕ => ∑ j ∈ Finset.range m, Real.exp (-lam j*t)*φ j y*φ j x) := by
    funext m
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hxy := hExpansion t ht x hx y hy
  rw [hEq] at hxy
  exact tendsto_nhds_unique hxy (hExpansion t ht y hy x hx)

/-- Scalar speed symmetry gives chamber determinant symmetry on the
support of the ordered speed measure. -/
theorem ae_determinantKernel_symm_of_speed_symm {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {I : Set ℝ} (hI : ∀ᵐ z ∂μ, z ∈ I) {q : ℝ → ℝ → ℝ}
    (hq : ∀ x ∈ I, ∀ y ∈ I, q x y = q y x) :
    let ν := orderedSpectralMeasure μ n
    ∀ᵐ z ∂ν.prod ν, determinantKernel q z.1 z.2 = determinantKernel q z.2 z.1 := by
  intro ν
  have hRange : ∀ᵐ z ∂ν, ∀ i, z i ∈ I := by
    apply ae_restrict_of_ae
    exact ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually hI
  have hFst : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂ν.prod ν, ∀ i, z.1 i ∈ I :=
    Measure.quasiMeasurePreserving_fst.ae hRange
  have hSnd : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂ν.prod ν, ∀ i, z.2 i ∈ I :=
    Measure.quasiMeasurePreserving_snd.ae hRange
  filter_upwards [hFst,hSnd] with z hx hy
  unfold determinantKernel
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin n => q (z.2 i) (z.1 j))]
  congr 1
  ext i j
  exact hq _ (hx i) _ (hy j)

/-- Apply the weighted L² estimate to the actual ordered Karlin–McGregor
kernel, including its genuine nonnegative density and Bochner action. -/
theorem spectralKMKernel_memLp_and_integral_sq_le {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {q : ℝ → ℝ → ℝ} (hqm : Measurable (uncurry q))
    (hSym : let ν := orderedSpectralMeasure μ n
      ∀ᵐ z ∂ν.prod ν, determinantKernel q z.1 z.2 = determinantKernel q z.2 z.1)
    {H : (Fin n → ℝ) → ℝ} (hHm : AEStronglyMeasurable H (orderedSpectralMeasure μ n))
    (hH : ∀ᵐ x ∂orderedSpectralMeasure μ n, 0 < H x) {ρ : ℝ}
    (hEig : ∀ᵐ x ∂orderedSpectralMeasure μ n, Integrable H (spectralKMKernel μ q x) ∧
      (∫ y, H y ∂spectralKMKernel μ q x) = ρ * H x)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (orderedSpectralMeasure μ n)) :
    let ν := orderedSpectralMeasure μ n
    (∀ᵐ x ∂ν, Integrable f (spectralKMKernel μ q x)) ∧
      MemLp (fun x => ∫ y, f y ∂spectralKMKernel μ q x) 2 ν ∧
      (∫ x, (∫ y, f y ∂spectralKMKernel μ q x)^2 ∂ν) ≤ ρ^2 * (∫ x, (f x)^2 ∂ν) := by
  intro ν
  let d (x y : Fin n → ℝ) := ENNReal.ofReal (determinantKernel q x y)
  let k (x y : Fin n → ℝ) := (d x y).toReal
  have hdm : Measurable (uncurry d) :=
    (measurable_uncurry_spectralKM_determinant hqm).ennreal_ofReal
  have hk : Measurable (uncurry k) := hdm.ennreal_toReal
  have hdrow (x : Fin n → ℝ) : Measurable (d x) := hdm.comp measurable_prodMk_left
  have hInt (x : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :
      Integrable g (spectralKMKernel μ q x) ↔ Integrable (fun y => k x y * g y) ν := by
    rw [spectralKMKernel_apply μ hqm]
    exact integrable_withDensity_iff_integrable_smul' (hdrow x)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  have hAct (x : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :
      (∫ y, g y ∂spectralKMKernel μ q x) = ∫ y, k x y * g y ∂ν := by
    rw [spectralKMKernel_apply μ hqm]
    exact integral_withDensity_eq_integral_toReal_smul₀ (hdrow x).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  have hkSym : ∀ᵐ z ∂ν.prod ν, k z.1 z.2 = k z.2 z.1 :=
    hSym.mono fun _ h => congrArg (fun r : ℝ => (ENNReal.ofReal r).toReal) h
  have he : ∀ᵐ x ∂ν, Integrable (fun y => k x y * H y) ν ∧
      (∫ y, k x y * H y ∂ν) = ρ * H x := by
    filter_upwards [hEig] with x h
    exact ⟨(hInt x H).mp h.1,(hAct x H).symm.trans h.2⟩
  obtain ⟨hi,hLp,hL2⟩ := memLp_symmetric_density_action_and_integral_sq_le ν hk
    (fun _ _ => ENNReal.toReal_nonneg) hkSym hHm hH he hf
  refine ⟨hi.mono (fun x hx => (hInt x f).mpr hx),?_,?_⟩
  · simpa only [hAct] using hLp
  · simpa only [hAct] using hL2

/-- Every nonzero real L² eigenfunction of the actual chamber kernel has
an eigenvalue bounded in absolute value by the positive state's eigenvalue. -/
theorem spectralKMKernel_L2_eigenvalue_abs_le {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {q : ℝ → ℝ → ℝ} (hqm : Measurable (uncurry q))
    (hSym : let ν := orderedSpectralMeasure μ n
      ∀ᵐ z ∂ν.prod ν, determinantKernel q z.1 z.2 = determinantKernel q z.2 z.1)
    {H : (Fin n → ℝ) → ℝ} (hHm : AEStronglyMeasurable H (orderedSpectralMeasure μ n))
    (hH : ∀ᵐ x ∂orderedSpectralMeasure μ n, 0 < H x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hEig : ∀ᵐ x ∂orderedSpectralMeasure μ n, Integrable H (spectralKMKernel μ q x) ∧
      (∫ y, H y ∂spectralKMKernel μ q x) = ρ * H x)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (orderedSpectralMeasure μ n))
    (hf₀ : ¬ f =ᵐ[orderedSpectralMeasure μ n] 0) {η : ℝ}
    (hF : ∀ᵐ x ∂orderedSpectralMeasure μ n, (∫ y, f y ∂spectralKMKernel μ q x) = η * f x) :
    |η| ≤ ρ := by
  let ν := orderedSpectralMeasure μ n
  obtain ⟨_,_,hb⟩ := spectralKMKernel_memLp_and_integral_sq_le μ hqm hSym hHm hH hEig hf
  change (∫ x, (∫ y, f y ∂spectralKMKernel μ q x)^2 ∂ν) ≤ ρ^2 * (∫ x, (f x)^2 ∂ν) at hb
  have hEq : (∫ x, (∫ y, f y ∂spectralKMKernel μ q x)^2 ∂ν) =
      η^2 * (∫ x, (f x)^2 ∂ν) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx,mul_pow]
  have hNonneg : ∀ᵐ x ∂ν, 0 ≤ (f x)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hPos : 0 < ∫ x, (f x)^2 ∂ν := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hNonneg)
    intro hZero
    have hz := (integral_eq_zero_iff_of_nonneg_ae hNonneg hf.integrable_sq).mp hZero.symm
    apply hf₀
    filter_upwards [hz] with x hx
    exact eq_zero_of_pow_eq_zero hx
  rw [hEq] at hb
  apply (sq_le_sq₀ (abs_nonneg η) hρ).mp
  rw [sq_abs]
  exact (mul_le_mul_iff_of_pos_right hPos).mp hb

/-- Ordered real decay rates cannot fall below the positive state's rate.
Here the two rates are compared at any one strictly positive time. -/
theorem spectralKMKernel_L2_eigenrate_ge {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    {q : ℝ → ℝ → ℝ} (hqm : Measurable (uncurry q))
    (hSym : let ν := orderedSpectralMeasure μ n
      ∀ᵐ z ∂ν.prod ν, determinantKernel q z.1 z.2 = determinantKernel q z.2 z.1)
    {H : (Fin n → ℝ) → ℝ} (hHm : AEStronglyMeasurable H (orderedSpectralMeasure μ n))
    (hH : ∀ᵐ x ∂orderedSpectralMeasure μ n, 0 < H x) {t : ℝ} (ht : 0 < t) {L l : ℝ}
    (hEig : ∀ᵐ x ∂orderedSpectralMeasure μ n, Integrable H (spectralKMKernel μ q x) ∧
      (∫ y, H y ∂spectralKMKernel μ q x) = Real.exp (-L*t) * H x)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (orderedSpectralMeasure μ n))
    (hf₀ : ¬ f =ᵐ[orderedSpectralMeasure μ n] 0)
    (hF : ∀ᵐ x ∂orderedSpectralMeasure μ n,
      (∫ y, f y ∂spectralKMKernel μ q x) = Real.exp (-l*t) * f x) :
    L ≤ l := by
  have h := spectralKMKernel_L2_eigenvalue_abs_le μ hqm hSym hHm hH (Real.exp_pos _).le
    hEig hf hf₀ hF
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp] at h
  exact (mul_le_mul_iff_of_pos_right ht).mp (by simpa only [neg_mul,neg_le_neg_iff] using h)

end InterlacingDiffusions
