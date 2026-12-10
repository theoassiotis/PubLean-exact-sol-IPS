module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ExactSolIPS
noncomputable section

private theorem norm_integral_density_test_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {g f : A → ℝ} (hg : Integrable g μ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∫ x, g x * f x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := by
  apply norm_integral_le_of_norm_le hg.norm
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf x)

private theorem norm_integral_density_test_sub_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {g h f : A → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ x, g x * f x ∂μ) - ∫ x, h x * f x ∂μ‖ ≤ ∫ x, ‖g x - h x‖ ∂μ := by
  have hfa := hf.aestronglyMeasurable (μ := μ)
  rw [← integral_sub (hg.mul_bdd hfa (ae_of_all _ hB)) (hh.mul_bdd hfa (ae_of_all _ hB))]
  simpa only [Pi.sub_apply, sub_mul] using norm_integral_density_test_le (hg.sub hh) hB

private theorem tendsto_integral_density_test {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {g : ℕ → A → ℝ} {h f : A → ℝ}
    (hg : ∀ n, Integrable (g n) μ) (hh : Integrable h μ)
    (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ 1)
    (hT : Tendsto (fun n => ∫ x, ‖g n x - h x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x * f x ∂μ) atTop (𝓝 (∫ x, h x * f x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    norm_integral_density_test_sub_le (hg n) hh hf hB) hT

/-- A finite sum of observation pushforwards preserves signed (L^1)
limits. Pointwise limits of the approximate densities suffice on the
observation side, even without a common domination for those densities. -/
theorem signedObservationDensity_limit
    {A Z L : Type*} [MeasurableSpace A] [MeasurableSpace Z] [Fintype L]
    {μ : Measure A} {ν : Measure Z} (φ : L → A → Z) (hφ : ∀ i, Measurable (φ i))
    {ρ : ℕ → A → ℝ} {ρlim : A → ℝ} (hρ : ∀ n, Integrable (ρ n) μ) (hρlim : Integrable ρlim μ)
    (hρt : Tendsto (fun n => ∫ x, ‖ρ n x - ρlim x‖ ∂μ) atTop (𝓝 0))
    {d : ℕ → Z → ℝ} {dlim : Z → ℝ} (hd : ∀ n, Integrable (d n) ν)
    (hdM : ∀ n, Measurable (d n))
    (hdt : ∀ᵐ y ∂ν, Tendsto (fun n => d n y) atTop (𝓝 (dlim y)))
    (hLaw : ∀ n (f : Z → ℝ), Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      (∫ y, d n y * f y ∂ν) = ∑ i : L, ∫ x, ρ n x * f (φ i x) ∂μ) :
    Integrable dlim ν ∧
      Tendsto (fun n => ∫ y, ‖d n y - dlim y‖ ∂ν) atTop (𝓝 0) ∧
      ∀ (f : Z → ℝ), Measurable f → (∀ y, ‖f y‖ ≤ 1) →
        (∫ y, dlim y * f y ∂ν) = ∑ i : L, ∫ x, ρlim x * f (φ i x) ∂μ := by
  classical
  let r (n : ℕ) := ∫ x, ‖ρ n x - ρlim x‖ ∂μ
  let C := (Fintype.card L : ℝ)
  have hPair (n m : ℕ) : (∫ y, ‖d n y - d m y‖ ∂ν) ≤ C * (r n + r m) := by
    let f (y : Z) : ℝ := if 0 ≤ d n y - d m y then 1 else -1
    have hf : Measurable f :=
      measurable_const.ite (measurableSet_le measurable_const ((hdM n).sub (hdM m))) measurable_const
    have hB (y : Z) : ‖f y‖ ≤ 1 := by unfold f; split_ifs <;> simp
    have hAbs (y : Z) : ‖d n y - d m y‖ = d n y * f y - d m y * f y := by
      rw [← sub_mul, Real.norm_eq_abs]
      by_cases h : 0 ≤ d n y - d m y
      · rw [abs_of_nonneg h, show f y = 1 from ite_eq_left h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h), show f y = -1 from ite_eq_right h, mul_neg_one]
    have hF := hf.aestronglyMeasurable (μ := ν)
    have hρdif : (∫ x, ‖ρ n x - ρ m x‖ ∂μ) ≤ r n + r m := by
      change (∫ x, ‖(ρ n - ρ m) x‖ ∂μ) ≤
        (∫ x, ‖(ρ n - ρlim) x‖ ∂μ) + ∫ x, ‖(ρ m - ρlim) x‖ ∂μ
      rw [← integral_add ((hρ n).sub hρlim).norm ((hρ m).sub hρlim).norm]
      apply integral_mono ((hρ n).sub (hρ m)).norm
        (((hρ n).sub hρlim).norm.add ((hρ m).sub hρlim).norm)
      intro x
      change ‖ρ n x - ρ m x‖ ≤ ‖ρ n x - ρlim x‖ + ‖ρ m x - ρlim x‖
      rw [norm_sub_rev (ρ m x) (ρlim x)]
      exact norm_sub_le_norm_sub_add_norm_sub (ρ n x) (ρlim x) (ρ m x)
    simp_rw [hAbs]
    rw [integral_sub ((hd n).mul_bdd hF (ae_of_all _ hB)) ((hd m).mul_bdd hF (ae_of_all _ hB)),
      hLaw n f hf hB, hLaw m f hf hB, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : L, (r n + r m) := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans
          ((norm_integral_density_test_sub_le (hρ n) (hρ m) (hf.comp (hφ i))
            (fun x => hB (φ i x))).trans hρdif)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
  have hDmeas := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hd n).aestronglyMeasurable) hdt
  have hDiff (n : ℕ) : eLpNorm (d n - dlim) 1 ν ≤ ENNReal.ofReal (C * r n) := by
    have hFat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1)
      (fun m => ((hd n).sub (hd m)).aestronglyMeasurable) (d n - dlim)
      ((hd n).aestronglyMeasurable.sub hDmeas)
      (hdt.mono fun y hy => tendsto_const_nhds.sub hy)
    apply hFat.trans
    have hComp : (fun m => eLpNorm (d n - d m) 1 ν) ≤ᶠ[atTop]
        fun m => ENNReal.ofReal (C * (r n + r m)) := Eventually.of_forall fun m => by
      change eLpNorm (d n - d m) 1 ν ≤ ENNReal.ofReal (C * (r n + r m))
      rw [eLpNorm_one_eq_lintegral_enorm ((hd n).sub (hd m)).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hd n).sub (hd m))]
      exact ENNReal.ofReal_le_ofReal (hPair n m)
    have hLim : Tendsto (fun m => ENNReal.ofReal (C * (r n + r m))) atTop
        (𝓝 (ENNReal.ofReal (C * r n))) := by
      change Tendsto (ENNReal.ofReal ∘ fun m => C * (r n + r m)) atTop _
      simpa only [add_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.add hρt).const_mul C)
    exact (Filter.liminf_le_liminf hComp).trans_eq hLim.liminf_eq
  have hDint (n : ℕ) : Integrable (d n - dlim) ν := by
    rw [← memLp_one_iff_integrable]
    exact (hDiff n).trans_lt ENNReal.ofReal_lt_top
  have hDlim : Integrable dlim ν := by
    convert (hd 0).sub (hDint 0) using 1
    ext y
    simp
  have hT : Tendsto (fun n => ∫ y, ‖d n y - dlim y‖ ∂ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
      (by simpa only [mul_zero] using hρt.const_mul C)
    intro n
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDiff n)
    rw [eLpNorm_one_eq_lintegral_enorm (hDint n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hDint n),
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => norm_nonneg _)))] at h
    exact h
  refine ⟨hDlim,hT,fun f hf hB => ?_⟩
  have hLeft := tendsto_integral_density_test hd hDlim hf hB hT
  have hRight := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_integral_density_test hρ hρlim (hf.comp (hφ i)) (fun x => hB _) hρt
  exact tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hLaw n f hf hB).symm))

/-- Exhausting the physical domain preserves an integrable signed density
in (L^1). Normalization by any factor tending to one is included. -/
theorem tendsto_normalizedIndicator_density {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {ρ : A → ℝ} (hρ : Integrable ρ μ)
    {S : ℕ → Set A} (hS : ∀ n, MeasurableSet (S n))
    (hCover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ S n) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) :
    (∀ n, Integrable (fun x => (c n)⁻¹ * (S n).indicator ρ x) μ) ∧
      Tendsto (fun n => ∫ x, ‖(c n)⁻¹ * (S n).indicator ρ x - ρ x‖ ∂μ) atTop (𝓝 0) := by
  let g (n : ℕ) (x : A) := (c n)⁻¹ * (S n).indicator ρ x
  have hg (n : ℕ) : Integrable (g n) μ := (hρ.indicator (hS n)).const_mul _
  refine ⟨hg,?_⟩
  have hcInv : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hc.inv₀ one_ne_zero
  have hB : ∀ᶠ n in atTop, ‖(c n)⁻¹‖ ≤ 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hcInv) 1 zero_lt_one] with n hn
    rw [dist_eq_norm] at hn
    have hT := norm_add_le ((c n)⁻¹ - 1) (1 : ℝ)
    rw [sub_add_cancel, norm_one] at hT
    linarith
  have hDom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖‖g n x - ρ x‖‖ ≤ 3 * ‖ρ x‖ := by
    filter_upwards [hB] with n hn
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hI : ‖(S n).indicator ρ x‖ ≤ ‖ρ x‖ := by
      by_cases hx : x ∈ S n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    apply (norm_sub_le _ _).trans
    have hG : ‖g n x‖ ≤ 2 * ‖ρ x‖ := by
      change ‖(c n)⁻¹ * (S n).indicator ρ x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hn hI (norm_nonneg _) (by norm_num)
    linarith
  have hPoint : ∀ᵐ x ∂μ, Tendsto (fun n => ‖g n x - ρ x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hCover] with x hx
    have hE : (fun n => (c n)⁻¹ * ρ x) =ᶠ[atTop] fun n => g n x := by
      filter_upwards [hx] with n hn
      change _ = (c n)⁻¹ * (S n).indicator ρ x
      rw [Set.indicator_of_mem hn]
    have hT : Tendsto (fun n => g n x) atTop (𝓝 (ρ x)) := by
      simpa only [one_mul] using (hcInv.mul tendsto_const_nhds).congr' hE
    simpa only [sub_self, norm_zero] using (hT.sub (tendsto_const_nhds (x := ρ x))).norm
  change Tendsto (fun n => ∫ x, ‖g n x - ρ x‖ ∂μ) atTop (𝓝 0)
  simpa only [Pi.sub_apply, integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x => 3 * ‖ρ x‖) (Eventually.of_forall fun n => ((hg n).sub hρ).norm.aestronglyMeasurable)
    hDom (hρ.norm.const_mul _) hPoint

end
end ExactSolIPS
