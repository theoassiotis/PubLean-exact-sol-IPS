import IntrinsicItoMartingaleConsumer
import LaguerreEvolution.Internal.QuadraticDriftPerturbation

/-! Continuous finite-variation perturbations on the same uniform grids
as the intrinsic martingale Taylor expansion. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
private theorem brownianQuadraticSum_nonneg (M : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ brownianQuadraticSum M (uniformItoTime T n) (n+1) ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
theorem uniformQuadraticSum_le_of_variationBound
    (V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) (D : ℝ≥0)
    (hV : (∑ j ∈ Finset.range (n+1),
      |V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω|) ≤ D) :
    brownianQuadraticSum V (uniformItoTime T n) (n+1) ω ≤ (D : ℝ)^2 := by
  let a (j : ℕ) := |V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω|
  have he (j : ℕ) : (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω)^2 = a j * a j := by
    rw [← sq_abs, pow_two]
  change (∑ j ∈ Finset.range (n+1), _) ≤ (D:ℝ)^2
  simp only [he]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (D:ℝ)*a j := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (Finset.single_le_sum (f := a) (fun i _ => abs_nonneg _) hj).trans hV
    _ ≤ _ := by
      rw [← Finset.mul_sum, pow_two]
      exact mul_le_mul_of_nonneg_left hV D.coe_nonneg

/-- A bounded amount of finite variation preserves uniform square-mean
control of the squared increments. The starting point cancels exactly. -/
theorem integral_sq_uniformQuadraticSum_finiteVariation_le
    (X M V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (K D : ℝ≥0)
    {initial : Ω → ℝ}
    (hEq : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (V t ω + M t ω))
    (hV : ∀ᵐ ω ∂μ, brownianQuadraticSum V (uniformItoTime T n) (n+1) ω ≤ D)
    (hM₂ : MemLp (brownianQuadraticSum M (uniformItoTime T n) (n+1)) 2 μ)
    (hK : (∫ ω, (brownianQuadraticSum M (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤ K) :
    (∫ ω, (brownianQuadraticSum X (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤
      ((8*K+8*D^2 : ℝ≥0) : ℝ) := by
  let Q (Z : ℝ≥0 → Ω → ℝ) := brownianQuadraticSum Z (uniformItoTime T n) (n+1)
  have hm : Integrable (fun ω => (Q M ω)^2) μ := by
    simpa only [Q,pow_two,Pi.mul_def] using hM₂.integrable_mul hM₂
  have hb : ∀ᵐ ω ∂μ, (Q X ω)^2 ≤ 8*(Q M ω)^2 + 8*(D:ℝ)^2 := by
    filter_upwards [hEq,hV] with ω he hv
    have hd : Q X ω ≤ 2 * Q V ω + 2 * Q M ω := by
      unfold Q brownianQuadraticSum
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have ha :
          X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω =
            (V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω) +
            (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω) := by
        rw [he (uniformItoTime T n (j+1)),he (uniformItoTime T n j)]
        ring
      rw [ha]
      nlinarith only [sq_nonneg
        ((V (uniformItoTime T n (j+1)) ω - V (uniformItoTime T n j) ω) -
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω))]
    have hp := pow_le_pow_left₀ (brownianQuadraticSum_nonneg X T n ω)
      (hd.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) le_rfl)) 2
    nlinarith only [hp,sq_nonneg ((D:ℝ)-Q M ω)]
  have hi : Integrable (fun ω => 8*(Q M ω)^2+8*(D:ℝ)^2) μ :=
    (hm.const_mul 8).add (integrable_const _)
  calc
    _ ≤ ∫ ω, 8*(Q M ω)^2+8*(D:ℝ)^2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi hb
    _ = 8*(∫ ω, (Q M ω)^2 ∂μ)+8*(D:ℝ)^2 := by
      rw [integral_add (hm.const_mul 8) (integrable_const _),integral_const_mul,integral_const,
        probReal_univ,one_smul]
    _ ≤ _ := by
      push_cast
      gcongr

/-- If the squared increments of the finite-variation contribution tend to
zero, then all bounded predictable weighted squared-increment changes
vanish in mean on every event. -/
theorem setIntegral_uniformQuadraticPerturbation_tendsto_zero
    (X M V W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (C D K : ℝ≥0)
    {initial : Ω → ℝ}
    (hEq : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (V t ω + M t ω))
    (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hMm : ∀ t, AEStronglyMeasurable (M t) μ)
    (hVm : ∀ t, AEStronglyMeasurable (V t) μ)
    (hWm : ∀ t, AEStronglyMeasurable (W t) μ)
    (hWb : ∀ᵐ ω ∂μ, ∀ t, ‖W t ω‖ ≤ (C : ℝ))
    (hVb : ∀ n, ∀ᵐ ω ∂μ, brownianQuadraticSum V (uniformItoTime T n) (n+1) ω ≤ D)
    (hVc : ∀ᵐ ω ∂μ, Tendsto
      (fun n => brownianQuadraticSum V (uniformItoTime T n) (n+1) ω) atTop (𝓝 0))
    (hM₂ : ∀ n, MemLp (brownianQuadraticSum M (uniformItoTime T n) (n+1)) 2 μ)
    (hK : ∀ n, (∫ ω, (brownianQuadraticSum M (uniformItoTime T n) (n+1) ω)^2 ∂μ) ≤ K)
    (U : Set Ω) :
    Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1), W (uniformItoTime T n j) ω *
      ((X (uniformItoTime T n (j+1)) ω - X (uniformItoTime T n j) ω)^2 -
        (M (uniformItoTime T n (j+1)) ω - M (uniformItoTime T n j) ω)^2) ∂μ) atTop (𝓝 0) := by
  let Q (Z : ℝ≥0 → Ω → ℝ) (n : ℕ) := brownianQuadraticSum Z (uniformItoTime T n) (n+1)
  let Δ (Z : ℝ≥0 → Ω → ℝ) (n j : ℕ) (ω : Ω) :=
    Z (uniformItoTime T n (j+1)) ω - Z (uniformItoTime T n j) ω
  let R (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1),
    W (uniformItoTime T n j) ω * (Δ X n j ω ^ 2 - Δ M n j ω ^ 2)
  let B (n : ℕ) (ω : Ω) := (C:ℝ)*(Q V n ω + 2*Real.sqrt (Q V n ω))
  let L (n : ℕ) (ω : Ω) := 1+Q M n ω
  let C' : ℝ≥0 := ⟨(C:ℝ)*((D:ℝ)+2*Real.sqrt D),by positivity⟩
  have hB₀ (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ B n ω := ae_of_all _ fun ω =>
    mul_nonneg C.coe_nonneg (add_nonneg (brownianQuadraticSum_nonneg V T n ω)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hL₀ (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ L n ω := ae_of_all _ fun ω =>
    add_nonneg zero_le_one (brownianQuadraticSum_nonneg M T n ω)
  have hQVm (n : ℕ) : AEStronglyMeasurable (Q V n) μ := by
    unfold Q brownianQuadraticSum
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact ((hVm _).sub (hVm _)).pow 2
  have hBm (n : ℕ) : AEStronglyMeasurable (B n) μ :=
    ((hQVm n).add ((Real.continuous_sqrt.comp_aestronglyMeasurable (hQVm n)).const_mul 2)).const_mul C
  have hBB (n : ℕ) : ∀ᵐ ω ∂μ, B n ω ≤ (C':ℝ) := by
    filter_upwards [hVb n] with ω h
    exact mul_le_mul_of_nonneg_left (add_le_add h
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))) C.coe_nonneg
  have hBc : ∀ᵐ ω ∂μ, Tendsto (fun n => B n ω) atTop (𝓝 0) := by
    filter_upwards [hVc] with ω h
    have hc := (Real.continuous_sqrt.tendsto (0:ℝ)).comp h
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero,add_zero,B] using
      (h.add (hc.const_mul 2)).const_mul (C:ℝ)
  have hL₂ (n : ℕ) : MemLp (L n) 2 μ := (memLp_const (1:ℝ)).add (hM₂ n)
  have hLK (n : ℕ) : (∫ ω, (L n ω)^2 ∂μ) ≤ ((2+2*K : ℝ≥0):ℝ) := by
    have hi : Integrable (fun ω => (Q M n ω)^2) μ := by
      simpa only [Q,pow_two,Pi.mul_def] using (hM₂ n).integrable_mul (hM₂ n)
    calc
      _ ≤ ∫ ω, 2 + 2*(Q M n ω)^2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_const _).add (hi.const_mul 2))
        exact ae_of_all _ fun ω => by
          change (1 + Q M n ω)^2 ≤ 2 + 2*(Q M n ω)^2
          nlinarith only [sq_nonneg (Q M n ω - 1)]
      _ = 2+2*(∫ ω, (Q M n ω)^2 ∂μ) := by
        rw [integral_add (integrable_const _) (hi.const_mul 2),integral_const_mul,integral_const,
          probReal_univ,one_smul]
      _ ≤ _ := by push_cast; gcongr; exact hK n
  have hUpper := integral_mul_tendsto_zero_of_ae_mesh_bound hBm hL₂ hB₀ hL₀ C' (2+2*K) hBB hLK hBc
  have hRm (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    unfold R Δ
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact (hWm _).mul ((((hXm _).sub (hXm _)).pow 2).sub (((hMm _).sub (hMm _)).pow 2))
  have hBound (n : ℕ) : ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ B n ω * L n ω := by
    filter_upwards [hEq,hWb] with ω he hw
    have hΔ (j : ℕ) : Δ X n j ω = Δ V n j ω + Δ M n j ω := by
      dsimp only [Δ]
      rw [he (uniformItoTime T n (j+1)), he (uniformItoTime T n j)]
      ring
    have h := finite_weighted_quadratic_perturbation_bound (fun j => Δ V n j ω)
      (fun j => Δ M n j ω) (fun j => W (uniformItoTime T n j) ω) (n+1) C
      (fun j _ => hw _)
    simp only [← hΔ, ← Real.norm_eq_abs] at h
    unfold B
    rw [mul_assoc]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    have ha := brownianQuadraticSum_nonneg V T n ω
    have hb := brownianQuadraticSum_nonneg M T n ω
    have hs := Real.sqrt_nonneg (Q M n ω)
    have hsq := Real.sq_sqrt hb
    have hL : Real.sqrt (Q M n ω) ≤ L n ω := by
      unfold L
      nlinarith only [sq_nonneg (Real.sqrt (Q M n ω)-1),hsq]
    calc
      Q V n ω + 2*Real.sqrt (Q V n ω)*Real.sqrt (Q M n ω) ≤
          Q V n ω * L n ω + 2*Real.sqrt (Q V n ω)*L n ω :=
        add_le_add (le_mul_of_one_le_right ha (by unfold L; linarith only [hb]))
          (mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      _ = _ := by ring
  have hFinal (n : ℕ) : ‖∫ ω in U, R n ω ∂μ‖ ≤ ∫ ω, B n ω * L n ω ∂μ := by
    have hB₂ : MemLp (B n) 2 μ := MemLp.of_bound (hBm n) (C':ℝ) (by
      filter_upwards [hB₀ n,hBB n] with ω h0 h
      simpa only [Real.norm_of_nonneg h0] using h)
    have hi : Integrable (fun ω => B n ω * L n ω) μ := hB₂.integrable_mul (hL₂ n)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.restrict
        (ae_restrict_of_ae (hBound n))).trans
        (setIntegral_le_integral hi (by
          filter_upwards [hB₀ n,hL₀ n] with ω ha hb
          exact mul_nonneg ha hb)))
  exact squeeze_zero_norm hFinal hUpper

#print axioms integral_sq_uniformQuadraticSum_finiteVariation_le
#print axioms setIntegral_uniformQuadraticPerturbation_tendsto_zero

end ExactSolIPS
