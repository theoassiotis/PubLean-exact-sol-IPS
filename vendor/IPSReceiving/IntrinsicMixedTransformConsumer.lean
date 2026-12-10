import IntrinsicMixedVariationConsumer

/-! A pair of scalar transforms has the exact product of its two
first derivatives in the mixed quadratic sums. -/

open Filter Function MeasureTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem firstTaylorAbsBound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (E : ℝ≥0) (hE : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (E:ℝ)) (x y : ℝ) :
    |f y - f x - deriv f x * (y-x)| ≤ (E:ℝ)/2 * (y-x)^2 := by
  by_cases hxy : x=y
  · simp [hxy]
  obtain ⟨z,_,hz⟩ := taylor_second_order_mean f hf x y hxy
  rw [hz,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (y-x)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hE z) (by norm_num)) (sq_nonneg _)

private theorem firstOrderProductTaylorBound
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (Df Dg Ef Eg : ℝ≥0)
    (hf₁ : ∀ z, ‖deriv f z‖ ≤ (Df:ℝ)) (hg₁ : ∀ z, ‖deriv g z‖ ≤ (Dg:ℝ))
    (hf₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (Ef:ℝ)) (hg₂ : ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (Eg:ℝ))
    (x x' y y' : ℝ) :
    |(f x'-f x)*(g y'-g y) - (deriv f x*deriv g y)*((x'-x)*(y'-y))| ≤
      ((Ef:ℝ)/2*(Dg:ℝ)) * |y'-y| * (x'-x)^2 + ((Eg:ℝ)/2*(Df:ℝ)) * |x'-x| * (y'-y)^2 := by
  let a := x'-x
  let b := y'-y
  let d := f x'-f x
  let e := g y'-g y
  let p := deriv f x
  let q := deriv g y
  have he : d*e - (p*q)*(a*b) = (d - p*a)*e + (p*a)*(e-q*b) := by ring
  have hLip : LipschitzWith Dg g := lipschitzWith_of_nnnorm_deriv_le
    (hg.differentiable (by norm_num)) (fun x => NNReal.coe_le_coe.mp (hg₁ x))
  have heb : |e| ≤ (Dg:ℝ)*|b| := by
    simpa only [Real.dist_eq,e,b] using hLip.dist_le_mul y' y
  have hpa : |p*a| ≤ (Df:ℝ)*|a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf₁ _) (abs_nonneg _)
  have ha := firstTaylorAbsBound f hf Ef hf₂ x x'
  have hb := firstTaylorAbsBound g hg Eg hg₂ y y'
  change |d*e - (p*q)*(a*b)| ≤ _
  rw [he]
  calc
    _ ≤ |(d-p*a)*e|+|(p*a)*(e-q*b)| := abs_add_le _ _
    _ ≤ (((Ef:ℝ)/2)*a^2)*((Dg:ℝ)*|b|) + ((Df:ℝ)*|a|)*(((Eg:ℝ)/2)*b^2) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha heb (abs_nonneg _) (by positivity))
        (mul_le_mul hpa hb (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Mixed quadratic sums of two smooth coordinate transforms differ in
first mean from the derivative-weighted original sums by a term tending
to zero. No independence or Brownian path is assumed. -/
theorem setIntegral_uniformMixedTransform_tendsto_zero
    (X Y : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) μ)
    (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (hYc : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω))
    (A B : ℝ≥0) (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (A:ℝ))
    (hYb : ∀ᵐ ω ∂μ, ∀ t, ‖Y t ω‖ ≤ (B:ℝ))
    (T : ℝ≥0) (K L : ℝ≥0)
    (hQX : ∀ n, MemLp (uniformMeshSquare X T n) 2 μ)
    (hQY : ∀ n, MemLp (uniformMeshSquare Y T n) 2 μ)
    (hK : ∀ n, (∫ ω, (uniformMeshSquare X T n ω)^2 ∂μ) ≤ K)
    (hL : ∀ n, (∫ ω, (uniformMeshSquare Y T n ω)^2 ∂μ) ≤ L)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (Df Dg Ef Eg : ℝ≥0)
    (hf₁ : ∀ z, ‖deriv f z‖ ≤ (Df:ℝ)) (hg₁ : ∀ z, ‖deriv g z‖ ≤ (Dg:ℝ))
    (hf₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (Ef:ℝ)) (hg₂ : ∀ z, ‖iteratedDeriv 2 g z‖ ≤ (Eg:ℝ))
    (U : Set Ω) :
    Tendsto (fun n => ∫ ω in U, ∑ j ∈ Finset.range (n+1), (
      uniformMeshIncrement (fun t ω => f (X t ω)) T n j ω *
      uniformMeshIncrement (fun t ω => g (Y t ω)) T n j ω -
      (deriv f (X (uniformItoTime T n j) ω)*deriv g (Y (uniformItoTime T n j) ω)) *
        (uniformMeshIncrement X T n j ω * uniformMeshIncrement Y T n j ω)) ∂μ) atTop (𝓝 0) := by
  let Q (n : ℕ) (ω : Ω) := uniformMeshSquare X T n ω + uniformMeshSquare Y T n ω
  let e (n j : ℕ) (ω : Ω) :=
    uniformMeshIncrement (fun t ω => f (X t ω)) T n j ω *
      uniformMeshIncrement (fun t ω => g (Y t ω)) T n j ω -
      (deriv f (X (uniformItoTime T n j) ω)*deriv g (Y (uniformItoTime T n j) ω)) *
        (uniformMeshIncrement X T n j ω * uniformMeshIncrement Y T n j ω)
  let R (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n+1), e n j ω
  let c₁ : ℝ≥0 := Ef/2*Dg
  let c₂ : ℝ≥0 := Eg/2*Df
  have hE (n j : ℕ) (ω : Ω) : |e n j ω| ≤
      (c₁:ℝ) * |uniformMeshIncrement Y T n j ω| * (uniformMeshIncrement X T n j ω)^2 +
      (c₂:ℝ) * |uniformMeshIncrement X T n j ω| * (uniformMeshIncrement Y T n j ω)^2 := by
    simpa only [e,uniformMeshIncrement,c₁,c₂,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat]
      using firstOrderProductTaylorBound f g hf hg Df Dg Ef Eg hf₁ hg₁ hf₂ hg₂
        (X (uniformItoTime T n j) ω) (X (uniformItoTime T n (j+1)) ω)
        (Y (uniformItoTime T n j) ω) (Y (uniformItoTime T n (j+1)) ω)
  have hError (n : ℕ) (ω : Ω) (c : ℝ)
      (hX : ∀ j < n+1, (c₂:ℝ)*|uniformMeshIncrement X T n j ω| ≤ c)
      (hY : ∀ j < n+1, (c₁:ℝ)*|uniformMeshIncrement Y T n j ω| ≤ c) :
      ‖R n ω‖ ≤ c*Q n ω := by
    unfold R
    rw [Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold Q uniformMeshSquare brownianQuadraticSum
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    exact (hE n j ω).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hY j (Finset.mem_range.mp hj)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (hX j (Finset.mem_range.mp hj)) (sq_nonneg _)))
  have hR (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    have hfd : Continuous (deriv f) := by
      simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
    have hgd : Continuous (deriv g) := by
      simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
    unfold R
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    unfold e uniformMeshIncrement
    exact (((hf.continuous.comp_aestronglyMeasurable (hXm _)).sub
      (hf.continuous.comp_aestronglyMeasurable (hXm _))).mul
      ((hg.continuous.comp_aestronglyMeasurable (hYm _)).sub
        (hg.continuous.comp_aestronglyMeasurable (hYm _)))).sub
      (((hfd.comp_aestronglyMeasurable (hXm _)).mul (hgd.comp_aestronglyMeasurable (hYm _))).mul
        (((hXm _).sub (hXm _)).mul ((hYm _).sub (hYm _))))
  have hQ (n : ℕ) : MemLp (Q n) 2 μ := (hQX n).add (hQY n)
  have hQ₀ (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ Q n ω := ae_of_all _ fun ω =>
    add_nonneg (uniformMeshSquare_nonneg X T n ω) (uniformMeshSquare_nonneg Y T n ω)
  have hQb (n : ℕ) : (∫ ω, (Q n ω)^2 ∂μ) ≤ ((2*K+2*L : ℝ≥0):ℝ) := by
    have hXi : Integrable (fun ω => 2*(uniformMeshSquare X T n ω)^2) μ := by
      have hh : Integrable (fun ω => (uniformMeshSquare X T n ω)^2) μ := by
        simpa only [pow_two,Pi.mul_def] using (hQX n).integrable_mul (hQX n)
      exact hh.const_mul 2
    have hYi : Integrable (fun ω => 2*(uniformMeshSquare Y T n ω)^2) μ := by
      have hh : Integrable (fun ω => (uniformMeshSquare Y T n ω)^2) μ := by
        simpa only [pow_two,Pi.mul_def] using (hQY n).integrable_mul (hQY n)
      exact hh.const_mul 2
    calc
      _ ≤ ∫ ω, 2*(uniformMeshSquare X T n ω)^2 + 2*(uniformMeshSquare Y T n ω)^2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hXi.add hYi)
        exact ae_of_all _ fun ω => by
          change (uniformMeshSquare X T n ω+uniformMeshSquare Y T n ω)^2 ≤
            2*(uniformMeshSquare X T n ω)^2 + 2*(uniformMeshSquare Y T n ω)^2
          nlinarith only [sq_nonneg (uniformMeshSquare X T n ω-uniformMeshSquare Y T n ω)]
      _ = 2*(∫ ω, (uniformMeshSquare X T n ω)^2 ∂μ) +
          2*(∫ ω, (uniformMeshSquare Y T n ω)^2 ∂μ) := by
        rw [integral_add hXi hYi,integral_const_mul,integral_const_mul]
      _ ≤ _ := by push_cast; gcongr; exact hK n; exact hL n
  let E : ℝ≥0 := c₁*(2*B)+c₂*(2*A)
  have hRb (n : ℕ) : ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ (E:ℝ)*Q n ω := by
    filter_upwards [hXb,hYb] with ω hx hy
    apply hError
    · intro j _
      have h := (norm_sub_le (X (uniformItoTime T n (j+1)) ω) (X (uniformItoTime T n j) ω)).trans
        (add_le_add (hx _) (hx _))
      change ‖uniformMeshIncrement X T n j ω‖ ≤ _ at h
      rw [Real.norm_eq_abs] at h
      dsimp [E]
      nlinarith only [mul_le_mul_of_nonneg_left h c₂.coe_nonneg,
        mul_nonneg c₁.coe_nonneg B.coe_nonneg]
    · intro j _
      have h := (norm_sub_le (Y (uniformItoTime T n (j+1)) ω) (Y (uniformItoTime T n j) ω)).trans
        (add_le_add (hy _) (hy _))
      change ‖uniformMeshIncrement Y T n j ω‖ ≤ _ at h
      rw [Real.norm_eq_abs] at h
      dsimp [E]
      nlinarith only [mul_le_mul_of_nonneg_left h c₁.coe_nonneg,
        mul_nonneg c₂.coe_nonneg A.coe_nonneg]
  have hRc : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ‖R n ω‖ ≤ ε*Q n ω := by
    filter_upwards [hXc,hYc] with ω hx hy ε hε
    let δ := ε/(1+(c₁:ℝ)+(c₂:ℝ))
    have hd : 0 < δ := by unfold δ; positivity
    have hδeq : δ = ε/(1+(c₁:ℝ)+(c₂:ℝ)) := rfl
    filter_upwards [uniformPathIncrements_eventually_small X T ω hx δ hd,
      uniformPathIncrements_eventually_small Y T ω hy δ hd] with n hnX hnY
    apply hError
    · intro j hj
      have hh := (hnX j hj).le
      rw [dist_comm,Real.dist_eq] at hh
      apply (mul_le_mul_of_nonneg_left hh c₂.coe_nonneg).trans
      have hp : 0 < 1+(c₁:ℝ)+(c₂:ℝ) := by positivity
      rw [hδeq,← mul_div_assoc,div_le_iff₀ hp]
      rw [mul_comm (c₂:ℝ) ε]
      exact mul_le_mul_of_nonneg_left (by linarith only [c₁.coe_nonneg]) hε.le
    · intro j hj
      have hh := (hnY j hj).le
      rw [dist_comm,Real.dist_eq] at hh
      apply (mul_le_mul_of_nonneg_left hh c₁.coe_nonneg).trans
      have hp : 0 < 1+(c₁:ℝ)+(c₂:ℝ) := by positivity
      rw [hδeq,← mul_div_assoc,div_le_iff₀ hp]
      rw [mul_comm (c₁:ℝ) ε]
      exact mul_le_mul_of_nonneg_left (by linarith only [c₂.coe_nonneg]) hε.le
  have hLim := integral_norm_tendsto_zero_of_mesh_remainder hR hQ hQ₀ E (2*K+2*L) hRb hQb hRc
  have hDom (n : ℕ) : ‖∫ ω in U, R n ω ∂μ‖ ≤ ∫ ω, ‖R n ω‖ ∂μ := by
    have hRi : Integrable (fun ω => ‖R n ω‖) μ := by
      apply Integrable.mono' (((hQ n).integrable (by norm_num)).const_mul (E:ℝ)) (hR n).norm
      filter_upwards [hRb n] with ω hb
      simpa only [norm_norm] using hb
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hRi (ae_of_all _ fun _ => norm_nonneg _))
  exact squeeze_zero_norm hDom hLim

#print axioms setIntegral_uniformMixedTransform_tendsto_zero

end ExactSolIPS
