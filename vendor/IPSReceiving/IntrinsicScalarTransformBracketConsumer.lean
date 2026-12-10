import IntrinsicScalarStoppedConsumer
import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! The true compact-test martingale has the exact transformed bracket,
derived from the squared test and the checked finite-variation product rule. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

theorem deriv_square_test (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (fun z => f z * f z) x = 2*f x*deriv f x := by
  have hd : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) |>.differentiableAt
  change deriv (f * f) x = _
  rw [deriv_mul hd hd]
  ring

theorem iteratedDeriv_two_square_test (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (fun z => f z * f z) x =
      2*(deriv f x)^2 + 2*f x*iteratedDeriv 2 f x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) (by norm_num at *; exact hf)
  have hd : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
  have hg : (deriv fun z => f z * f z) = fun z => 2 * f z * deriv f z :=
    funext (deriv_square_test f hf)
  have hd2 : HasDerivAt (fun z => (2:ℝ)*f z) (2*deriv f x) x :=
    hdf.differentiableAt.hasDerivAt.const_mul 2
  have hv := (hd2.mul (hd.differentiableAt (x := x)).hasDerivAt).deriv
  have he (k : ℝ → ℝ) : iteratedDeriv 2 k = deriv (deriv k) := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [he,he,hg]
  change deriv ((fun z => (2:ℝ)*f z)*deriv f) x = _
  rw [hv]
  ring

/-- For a compactly supported C² transform the stopped true residual has
the transformed variance rate `(f')² q`, using no Brownian hypothesis. -/
theorem boundedIntrinsicTest_martingale_bracket
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hqm : Measurable (uncurry q)) (hbm : Measurable (uncurry b))
    (C Dr : ℝ≥0)
    (hqb : ∀ t ω, 0 ≤ q t ω ∧ q t ω ≤ (C:ℝ))
    (hbb : ∀ t ω, ‖b t ω‖ ≤ (Dr:ℝ))
    (T : ℝ≥0) (hCap : ∀ t, T < t → ∀ ω, q t ω = 0 ∧ b t ω = 0)
    (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω => M t ω * M t ω - vandermondeTimePrimitive q t ω) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (fun t => X t ω))
    (B Bx : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω + (vandermondeTimePrimitive b t ω + M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfS : HasCompactSupport f) :
    let β := fun t ω => deriv f (X t ω) * b t ω +
      (1/2 : ℝ) * iteratedDeriv 2 f (X t ω) * q t ω
    let γ := fun t ω => (deriv f (X t ω))^2 * q t ω
    let U := fun t ω => f (X t ω) - f (X 0 ω) - vandermondeTimePrimitive β t ω
    Martingale U F μ ∧
      Martingale (fun t ω => U t ω*U t ω - vandermondeTimePrimitive γ t ω) F μ := by
  intro β γ U
  let g (z : ℝ) := f z * f z
  have hgS : HasCompactSupport g := hfS.mul_right
  have hg : ContDiff ℝ 2 g := hf.mul hf
  have hjet (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (hkS : HasCompactSupport k) :
      ∃ D E : ℝ≥0, (∀ z, ‖deriv k z‖ ≤ (D:ℝ)) ∧
        ∀ z, ‖iteratedDeriv 2 k z‖ ≤ (E:ℝ) := by
    have hd : Continuous (deriv k) := by
      simpa only [iteratedDeriv_one] using hk.continuous_iteratedDeriv 1 (by norm_num)
    obtain ⟨D,hD⟩ := continuous_compactSupport_real_bound (deriv k) hd hkS.deriv
    have h₂s : HasCompactSupport (iteratedDeriv 2 k) := by
      rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
      exact hkS.deriv.deriv
    obtain ⟨E,hE⟩ := continuous_compactSupport_real_bound (iteratedDeriv 2 k)
      (hk.continuous_iteratedDeriv' 2) h₂s
    exact ⟨D,E,hD,hE⟩
  obtain ⟨D,E,hD,hE⟩ := hjet f hf hfS
  obtain ⟨D',E',hD',hE'⟩ := hjet g hg hgS
  obtain ⟨K,hK⟩ := continuous_compactSupport_real_bound f hf.continuous hfS
  have hU : Martingale U F μ := boundedIntrinsicDrift_martingale q b hqp hbp hqm hbm
    C Dr hqb hbb hM hComp hXa hXc B Bx hMb hXb hXJ f hf D E hD hE
  let Y (t : ℝ≥0) (ω : Ω) (_ : Fin 1) := f (X t ω)
  let d (_ : Fin 1) := β
  have hYa : StronglyAdapted F Y := fun t =>
    (continuous_pi (fun _ : Fin 1 => hf.continuous)).comp_stronglyMeasurable (hXa t)
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_pi fun i => hf.continuous.comp (hXc ω)
  have hβp : IsStronglyProgressive F β := integralGenerator_isStronglyProgressive hXa hXc hqp hbp f hf
  have hXm : Measurable (uncurry X) := measurable_uncurry_of_continuous_of_measurable hXc
    (fun t => ((hXa t).mono (F.le t)).measurable)
  have hCont₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hβm : Measurable (uncurry β) :=
    ((hCont₁.measurable.comp hXm).mul hbm).add
      ((measurable_const.mul ((hf.continuous_iteratedDeriv' 2).measurable.comp hXm)).mul hqm)
  have hγm : Measurable (uncurry γ) := ((hCont₁.measurable.comp hXm).pow_const 2).mul hqm
  let J : ℝ := (D:ℝ)*(Dr:ℝ)+(1/2 : ℝ)*(E:ℝ)*(C:ℝ)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hβB (t : ℝ≥0) (ω : Ω) : ‖β t ω‖ ≤ J := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_div,norm_one,Real.norm_ofNat]
    exact add_le_add
      (mul_le_mul (hD _) (hbb _ _) (norm_nonneg _) D.coe_nonneg)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hE _) (by norm_num))
        (by simpa only [Real.norm_of_nonneg (hqb t ω).1] using (hqb t ω).2)
        (norm_nonneg _) (by positivity))
  have hγB (t : ℝ≥0) (ω : Ω) : ‖γ t ω‖ ≤ (D:ℝ)^2*(C:ℝ) := by
    unfold γ
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (hqb t ω).1]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hD _) 2) (hqb t ω).2
      (hqb t ω).1 (sq_nonneg _)
  have hβ0 (t : ℝ≥0) (ht : T < t) (ω : Ω) : β t ω = 0 := by
    simp only [β,(hCap t ht ω).1,(hCap t ht ω).2,mul_zero,add_zero]
  have hUB (t : ℝ≥0) (ω : Ω) : ‖U t ω‖ ≤ 2*(K:ℝ)+J*(T:ℝ) := by
    have hCapInt : vandermondeTimePrimitive β t ω = vandermondeTimePrimitive β (min t T) ω := by
      by_cases ht : t ≤ T
      · rw [min_eq_left ht]
      rw [min_eq_right (le_of_not_ge ht)]
      have ht' : (T : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (le_of_not_ge ht)
      unfold vandermondeTimePrimitive
      rw [intervalIntegral.integral_of_le t.coe_nonneg,intervalIntegral.integral_of_le T.coe_nonneg]
      have he : (fun r : ℝ => β r.toNNReal ω) =
          (Iic (T : ℝ)).indicator (fun r : ℝ => β r.toNNReal ω) := by
        funext r
        by_cases h : r ∈ Iic (T:ℝ)
        · exact (indicator_of_mem h (fun r : ℝ => β r.toNNReal ω)).symm
        · rw [indicator_of_notMem h (fun r : ℝ => β r.toNNReal ω)]
          exact hβ0 _ (lt_of_not_ge (fun h' => h (Real.toNNReal_le_iff_le_coe.mp h'))) _
      calc
        _ = ∫ r in Ioc (0:ℝ) (t:ℝ), (Iic (T:ℝ)).indicator (fun r => β r.toNNReal ω) r :=
          setIntegral_congr_fun measurableSet_Ioc (fun r _ => congrFun he r)
        _ = _ := by rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right ht']
    have hJBound : ‖vandermondeTimePrimitive β (min t T) ω‖ ≤ J*(T:ℝ) := by
      have hu : 0 ≤ ((min t T : ℝ≥0):ℝ) := (min t T).coe_nonneg
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ))
        (b := ((min t T : ℝ≥0):ℝ)) (C := J) (f := fun r => β r.toNNReal ω)
        (fun r _ => hβB r.toNNReal ω)
      rw [sub_zero,abs_of_nonneg hu] at h
      exact h.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) hJ)
    unfold U
    rw [hCapInt,two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (hK _) (hK _))) hJBound)
  have hG := boundedIntrinsicDrift_martingale q b hqp hbp hqm hbm
    C Dr hqb hbb hM hComp hXa hXc B Bx hMb hXb hXJ g hg D' E' hD' hE'
  have hQ : Martingale (fun t ω => Y t ω 0*Y t ω 0 - Y 0 ω 0*Y 0 ω 0 -
      vandermondeTimePrimitive (fun r ξ => d 0 r ξ*Y r ξ 0 + Y r ξ 0*d 0 r ξ + γ r ξ)
        t ω) F μ := by
    have he : (fun r ξ => d 0 r ξ*Y r ξ 0 + Y r ξ 0*d 0 r ξ + γ r ξ) =
      fun r ξ => deriv g (X r ξ)*b r ξ + (1/2 : ℝ)*iteratedDeriv 2 g (X r ξ)*q r ξ := by
      funext r ξ
      unfold d Y β γ g
      rw [deriv_square_test f hf,iteratedDeriv_two_square_test f hf]
      ring
    rw [he]
    exact hG
  refine ⟨hU,?_⟩
  exact vandermonde_martingale_compensated_product_of_dynkin μ Y hYa hYc d
    (fun _ => hβp) (fun _ => hβm) 0 0 γ hγm hJ (fun _ _ _ => hK _)
    (fun _ => hβB) hγB (fun _ => hUB) (fun _ => hU) hQ

#print axioms boundedIntrinsicTest_martingale_bracket

end ExactSolIPS
