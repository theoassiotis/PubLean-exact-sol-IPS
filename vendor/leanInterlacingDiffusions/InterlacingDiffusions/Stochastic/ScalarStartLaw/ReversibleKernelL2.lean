module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests
import Mathlib.Tactic

/-! The contractive self-adjoint operator on complex L² of a reversible subprobability kernel. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [SFinite ν]
  (κ : Kernel S S) [IsFiniteKernel κ]
  (hκ : ∀ x, κ x univ ≤ 1)
  (hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ)

include hκ hrev in
theorem integrable_sqNorm_snd (f : S → ℂ) (hf : Measurable f) (h2 : MemLp f 2 ν) :
    Integrable (fun a : S × S => ‖f a.2‖ ^ 2) (ν ⊗ₘ κ) := by
  let p (x : S) := ‖f x‖^2
  have hp : Measurable p := hf.norm.pow_const 2
  have hpi : Integrable p ν := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp h2
  have hA : Integrable (p ∘ Prod.fst) (ν ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff (hp.comp measurable_fst).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => by change Integrable (fun _ => p x) (κ x); exact integrable_const _), ?_⟩
    refine hpi.norm.mono'
      ((hp.comp measurable_fst).norm.stronglyMeasurable.integral_kernel_prod_right).aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => norm_integral_subprobability_le (κ x) (hκ x) (norm_nonneg _)
      (fun _ => (norm_norm _).le))
  have hB : Integrable ((p ∘ Prod.fst) ∘ Prod.swap) (ν ⊗ₘ κ) := by
    apply (integrable_map_measure (hp.comp measurable_fst).aestronglyMeasurable
      measurable_swap.aemeasurable).mp
    rw [hrev]
    exact hA
  exact hB

include hκ hrev in
theorem integrable_ae_kernel_of_memLp (f : S → ℂ) (hf : Measurable f) (h2 : MemLp f 2 ν) :
    ∀ᵐ x ∂ν, Integrable f (κ x) := by
  have hB := integrable_sqNorm_snd ν κ hκ hrev f hf h2
  have hF := (Measure.integrable_compProd_iff hB.aestronglyMeasurable).mp hB
  filter_upwards [hF.1] with x hx
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hx).integrable (by norm_num)

private theorem sq_integral_le_integral_sq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (hm : μ univ ≤ 1) (g : A → ℝ)
    (hi : Integrable g μ) (hi2 : Integrable (fun x => (g x)^2) μ) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, (g x)^2 ∂μ := by
  let a := ∫ x, g x ∂μ
  have ha : (0 : ℝ) ≤ ∫ x, (g x-a)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [sub_sq] at ha
  have hCross : Integrable (fun x => 2*g x*a) μ := (hi.const_mul 2).mul_const a
  have hPlus : (∫ x, (g x)^2-2*g x*a+a^2 ∂μ) =
      (∫ x, (g x)^2 - 2*g x*a ∂μ) + ∫ _x, a^2 ∂μ :=
    integral_add (hi2.sub hCross) (integrable_const (a^2))
  have hMinus : (∫ x, (g x)^2 - 2*g x*a ∂μ) =
      (∫ x, (g x)^2 ∂μ) - ∫ x, 2*g x*a ∂μ := integral_sub hi2 hCross
  rw [hPlus,hMinus,integral_const,smul_eq_mul] at ha
  have he : (∫ x, 2*g x*a ∂μ) = 2*a^2 := by
    simp_rw [mul_right_comm (2 : ℝ) _ a, integral_const_mul]
    change (2*a)*a = 2*a^2
    ring
  rw [he] at ha
  have hMass : μ.real univ ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hBound : μ.real univ * a^2 ≤ a^2 := mul_le_of_le_one_left (sq_nonneg a) hMass
  change a^2 ≤ _
  linarith only [ha,hBound]

include hκ hrev in
theorem kernel_memLp_two (f : S → ℂ) (hf : Measurable f) (h2 : MemLp f 2 ν) :
    MemLp (fun x => ∫ y, f y ∂κ x) 2 ν ∧
    (∫ x, ‖∫ y, f y ∂κ x‖^2 ∂ν) ≤ ∫ x, ‖f x‖^2 ∂ν := by
  have hs : StronglyMeasurable (fun x => ∫ y, f y ∂κ x) := hf.stronglyMeasurable.integral_kernel
  have hB := integrable_sqNorm_snd ν κ hκ hrev f hf h2
  have hF := (Measure.integrable_compProd_iff hB.aestronglyMeasurable).mp hB
  have hn : ∀ᵐ x ∂ν, ‖∫ y, f y ∂κ x‖^2 ≤ ∫ y, ‖f y‖^2 ∂κ x := by
    filter_upwards [hF.1,integrable_ae_kernel_of_memLp ν κ hκ hrev f hf h2] with x hx hi
    have hn0 : (0 : ℝ) ≤ ∫ y, ‖f y‖ ∂κ x := integral_nonneg (fun _ => norm_nonneg _)
    have h0 : ‖∫ y, f y ∂κ x‖^2 ≤ (∫ y, ‖f y‖ ∂κ x)^2 := by
      rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),abs_of_nonneg hn0]
      exact norm_integral_le_integral_norm _
    exact h0.trans (sq_integral_le_integral_sq (κ x) (hκ x) (fun y => ‖f y‖) hi.norm hx)
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp h2
  obtain ⟨hInt,hCon⟩ := reversibleKernel_nonnegative_integral_integrable ν κ hκ hrev (fun y => ‖f y‖^2)
    (hf.norm.pow_const 2) hsq (fun _ => sq_nonneg _)
  have hComp : Integrable (fun x => ‖∫ y, f y ∂κ x‖^2) ν := by
    apply hInt.mono' (hs.measurable.norm.pow_const 2).aestronglyMeasurable
    exact hn.mono (fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  exact ⟨(memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr hComp,
    (integral_mono_ae hComp hInt hn).trans hCon⟩


include hrev in
theorem ae_kernel_action_congr {f g : S → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[ν] g) :
    (fun x => ∫ y, f y ∂κ x) =ᵐ[ν] fun x => ∫ y, g y ∂κ x := by
  have hF := Measure.ae_eq_compProd_of_ae_eq_fst κ hf hg h
  have hM : ∀ᵐ z ∂Measure.map Prod.swap (ν ⊗ₘ κ), f z.1 = g z.1 := hrev.symm ▸ hF
  have hS : ∀ᵐ z ∂(ν ⊗ₘ κ), f z.2 = g z.2 :=
    (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_fst))).mp hM
  exact (Measure.ae_ae_of_ae_compProd hS).mono fun _ h => integral_congr_ae h

def kernelL2Op (f : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (kernel_memLp_two ν κ hκ hrev f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.toLp
    (fun x => ∫ y, f y ∂κ x)

theorem kernelL2Op_ae (f : Lp ℂ 2 ν) :
    kernelL2Op ν κ hκ hrev f =ᵐ[ν] fun x => ∫ y, f y ∂κ x :=
  MemLp.coeFn_toLp _

def kernelL2Linear : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun := kernelL2Op ν κ hκ hrev
  map_add' f g := by
    apply Lp.ext
    have h := ae_kernel_action_congr ν κ hrev (Lp.stronglyMeasurable (f+g)).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_add f g)
    filter_upwards [kernelL2Op_ae ν κ hκ hrev (f+g),kernelL2Op_ae ν κ hκ hrev f,
      kernelL2Op_ae ν κ hκ hrev g,Lp.coeFn_add (kernelL2Op ν κ hκ hrev f) (kernelL2Op ν κ hκ hrev g),
      h,integrable_ae_kernel_of_memLp ν κ hκ hrev f (Lp.stronglyMeasurable f).measurable (Lp.memLp f),
      integrable_ae_kernel_of_memLp ν κ hκ hrev g (Lp.stronglyMeasurable g).measurable (Lp.memLp g)]
      with x hL hf hg hR he hif hig
    rw [hL,he,hR]
    simp only [Pi.add_apply,hf,hg,integral_add hif hig]
  map_smul' c f := by
    apply Lp.ext
    have h := ae_kernel_action_congr ν κ hrev (Lp.stronglyMeasurable (c • f)).measurable
      ((Lp.stronglyMeasurable f).measurable.const_smul c) (Lp.coeFn_smul c f)
    filter_upwards [kernelL2Op_ae ν κ hκ hrev (c • f),kernelL2Op_ae ν κ hκ hrev f,
      Lp.coeFn_smul c (kernelL2Op ν κ hκ hrev f),h] with x hL hf hR he
    simp only [RingHom.id_apply]
    rw [hL,he,hR]
    simp only [Pi.smul_apply,hf,integral_smul]

omit [SFinite ν] in
theorem norm_sq_Lp_two_eq (f : Lp ℂ 2 ν) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  have h : (fun x : S => ((‖f x‖ : ℝ) : ℂ)^2) = fun x => ((‖f x‖^2 : ℝ) : ℂ) := by
    funext x
    norm_cast
  change (∫ x, ((‖f x‖ : ℝ) : ℂ)^2 ∂ν).re = _
  rw [h,integral_complex_ofReal]
  rfl

theorem kernelL2Op_norm_le (f : Lp ℂ 2 ν) : ‖kernelL2Op ν κ hκ hrev f‖ ≤ ‖f‖ := by
  have hc := (kernel_memLp_two ν κ hκ hrev f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2
  have h := kernelL2Op_ae ν κ hκ hrev f
  have hei : (∫ x, ‖kernelL2Op ν κ hκ hrev f x‖^2 ∂ν) =
      ∫ x, ‖∫ y, f y ∂κ x‖^2 ∂ν :=
    integral_congr_ae (h.mono (fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e))
  have hh : ‖kernelL2Op ν κ hκ hrev f‖^2 ≤ ‖f‖^2 := by
    rw [norm_sq_Lp_two_eq,norm_sq_Lp_two_eq,hei]
    exact hc
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hh

def kernelL2Operator : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (kernelL2Linear ν κ hκ hrev).mkContinuous 1 (fun f => by
    change ‖kernelL2Op ν κ hκ hrev f‖ ≤ 1*‖f‖
    simpa only [one_mul] using kernelL2Op_norm_le ν κ hκ hrev f)

theorem kernelL2Operator_apply_ae (f : Lp ℂ 2 ν) :
    kernelL2Operator ν κ hκ hrev f =ᵐ[ν] fun x => ∫ y, f y ∂κ x :=
  kernelL2Op_ae ν κ hκ hrev f


theorem kernelL2Operator_opNorm_le :
    ‖kernelL2Operator ν κ hκ hrev‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖kernelL2Op ν κ hκ hrev f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using kernelL2Op_norm_le ν κ hκ hrev f

theorem kernelL2Operator_eq_id_of_ae_dirac
    (h : ∀ᵐ x ∂ν, κ x = Measure.dirac x) :
    kernelL2Operator ν κ hκ hrev = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelL2Operator_apply_ae ν κ hκ hrev f,h] with x hK hx
  rw [hx, integral_dirac' _ _ (Lp.stronglyMeasurable f)] at hK
  exact hK

theorem kernelL2Operator_comp
    (η θ : Kernel S S) [IsFiniteKernel η] [IsFiniteKernel θ]
    (hη : ∀ x, η x univ ≤ 1) (hθ : ∀ x, θ x univ ≤ 1)
    (hηrev : Measure.map Prod.swap (ν ⊗ₘ η) = ν ⊗ₘ η)
    (hθrev : Measure.map Prod.swap (ν ⊗ₘ θ) = ν ⊗ₘ θ)
    (h : θ = η ∘ₖ κ) :
    kernelL2Operator ν θ hθ hθrev =
      kernelL2Operator ν κ hκ hrev * kernelL2Operator ν η hη hηrev := by
  ext1 f
  apply Lp.ext
  let g := kernelL2Operator ν η hη hηrev f
  have hG : (fun y => g y) =ᵐ[ν] fun y => ∫ z, f z ∂η y :=
    kernelL2Operator_apply_ae ν η hη hηrev f
  have he := ae_kernel_action_congr ν κ hrev (Lp.stronglyMeasurable g).measurable
    (Lp.stronglyMeasurable f).integral_kernel.measurable hG
  have hi : ∀ᵐ x ∂ν, Integrable (fun y => f y) (θ x) :=
    integrable_ae_kernel_of_memLp ν θ hθ hθrev f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  change kernelL2Operator ν θ hθ hθrev f =ᵐ[ν] kernelL2Operator ν κ hκ hrev g
  filter_upwards [kernelL2Operator_apply_ae ν θ hθ hθrev f,
    kernelL2Operator_apply_ae ν κ hκ hrev g,he,hi] with x hL hR hE hx
  rw [hL,hR,hE]
  rw [h] at hx ⊢
  exact ProbabilityTheory.Kernel.integral_comp hx

theorem kernelL2Operator_isSelfAdjoint :
    IsSelfAdjoint (kernelL2Operator ν κ hκ hrev) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  let μ := ν ⊗ₘ κ
  let V (v : S × S) := inner ℂ (f v.1) (g v.2)
  have hg : Integrable (fun z : S × S => ‖g z.2‖^2) μ :=
    integrable_sqNorm_snd ν κ hκ hrev g (Lp.stronglyMeasurable g).measurable (Lp.memLp g)
  let h := fun z : S × S => ‖f z.2‖^2
  have hf' : Integrable h μ :=
    integrable_sqNorm_snd ν κ hκ hrev f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  have hf : Integrable (fun z : S × S => ‖f z.1‖^2) μ := by
    change Integrable (h ∘ Prod.swap) μ
    have he : Integrable h (Measure.map Prod.swap μ) := by rw [hrev]; exact hf'
    exact (integrable_map_measure
      (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm.pow_const 2).aestronglyMeasurable
      measurable_swap.aemeasurable).mp he
  have hm : Measurable V :=
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).inner
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)).measurable
  have hi : Integrable V μ := by
    refine (hf.add hg).mono' hm.aestronglyMeasurable (ae_of_all _ (fun v => ?_))
    have hh := norm_inner_le_norm (𝕜 := ℂ) (f v.1) (g v.2)
    change ‖V v‖ ≤ ‖f v.1‖^2+‖g v.2‖^2
    exact hh.trans (by nlinarith only [sq_nonneg (‖f v.1‖-‖g v.2‖)])
  have hSwap : Integrable (V ∘ Prod.swap) μ := by
    apply (integrable_map_measure hm.aestronglyMeasurable measurable_swap.aemeasurable).mp
    rw [hrev]
    exact hi
  have hEq : (∫ z, V z ∂μ) = ∫ z, (V ∘ Prod.swap) z ∂μ := by
    have he := integral_map (μ := μ) measurable_swap.aemeasurable hm.aestronglyMeasurable
    rw [hrev] at he
    exact he
  rw [Measure.integral_compProd hi, Measure.integral_compProd hSwap] at hEq
  rw [L2.inner_def,L2.inner_def]
  have hLeft : (∫ x, inner ℂ (kernelL2Operator ν κ hκ hrev f x) (g x) ∂ν) =
      ∫ x, ∫ y, (V ∘ Prod.swap) (x,y) ∂κ x ∂ν := by
    apply integral_congr_ae
    filter_upwards [kernelL2Operator_apply_ae ν κ hκ hrev f] with x hx
    change inner ℂ (kernelL2Operator ν κ hκ hrev f x) (g x) =
      ∫ y, inner ℂ (f y) (g x) ∂κ x
    rw [hx]
    simp only [RCLike.inner_apply, integral_const_mul, integral_conj]
  have hRight : (∫ x, inner ℂ (f x) (kernelL2Operator ν κ hκ hrev g x) ∂ν) =
      ∫ x, ∫ y, V (x,y) ∂κ x ∂ν := by
    apply integral_congr_ae
    filter_upwards [kernelL2Operator_apply_ae ν κ hκ hrev g] with x hx
    change inner ℂ (f x) (kernelL2Operator ν κ hκ hrev g x) =
      ∫ y, inner ℂ (f x) (g y) ∂κ x
    rw [hx]
    simp only [RCLike.inner_apply, integral_mul_const]
  exact hLeft.trans (hEq.symm.trans hRight.symm)


end InterlacingDiffusions.Stochastic.ScalarStartLaw
