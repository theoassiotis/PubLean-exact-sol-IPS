module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2Generator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelWeakElliptic
import Mathlib.Tactic

/-! Classical interior backward regularity of the actual positive-time
scalar action, including arbitrary speed-L² terminal classes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem realPart_inner_L2_of_real_first
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : Lp ℂ 2 μ)
    (u v : X → ℝ) (hU : (fun x => f x) =ᵐ[μ] fun x => (u x : ℂ))
    (hV : (fun x => (g x).re) =ᵐ[μ] v) :
    (inner ℂ f g).re = ∫ x, u x*v x ∂μ := by
  rw [L2.inner_def]
  have hInt := L2.integrable_inner (𝕜 := ℂ) f g
  change (∫ x, inner ℂ (f x) (g x) ∂μ).re = _
  rw [show (∫ x, inner ℂ (f x) (g x) ∂μ).re =
      ∫ x, (inner ℂ (f x) (g x)).re ∂μ from (integral_re hInt).symm]
  apply integral_congr_ae
  filter_upwards [hU,hV] with x hx hy
  change f x = (u x : ℂ) at hx
  change (g x).re = v x at hy
  rw [hx, RCLike.inner_apply']
  change (star (u x : ℂ)*g x).re = _
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hy]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))
local notation "A" => actualKernelL2Action F R hNull hc hk

theorem actualKernelL2Action_weak_backward (f : H) {t : ℝ} (ht : 0 < t)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I) :
    (∫ x, (A t x f).re * scalarDiffusionGenerator a b j x ∂ν) =
      ∫ x, (deriv (fun r => A r x f) t).re * j x ∂ν := by
  obtain ⟨J,L,hJ,hL,hOp⟩ := exists_actualLifetimeL2Operator_weak_generator F R
    (fun N _ hN => hNull N hN) hc hk j hj hK hKI
  have h := congrArg Complex.re (hOp f t ht)
  have hU := (actualKernelL2Action_ae F R hNull hc hk ht f).symm.mono
    (fun _ => congrArg Complex.re)
  have hV := (actualKernelL2Action_time_deriv_ae F R hNull hc hk ht f).symm.mono
    (fun _ => congrArg Complex.re)
  rw [realPart_inner_L2_of_real_first J ((deriv T t) f) _ _ hJ hV,
    realPart_inner_L2_of_real_first L (T t f) _ _ hL hU] at h
  simpa only [mul_comm] using h.symm

theorem actualKernelL2Action_backward (f : H) {t : ℝ} (ht : 0 < t) :
    let u (x : ℝ) := (A t x f).re
    let w (x : ℝ) := (deriv (fun r => A r x f) t).re
    ContDiffOn ℝ 2 u I ∧ EqOn (scalarDiffusionGenerator a b u) w I := by
  apply contDiffOn_of_weak_scalarGenerator R hc hk
    (Complex.continuous_re.comp_continuousOn (actualKernelL2Action_continuousOn F R hNull hc hk ht f))
    (Complex.continuous_re.comp_continuousOn (actualKernelL2Action_time_deriv_continuousOn F R hNull hc hk ht f))
  intro j hj hK hKI
  exact actualKernelL2Action_weak_backward F R hNull hc hk f ht j hj hK hKI

end InterlacingDiffusions.Stochastic.ScalarStartLaw
