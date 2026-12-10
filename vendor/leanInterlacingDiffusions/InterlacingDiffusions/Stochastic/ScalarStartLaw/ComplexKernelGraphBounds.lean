module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RealKernelGraphBounds
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Locally bounded, locally Lipschitz evaluation of the actual complex
scalar action in the speed-L² initial data norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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

theorem integrable_realTimeKernel_of_bounded
    {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {g : ℝ → V} (hg : Measurable g) {C : ℝ} (hG : ∀ y, ‖g y‖ ≤ C)
    (t : ℝ≥0) (x : ℝ) : Integrable g (F.realTimeKernel R t x) := by
  let μ := F.realTimeKernel R t x
  let : IsFiniteMeasure μ := ⟨(F.realStartKernel_mass_le_one R (x,t)).trans_lt ENNReal.one_lt_top⟩
  exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hG)

include hNull hc hk in
theorem actual_scalar_complex_fixed_test_local_bounds
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I)
    :
    let ν := scalarSpeedMeasure a b I c k
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ t : ℝ≥0, 0 < t →
      ∀ (f : Lp ℂ 2 ν) (g : ℝ → ℂ),
      Measurable g → ∀ C : ℝ, (∀ y, ‖g y‖ ≤ C) →
      ((fun x => f x) =ᵐ[ν] g) →
      let M := U+V/(t : ℝ)
      let A (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R t x
      (∀ x ∈ Icc l r, ‖A x‖ ≤ M*‖f‖) ∧
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖A y-A x‖ ≤ M*‖f‖*‖y-x‖ := by
  let ν := scalarSpeedMeasure a b I c k
  obtain ⟨U,V,hU,hV,hAll⟩ := actual_scalar_fixed_test_local_bounds F R hNull hc hk hlp hpq hqr hJ
  refine ⟨U+U,V+V,by positivity,by positivity,fun t ht f g hg C hG hfg => ?_⟩
  let M := U+V/(t : ℝ)
  have hM : 0 ≤ M := add_nonneg hU (div_nonneg hV t.coe_nonneg)
  have hCoeff : M+M = U+U+(V+V)/(t : ℝ) := by dsimp [M]; ring
  let A (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R t x
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hG 0)
  have hI (x : ℝ) : Integrable g (F.realTimeKernel R t x) :=
    integrable_realTimeKernel_of_bounded F R hg hG t x
  have hReal (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, ‖T z‖ ≤ ‖z‖) :
      (∀ x ∈ Icc l r, ‖T (A x)‖ ≤ M*‖f‖) ∧
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖T (A y)-T (A x)‖ ≤ M*‖f‖*‖y-x‖ := by
    let U := Complex.ofRealCLM.comp T
    let u := U.compLp f
    let g₀ := T ∘ g
    have hU : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one fun z => by
      simpa only [U,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,one_mul] using hT z
    have hu : ‖u‖ ≤ ‖f‖ :=
      (U.norm_compLp_le f).trans (by simpa using mul_le_mul_of_nonneg_right hU (norm_nonneg f))
    have hRep : (fun x => u x) =ᵐ[ν] fun x => (g₀ x : ℂ) :=
      (U.coeFn_compLp' f).trans (hfg.mono fun x hx => congrArg U hx)
    have hG₀ (x : ℝ) : ‖g₀ x‖ ≤ C := (hT (g x)).trans (hG x)
    have hEq (x : ℝ) : T (A x) = ∫ y, g₀ y ∂F.realTimeKernel R t x :=
      (T.integral_comp_comm (hI x)).symm
    obtain ⟨hVal,hLip⟩ := hAll t ht u g₀ (T.continuous.measurable.comp hg) C hC hG₀ hRep
    simp_rw [hEq]
    exact ⟨fun x hx => (hVal x hx).trans (mul_le_mul_of_nonneg_left hu hM),
      fun x hx y hy => (hLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hM) (norm_nonneg _))⟩
  have hRe := hReal Complex.reCLM Complex.abs_re_le_norm
  have hIm := hReal Complex.imCLM Complex.abs_im_le_norm
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · calc
      ‖A x‖ ≤ ‖(A x).re‖ + ‖(A x).im‖ := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ M*‖f‖ + M*‖f‖ := add_le_add (hRe.1 x hx) (hIm.1 x hx)
      _ = (U+U+(V+V)/(t : ℝ))*‖f‖ := by rw [← hCoeff]; ring
  · calc
      ‖A y-A x‖ ≤ ‖(A y).re-(A x).re‖+‖(A y).im-(A x).im‖ := by
        simpa only [Complex.sub_re,Complex.sub_im,Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (A y-A x)
      _ ≤ M*‖f‖*‖y-x‖ + M*‖f‖*‖y-x‖ := add_le_add (hRe.2 x hx y hy) (hIm.2 x hx y hy)
      _ = (U+U+(V+V)/(t : ℝ))*‖f‖*‖y-x‖ := by rw [← hCoeff]; ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
