module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

/-! Every-start density identification for a reversible kernel with L² Riesz evaluations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section RieszEvaluation

variable {X : Type*} [MeasurableSpace X]
variable {ν μ : Measure X} [SigmaFinite ν] [IsFiniteMeasure μ]

/-- A vector that evaluates finite-measure Borel indicators against a finite
absolutely continuous measure is its real Radon–Nikodym derivative in L². -/
theorem rieszEvaluation_ae_eq_rnDeriv (hμ : μ ≪ ν) (q : Lp ℂ 2 ν)
    (hq : ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      inner ℂ q (indicatorConstLp 2 hA hνA (1 : ℂ)) = (μ.real A : ℂ)) :
    (fun z => q z) =ᵐ[ν] fun z => ((μ.rnDeriv ν z).toReal : ℂ) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A _ hνA
    exact integrableOn_Lp_of_measure_ne_top q (by norm_num) hνA.ne
  · intro A _ _
    exact (Complex.ofRealCLM.integrable_comp (μ.integrable_toReal_rnDeriv (ν := ν))).integrableOn
  · intro A hA hνA
    rw [integral_complex_ofReal, Measure.setIntegral_toReal_rnDeriv hμ A,
      ← L2.inner_indicatorConstLp_one hA hνA.ne, ← inner_conj_symm (𝕜 := ℂ),
      hq A hA hνA.ne]
    simp

/-- Evaluation on finite-measure indicators determines the measure and shows
that all L² representatives are integrable against it. -/
theorem rieszEvaluation_integral (hμ : μ ≪ ν) (q f : Lp ℂ 2 ν)
    (hq : ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      inner ℂ q (indicatorConstLp 2 hA hνA (1 : ℂ)) = (μ.real A : ℂ)) :
    Integrable (fun z => f z) μ ∧ inner ℂ q f = ∫ z, f z ∂μ := by
  have h := rieszEvaluation_ae_eq_rnDeriv hμ q hq
  have he : (fun z => inner ℂ (q z) (f z)) =ᵐ[ν]
      fun z => (μ.rnDeriv ν z).toReal • f z := by
    filter_upwards [h] with z hz
    rw [hz]
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  exact ⟨(integrable_rnDeriv_smul_iff hμ).mp ((L2.integrable_inner q f).congr he), by
    rw [L2.inner_def, integral_congr_ae he, integral_rnDeriv_smul hμ]⟩

/-- The real part of the Riesz pairing is the integral of one derivative
against the other finite row. -/
theorem rieszEvaluation_inner_re_eq_integral
    {η : Measure X} [IsFiniteMeasure η]
    (hμ : μ ≪ ν) (hη : η ≪ ν) (q r : Lp ℂ 2 ν)
    (hq : ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      inner ℂ q (indicatorConstLp 2 hA hνA (1 : ℂ)) = (μ.real A : ℂ))
    (hr : ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      inner ℂ r (indicatorConstLp 2 hA hνA (1 : ℂ)) = (η.real A : ℂ)) :
    Integrable (fun z => (μ.rnDeriv ν z).toReal) η ∧
      (inner ℂ q r).re = ∫ z, (μ.rnDeriv ν z).toReal ∂η := by
  have h := rieszEvaluation_integral hη r q hr
  have he : (fun z => q z) =ᵐ[η] fun z => ((μ.rnDeriv ν z).toReal : ℂ) :=
    hη.ae_le (rieszEvaluation_ae_eq_rnDeriv hμ q hq)
  have heRe : (fun z => (q z).re) =ᵐ[η] fun z => (μ.rnDeriv ν z).toReal :=
    he.mono fun z hz => by
      change q z = ((μ.rnDeriv ν z).toReal : ℂ) at hz
      change (q z).re = (μ.rnDeriv ν z).toReal
      rw [hz, Complex.ofReal_re]
  refine ⟨(Complex.reCLM.integrable_comp h.1).congr heRe, ?_⟩
  have hSym : (inner ℂ q r).re = (inner ℂ r q).re :=
    inner_re_symm (𝕜 := ℂ) q r
  rw [hSym, h.2]
  calc
    _ = ∫ z, (q z).re ∂η := (Complex.reCLM.integral_comp_comm h.1).symm
    _ = _ := integral_congr_ae heRe

end RieszEvaluation

section HalfTime

variable {X : Type*} [MeasurableSpace X]
variable (ν : Measure X) [SigmaFinite ν]
variable (κ : Kernel X X) [IsFiniteKernel κ]
variable (hκ : ∀ x, κ x univ ≤ 1)
variable (hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ)

private theorem integral_indicator_one_eq_measureReal {μ : Measure X}
    (A : Set X) (hA : MeasurableSet A) :
    (∫ z, A.indicator (fun _ => (1 : ℂ)) z ∂μ) = (μ.real A : ℂ) := by
  rw [integral_indicator hA, setIntegral_const, Complex.real_smul, mul_one]

/-- The pointwise candidate uses the actual half-time Riesz evaluations. -/
def halfTimeRieszDensity (q : X → Lp ℂ 2 ν) (x y : X) : ℝ :=
  (inner ℂ (q x) (q y)).re

omit [SigmaFinite ν] [IsFiniteKernel κ] in
theorem halfTimeRieszDensity_symm (q : X → Lp ℂ 2 ν) (x y : X) :
    halfTimeRieszDensity ν q x y = halfTimeRieszDensity ν q y x :=
  inner_re_symm (𝕜 := ℂ) (q x) (q y)

variable {I : Set X} (hI : ∀ᵐ x ∂ν, x ∈ I)
  (hAC : ∀ x, κ x ≪ ν) (q : X → Lp ℂ 2 ν)
  (hq : ∀ x ∈ I, ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
    inner ℂ (q x) (indicatorConstLp 2 hA hνA (1 : ℂ)) = ((κ x).real A : ℂ))

include hAC hq in
theorem halfTimeRieszDensity_nonneg {x y : X} (hx : x ∈ I) (hy : y ∈ I) :
    0 ≤ halfTimeRieszDensity ν q x y := by
  unfold halfTimeRieszDensity
  rw [(rieszEvaluation_inner_re_eq_integral (hAC x) (hAC y) (q x) (q y)
    (hq x hx) (hq y hy)).2]
  exact integral_nonneg fun _ => ENNReal.toReal_nonneg

include hAC hq in
theorem halfTimeRieszDensity_pos {x y : X} (hx : x ∈ I) (hy : y ∈ I)
    (hRx : ν ≪ κ x) (hY : κ y ≠ 0) :
    0 < halfTimeRieszDensity ν q x y := by
  obtain ⟨hi,he⟩ := rieszEvaluation_inner_re_eq_integral (hAC x) (hAC y) (q x) (q y)
    (hq x hx) (hq y hy)
  unfold halfTimeRieszDensity
  rw [he]
  apply (integral_pos_iff_support_of_nonneg (fun _ => ENNReal.toReal_nonneg) hi).2
  have hp : ∀ᵐ z ∂ν, 0 < ((κ x).rnDeriv ν z).toReal := by
    filter_upwards [Measure.rnDeriv_pos' hRx, Measure.rnDeriv_lt_top (κ x) ν] with z hz ht
    exact ENNReal.toReal_pos hz.ne' ht.ne
  have hp' : ∀ᵐ z ∂κ y, 0 < ((κ x).rnDeriv ν z).toReal := (hAC y).ae_le hp
  have hs : Function.support (fun z => ((κ x).rnDeriv ν z).toReal) =ᵐ[κ y] (univ : Set X) := by
    filter_upwards [hp'] with z hz
    simp [hz.ne']
  rw [measure_congr hs]
  exact bot_lt_iff_ne_bot.mpr (fun hz => hY (Measure.measure_univ_eq_zero.mp hz))

include hκ hrev hAC hq in
private theorem kernelL2Operator_rieszEvaluation_comp (x : X) (hx : x ∈ I) :
    ∀ (A : Set X) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      inner ℂ (kernelL2Operator ν κ hκ hrev (q x)) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
        (((κ ∘ₖ κ) x).real A : ℂ) := by
  let S := kernelL2Operator ν κ hκ hrev
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (kernelL2Operator_isSelfAdjoint ν κ hκ hrev)
  intro A hA hνA
  let f : Lp ℂ 2 ν := indicatorConstLp 2 hA hνA (1 : ℂ)
  let g : X → ℂ := A.indicator (fun _ => 1)
  have hg (z : X) : (∫ y, g y ∂κ z) = ((κ z).real A : ℂ) :=
    integral_indicator_one_eq_measureReal A hA
  have hfg : (fun y => f y) =ᵐ[ν] g := indicatorConstLp_coeFn
  have hS : (fun z => S f z) =ᵐ[ν] fun z => ∫ y, g y ∂κ z := by
    apply (kernelL2Operator_apply_ae ν κ hκ hrev f).trans
    exact ae_of_all _ fun z => integral_congr_ae ((hAC z).ae_le hfg)
  have hi : Integrable g ((κ ∘ₖ κ) x) :=
    (integrable_const (1 : ℂ)).indicator hA
  calc
    inner ℂ (S (q x)) f = inner ℂ (q x) (S f) := hSym _ _
    _ = ∫ z, S f z ∂κ x := (rieszEvaluation_integral (hAC x) (q x) (S f) (hq x hx)).2
    _ = ∫ z, (∫ y, g y ∂κ z) ∂κ x := integral_congr_ae ((hAC x).ae_le hS)
    _ = ∫ y, g y ∂(κ ∘ₖ κ) x := (Kernel.integral_comp hi).symm
    _ = (((κ ∘ₖ κ) x).real A : ℂ) := integral_indicator_one_eq_measureReal A hA

include hκ hrev hI hAC hq in
/-- At every live start, the actual composed row is the measure having
the half-time Riesz inner product as its density with respect to speed. -/
theorem kernel_comp_eq_withDensity_halfTimeRieszDensity (x : X) (hx : x ∈ I) :
    Integrable (halfTimeRieszDensity ν q x) ν ∧
      (κ ∘ₖ κ) x = ν.withDensity (fun y => ENNReal.ofReal (halfTimeRieszDensity ν q x y)) := by
  let S := kernelL2Operator ν κ hκ hrev
  let μ := (κ ∘ₖ κ) x
  have hμ : μ ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hνA
    change (κ ∘ₖ κ) x A = 0
    rw [Kernel.comp_apply' _ _ _ hA]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z => hAC z hνA)
  have hqμ := rieszEvaluation_ae_eq_rnDeriv hμ (S (q x))
    (kernelL2Operator_rieszEvaluation_comp ν κ hκ hrev hAC q hq x hx)
  have hf := kernelL2Operator_apply_ae ν κ hκ hrev (q x)
  have hD : halfTimeRieszDensity ν q x =ᵐ[ν] fun y => (μ.rnDeriv ν y).toReal := by
    filter_upwards [hI, hqμ, hf] with y hy h₁ h₂
    have hE := (rieszEvaluation_integral (hAC y) (q y) (q x) (hq y hy)).2
    have hF : inner ℂ (q y) (q x) = ((μ.rnDeriv ν y).toReal : ℂ) := hE.trans (h₂.symm.trans h₁)
    rw [halfTimeRieszDensity_symm, halfTimeRieszDensity, hF, Complex.ofReal_re]
  refine ⟨μ.integrable_toReal_rnDeriv.congr hD.symm, ?_⟩
  have hDen : (fun y => ENNReal.ofReal (halfTimeRieszDensity ν q x y)) =ᵐ[ν] μ.rnDeriv ν := by
    filter_upwards [hD, Measure.rnDeriv_lt_top μ ν] with y hy hTop
    simp only [hy, ENNReal.ofReal_toReal hTop.ne]
  calc
    μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq _ _ hμ).symm
    _ = _ := withDensity_congr_ae hDen.symm

end HalfTime

end InterlacingDiffusions.Stochastic.ScalarStartLaw
