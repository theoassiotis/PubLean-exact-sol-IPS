module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRiesz
import Mathlib.Tactic

/-! Uniform small-time norm and spatial increment bounds for actual
Riesz rows on an interior compact interval. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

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

theorem actualKernelL2Riesz_local_inv_time_bounds
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x : I, x.val ∈ Icc l r →
        ‖actualKernelL2Riesz F R hNull hc hk t x‖ ≤ C/(t : ℝ)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x y : I, x.val ∈ Icc l r → y.val ∈ Icc l r →
        ‖actualKernelL2Riesz F R hNull hc hk t y - actualKernelL2Riesz F R hNull hc hk t x‖ ≤
          (C/(t : ℝ))*‖y.val-x.val‖ := by
  obtain ⟨C,D,hC,hD,hAll⟩ := actualKernelL2Evaluation_local_envelope F R hNull hc hk hlp hpq hqr hJ
  have hLe (t : ℝ≥0) (ht : 0 < t) (h₁ : t ≤ 1) :
      C+D/(t : ℝ) ≤ (C+D)/(t : ℝ) := by
    have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have h₁R : (t : ℝ) ≤ 1 := by exact_mod_cast h₁
    have hCt : C*(t : ℝ) ≤ C := mul_le_of_le_one_right hC h₁R
    apply (le_div_iff₀ htR).mpr
    rw [add_mul,div_mul_cancel₀ _ htR.ne']
    exact add_le_add hCt le_rfl
  refine ⟨C+D,add_nonneg hC hD,fun t ht h₁ x hx => ?_,
    fun t ht h₁ x y hx hy => ?_⟩
  · rw [actualKernelL2Riesz,dite_eq_left ht,LinearIsometryEquiv.norm_map]
    exact ((hAll t ht).1 x hx).trans (hLe t ht h₁)
  · simp only [actualKernelL2Riesz,dite_eq_left ht,← map_sub,LinearIsometryEquiv.norm_map]
    exact ((hAll t ht).2 x y hx hy).trans
      (mul_le_mul_of_nonneg_right (hLe t ht h₁) (norm_nonneg _))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
