module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedPoisson
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Reflecting the spatial variable gives the complementary compact mixed
Poisson problem. This lets both orientations use the same existing
left-reflecting ODE construction. -/

@[expose] public section
noncomputable section
open Set

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
theorem exists_compact_mixed_poisson_oriented {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) (reflectLower : Bool) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo A C) ∧
      (∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z) ∧
      deriv v (if reflectLower then l else u) = 0 ∧
      v (if reflectLower then u else l) = f (if reflectLower then u else l) / rate := by
  cases reflectLower
  · let J : Set ℝ := (fun x : ℝ => -x) ⁻¹' I
    let a' (x : ℝ) := a (-x)
    let b' (x : ℝ) := -b (-x)
    let f' (x : ℝ) := f (-x)
    have hMap : MapsTo (fun x : ℝ => -x) J I := fun _ h => h
    have hJ : OrdConnected J := by
      constructor
      intro x hx y hy z hz
      exact R.ordConnected.out hy hx ⟨neg_le_neg hz.2,neg_le_neg hz.1⟩
    let S : ScalarDiffusionRegularOn a' b' J := ⟨
      R.isOpen.preimage continuous_neg,hJ,R.diffusion.comp contDiff_neg.contDiffOn hMap,
      fun x hx => R.positive (-x) hx,(R.drift.comp continuous_neg.continuousOn hMap).neg⟩
    have hSeg : Icc (-C) (-A) ⊆ J := fun x hx => hseg
      ⟨by linarith [hx.2],by linarith [hx.1]⟩
    obtain ⟨w,hw,hEq,hD,hV⟩ := S.exists_compact_mixed_poisson
      (neg_lt_neg huC) (neg_lt_neg hlu) (neg_lt_neg hAl) hSeg hRate f'
      (hf.comp continuous_neg.continuousOn hMap)
    let v (z : ℝ) := w (-z)
    have hv : ContDiffOn ℝ 2 v (Ioo A C) :=
      hw.comp contDiff_neg.contDiffOn (fun _ hz => ⟨neg_lt_neg hz.2,neg_lt_neg hz.1⟩)
    have h₁ : deriv v = fun x => -deriv w (-x) := funext fun x => deriv_comp_neg w x
    have h₂ (x : ℝ) : deriv (deriv v) x = deriv (deriv w) (-x) := by
      rw [h₁]
      change deriv (-(fun y => deriv w (-y))) x = _
      rw [deriv.neg,deriv_comp_neg,neg_neg]
    refine ⟨v,hv,?_,?_,?_⟩
    · intro z hz
      have he := hEq (-z) ⟨neg_le_neg hz.2,neg_le_neg hz.1⟩
      rw [scalarDiffusionGenerator,h₂ z,h₁]
      simpa only [v,a',b',f',neg_neg,scalarDiffusionGenerator,neg_mul,mul_neg] using he
    · simp only [Bool.false_eq_true,ite_false,h₁,hD,neg_zero]
    · simpa only [Bool.false_eq_true,ite_false,v,f',neg_neg] using hV
  · exact R.exists_compact_mixed_poisson hAl hlu huC hseg hRate f hf

end InterlacingDiffusions.ScalarDiffusionRegularOn
