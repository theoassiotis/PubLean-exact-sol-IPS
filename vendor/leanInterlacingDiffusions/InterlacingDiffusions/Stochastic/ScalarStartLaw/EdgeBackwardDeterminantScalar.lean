module

public import InterlacingDiffusions.Analysis.EdgeBackwardDeterminantParametric
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelJointElliptic
import Mathlib.Tactic

/-! Continuous, parametrized scalar backward equations give the
parametrized jets used in the edge determinant. -/

@[expose] public section
noncomputable section

open Set Function
open scoped ContDiff

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 1100000 in
/-- Joint continuity of the value and its time derivative yields joint
continuity of all spatial jets for the classical scalar equation. The
terminal variable is only a parameter. -/
theorem exists_scalarBackwardParametricJets
    {Y : Type*} [PseudoMetricSpace Y] {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {anchor scale : ℝ}
    (hanchor : anchor ∈ I) (hscale : 0 < scale) {U W : Y → ℝ → ℝ → ℝ}
    (hU : ContinuousOn (fun z : (ℝ × ℝ) × Y => U z.2 z.1.1 z.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ))
    (hW : ContinuousOn (fun z : (ℝ × ℝ) × Y => W z.2 z.1.1 z.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ))
    (hTime : ∀ y t, 0 < t → ∀ x ∈ I, HasDerivAt (fun r => U y r x) (W y t x) t)
    (hC2 : ∀ y t, 0 < t → ContDiffOn ℝ 2 (U y t) I)
    (hGen : ∀ y t, 0 < t → EqOn (scalarDiffusionGenerator a b (U y t)) (W y t) I) :
    ∃ J : Analysis.ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I) U,
      ∀ y t, 0 < t → ∀ x ∈ I,
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 +
          b x * (J.jets y).space t x 1 := by
  let D : Set (ℝ × Y) := Ioi (0 : ℝ) ×ˢ univ
  let u (z : ℝ × Y) (x : ℝ) := U z.2 z.1 x
  let w (z : ℝ × Y) (x : ℝ) := W z.2 z.1 x
  let e (z : (ℝ × Y) × ℝ) : (ℝ × ℝ) × Y := ((z.1.1,z.2),z.1.2)
  have he : Continuous e := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hem : MapsTo e (D ×ˢ I) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set Y)) :=
    fun _ h => ⟨⟨h.1.1,h.2⟩,mem_univ _⟩
  obtain ⟨hX,hXX⟩ := continuousOn_spatial_derivatives_of_scalarGenerator_parameter R hanchor hscale
    (U := u) (W := w) (hU.comp he.continuousOn hem) (hW.comp he.continuousOn hem)
    (fun z hz => hC2 z.2 z.1 hz.1) (fun z hz => hGen z.2 z.1 hz.1)
  let e' (z : (ℝ × ℝ) × Y) : (ℝ × Y) × ℝ := ((z.1.1,z.2),z.1.2)
  have he' : Continuous e' := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hem' : MapsTo e' ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set Y)) (D ×ˢ I) :=
    fun _ h => ⟨⟨h.1.1,mem_univ _⟩,h.1.2⟩
  have hU₁ := hX.comp he'.continuousOn hem'
  have hU₂ := hXX.comp he'.continuousOn hem'
  have hFixed (y : Y) : ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I) (U y),
      J.time = W y ∧ ∀ t > 0, ∀ x ∈ I,
        J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
    let e'' (q : ℝ × ℝ) : (ℝ × ℝ) × Y := (q,y)
    have he'' : Continuous e'' := continuous_id.prodMk continuous_const
    have hm : MapsTo e'' (Ioi (0 : ℝ) ×ˢ I) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set Y)) :=
      fun _ h => ⟨h,mem_univ y⟩
    exact exists_scalar_backward_jets_of_scalarGenerator R hanchor hscale
      (hU.comp he''.continuousOn hm) (hW.comp he''.continuousOn hm)
      (hTime y) (hC2 y) (hGen y)
  choose J hT hP using hFixed
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) := ContinuousLinearMap.toSpanSingletonCLE
  have hSpace (y : Y) (t x : ℝ) (ht : 0 < t) (hx : x ∈ I) :
      (J y).space t x = L (deriv (U y t) x) := by
    have h : HasFDerivAt (U y t) (L (deriv (U y t) x)) x :=
      (((hC2 y t ht).contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt
        (by norm_num)).hasDerivAt.hasFDerivAt
    exact ((J y).hasFDerivAt_space t x ⟨ht,hx⟩).unique h
  have hHess (y : Y) (t x : ℝ) (ht : 0 < t) (hx : x ∈ I) :
      (J y).hessian t x = LL (L (deriv (deriv (U y t)) x)) := by
    have h : ContDiffAt ℝ 1 (deriv (U y t)) x :=
      ((hC2 y t ht).contDiffAt (R.isOpen.mem_nhds hx)).derivWithin (by norm_num)
    have hd : HasFDerivAt (fun z => L (deriv (U y t) z))
        (LL (L (deriv (deriv (U y t)) x))) x :=
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
        (h.differentiableAt one_ne_zero).hasDerivAt).hasFDerivAt
    apply ((J y).hasFDerivAt_hessian t x ⟨ht,hx⟩).unique
    apply hd.congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with z hz
    exact hSpace y t z ht hz
  refine ⟨⟨J,hU,?_,?_,?_⟩,hP⟩
  · apply hW.congr
    intro z _
    exact congrFun (congrFun (hT z.2) z.1.1) z.1.2
  · apply (L.continuous.comp_continuousOn hU₁).congr
    intro z hz
    exact hSpace z.2 z.1.1 z.1.2 hz.1.1 hz.1.2
  · apply (LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hU₂)).congr
    intro z hz
    exact hHess z.2 z.1.1 z.1.2 hz.1.1 hz.1.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
