module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelCompactPrimitives
public import InterlacingDiffusions.Analysis.C12LocalJets

/-! Continuous scalar Poisson slices with continuous right-hand sides have
jointly continuous spatial derivatives on the interior. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

set_option maxHeartbeats 1000000 in
/-- Joint continuity of the value and the classical scalar generator implies
joint continuity of both spatial derivatives, with an arbitrary pseudometric
parameter and locally compact spatial segments. -/
theorem continuousOn_spatial_derivatives_of_scalarGenerator_parameter
    {α : Type*} [PseudoMetricSpace α] {D : Set α}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {U W : α → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (D ×ˢ I)) (hW : ContinuousOn (uncurry W) (D ×ˢ I))
    (hC2 : ∀ t ∈ D, ContDiffOn ℝ 2 (U t) I)
    (hGen : ∀ t ∈ D, EqOn (scalarDiffusionGenerator a b (U t)) (W t) I) :
    ContinuousOn (fun p : α × ℝ => deriv (U p.1) p.2) (D ×ˢ I) ∧
    ContinuousOn (fun p : α × ℝ => deriv (deriv (U p.1)) p.2) (D ×ˢ I) := by
  have hFirst : ContinuousOn (fun p : α × ℝ => deriv (U p.1) p.2) (D ×ˢ I) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    obtain ⟨L,V,hzLV,hLV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (R.isOpen.mem_nhds hz.2)
    obtain ⟨l,hlL,hlz⟩ := exists_between hzLV.1
    obtain ⟨r,hzr,hrV⟩ := exists_between hzLV.2
    have hl : l ∈ I := hLV ⟨hlL,hlz.trans hzLV.2⟩
    have hr : r ∈ I := hLV ⟨hzLV.1.trans hzr,hrV⟩
    have hlr : l < r := hlz.trans hzr
    let J := Icc l r
    let K := D ×ˢ J
    have hJ : J ⊆ I := R.ordConnected.out hl hr
    let m := scalarSpeedDensity a b c k
    let d := scalarScaleDensity a b c k
    let p := scalarRelativeScale a b c k l
    let A (t : α) (x : ℝ) := scalarSpeedIntegral a b c k l (W t) x
    let B (t : α) (x : ℝ) := scalarSpeedIntegral a b c k l (fun y => p y*W t y) x
    let G (t : α) := scalarDirichletPotential a b c k l r (W t)
    let Q (t : α) (x : ℝ) := A t r - B t r / p r - A t x
    let C₀ (t : α) := (U t r - U t l) / p r
    have hp : 0 < p r := R.relativeScale_pos hc hk hl hr hlr
    have hWF (t : α) (ht : t ∈ D) : ContinuousOn (W t) I :=
      hW.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
    have hM : ContinuousOn m J := (R.speedDensity_continuousOn hc hk).mono hJ
    have hpC : ContinuousOn p J := (R.relativeScale_continuousOn hc).mono hJ
    have hMeasA : ContinuousOn (fun v : α × ℝ => m v.2*W v.1 v.2) K :=
      (hM.comp continuous_snd.continuousOn (fun _ hv => hv.2)).mul
        (hW.mono (prod_mono (subset_refl _) hJ))
    have hMeasB : ContinuousOn (fun v : α × ℝ => (m v.2*p v.2)*W v.1 v.2) K :=
      ((hM.mul hpC).comp continuous_snd.continuousOn (fun _ hv => hv.2)).mul
        (hW.mono (prod_mono (subset_refl _) hJ))
    have hAc : ContinuousOn (uncurry A) K :=
      continuousOn_intervalPrimitive_parameter_of_jointContinuous
        (f := fun t x => m x*W t x) hMeasA
    have hBc : ContinuousOn (uncurry B) K := by
      apply (continuousOn_intervalPrimitive_parameter_of_jointContinuous
        (f := fun t x => (m x*p x)*W t x) hMeasB).congr
      intro v _
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [B,scalarSpeedIntegral,m]
      ring
    have hAt (y : ℝ) (hy : y ∈ J) : MapsTo (fun v : α × ℝ => (v.1,y)) K K := fun _ hz => ⟨hz.1,hy⟩
    have hAtI (y : ℝ) (hy : y ∈ I) : MapsTo (fun v : α × ℝ => (v.1,y)) K (D ×ˢ I) :=
      fun _ hz => ⟨hz.1,hy⟩
    have hMap (y : ℝ) : Continuous (fun v : α × ℝ => (v.1,y)) := continuous_fst.prodMk continuous_const
    have hQ : ContinuousOn (uncurry Q) K :=
      ((hAc.comp (hMap r).continuousOn (hAt r ⟨hlr.le,le_rfl⟩)).sub
        ((hBc.comp (hMap r).continuousOn (hAt r ⟨hlr.le,le_rfl⟩)).div_const (p r))).sub hAc
    have hC₀ : ContinuousOn (fun v : α × ℝ => C₀ v.1) K :=
      ((hU.comp (hMap r).continuousOn (hAtI r hr)).sub
        (hU.comp (hMap l).continuousOn (hAtI l hl))).div_const (p r)
    have hD : ContinuousOn (fun v : α × ℝ => d v.2) K :=
      ((R.scaleDensity_continuousOn hc k).comp continuous_snd.continuousOn (fun _ hv => hJ hv.2))
    have heq (t : α) (ht : t ∈ D) (x : ℝ) (hx : x ∈ J) :
        deriv (U t) x = d x*(C₀ t-Q t x) := by
      let flux (y : ℝ) := scalarScaleFlux a b c k (U t) y + scalarScaleFlux a b c k (G t) y
      have hG : ContDiffOn ℝ 2 (G t) I := R.dirichletPotential_contDiffOn (hWF t ht) hc hk hl
      have hGgen (y : ℝ) (hy : y ∈ I) : scalarDiffusionGenerator a b (G t) y = -W t y :=
        R.dirichletPotential_generator (hWF t ht) hc hk hl hy
      have hFluxDer (y : ℝ) (hy : y ∈ I) : HasDerivAt flux 0 y := by
        have h := (R.hasDerivAt_scaleFlux (hC2 t ht) hc hk hy).add (R.hasDerivAt_scaleFlux hG hc hk hy)
        rw [hGen t ht hy,hGgen y hy,mul_neg,add_neg_cancel] at h
        exact h
      have hFlux (y : ℝ) (hy : y ∈ J) : flux y = flux l := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz => hFluxDer z (hJ (uIcc_subset_Icc ⟨le_rfl,hlr.le⟩ hy hz)))
          (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
        exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using h.symm)
      have hSum (y : ℝ) (hy : y ∈ J) : deriv (U t) y + deriv (G t) y = d y*flux l := by
        have hd0 := (scalarScaleDensity_pos a b c hk y).ne'
        rw [← hFlux y hy]
        dsimp only [flux,scalarScaleFlux,d]
        field_simp
      have hDer (y : ℝ) (hy : y ∈ uIcc l r) :
          HasDerivAt (fun x => U t x + G t x) (d y*flux l) y := by
        rw [uIcc_of_le hlr.le] at hy
        have hy' := R.isOpen.mem_nhds (hJ hy)
        rw [← hSum y hy]
        exact ((hC2 t ht).contDiffAt hy').differentiableAt (by norm_num) |>.hasDerivAt.add
          ((hG.contDiffAt hy').differentiableAt (by norm_num)).hasDerivAt
      have hi : IntervalIntegrable (fun y => d y*flux l) volume l r :=
        (((R.scaleDensity_continuousOn hc k).mul continuousOn_const).mono hJ).intervalIntegrable_of_Icc hlr.le
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hi
      have hBound := R.dirichletPotential_boundary hc hk hl hr hlr (W t)
      rw [show G t l = 0 from hBound.1, show G t r = 0 from hBound.2,add_zero,add_zero,
        intervalIntegral.integral_mul_const] at he
      have hS : (∫ y in l..r, d y) = p r := by
        unfold p d scalarRelativeScale scalarScalePrimitive
        have hcl : IntervalIntegrable (scalarScaleDensity a b c k) volume c l :=
          ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hc hl)).intervalIntegrable
        have hlr' : IntervalIntegrable (scalarScaleDensity a b c k) volume l r :=
          ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hl hr)).intervalIntegrable
        linarith only [intervalIntegral.integral_add_adjacent_intervals hcl hlr']
      rw [hS] at he
      have hFl : flux l = C₀ t := by
        apply (eq_div_iff hp.ne').mpr
        exact (mul_comm _ _).trans he
      have hd := (R.hasDerivAt_dirichletPotential (r := r) (hWF t ht) hc hk hl (hJ hx)).deriv
      have hd' : deriv (G t) x = d x*Q t x := hd
      have hs := hSum x hx
      rw [hd',hFl] at hs
      linarith only [hs,mul_sub (d x) (C₀ t) (Q t x)]
    have hOn : ContinuousOn (fun v : α × ℝ => deriv (U v.1) v.2) K :=
      (hD.mul (hC₀.sub hQ)).congr (fun v hv => heq v.1 hv.1 v.2 hv.2)
    refine ⟨univ ×ˢ Ioo l r, isOpen_univ.prod isOpen_Ioo, ⟨mem_univ _,hlz,hzr⟩, ?_⟩
    exact hOn.mono (fun v hv => ⟨hv.1.1,Ioo_subset_Icc_self hv.2.2⟩)
  refine ⟨hFirst,?_⟩
  have hb : ContinuousOn (fun v : α × ℝ => b v.2) (D ×ˢ I) :=
    R.drift.comp continuous_snd.continuousOn (fun _ hv => hv.2)
  have ha : ContinuousOn (fun v : α × ℝ => a v.2) (D ×ˢ I) :=
    R.diffusion.continuousOn.comp continuous_snd.continuousOn (fun _ hv => hv.2)
  refine ((hW.sub (hb.mul hFirst)).div ha (fun _ hv => (R.positive _ hv.2).ne')).congr ?_
  intro v hv
  have he := hGen v.1 hv.1 hv.2
  unfold scalarDiffusionGenerator at he
  apply (eq_div_iff (R.positive _ hv.2).ne').mpr
  change deriv (deriv (U v.1)) v.2 * a v.2 = W v.1 v.2 - b v.2 * deriv (U v.1) v.2
  linarith only [he, mul_comm (deriv (deriv (U v.1)) v.2) (a v.2)]

/-- Joint scalar backward jets from continuous value and time derivative
and the classical spatial generator on each interior slice. -/
theorem exists_scalar_backward_jets_of_scalarGenerator
    {a b : ℝ → ℝ} {I D : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {U W : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (D ×ˢ I)) (hW : ContinuousOn (uncurry W) (D ×ˢ I))
    (hTime : ∀ t ∈ D, ∀ x ∈ I, HasDerivAt (fun s => U s x) (W t x) t)
    (hC2 : ∀ t ∈ D, ContDiffOn ℝ 2 (U t) I)
    (hGen : ∀ t ∈ D, EqOn (scalarDiffusionGenerator a b (U t)) (W t) I) :
    ∃ J : Analysis.C12JetsOn (D ×ˢ I) U, J.time = W ∧ ∀ t ∈ D, ∀ x ∈ I,
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  obtain ⟨hSpace,hHessian⟩ :=
    continuousOn_spatial_derivatives_of_scalarGenerator_parameter R hc hk hU hW hC2 hGen
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  let J : Analysis.C12JetsOn (D ×ˢ I) U :=
    { time := W
      space := fun t x => L (deriv (U t) x)
      hessian := fun t x => LL (L (deriv (deriv (U t)) x))
      continuous_value := hU
      continuous_time := hW
      continuous_space := L.continuous.comp_continuousOn hSpace
      continuous_hessian := LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hHessian)
      hasDerivAt_time := fun t x hx => hTime t hx.1 x hx.2
      hasFDerivAt_space := fun t x hx =>
        (((hC2 t hx.1).contDiffAt (R.isOpen.mem_nhds hx.2)).differentiableAt
          (by norm_num)).hasDerivAt.hasFDerivAt
      hasFDerivAt_hessian := fun t x hx => by
        have h : ContDiffAt ℝ 1 (deriv (U t)) x :=
          ((hC2 t hx.1).contDiffAt (R.isOpen.mem_nhds hx.2)).derivWithin (by norm_num)
        have h' := (h.differentiableAt one_ne_zero).hasDerivAt
        exact ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x h').hasFDerivAt }
  refine ⟨J,rfl,?_⟩
  intro t ht x hx
  change W t x = a x * (LL (L (deriv (deriv (U t)) x))) 1 1 + b x * (L (deriv (U t) x)) 1
  rw [← hGen t ht hx]
  simp [L,LL,scalarDiffusionGenerator]


set_option linter.unusedVariables false in
/-- The bounded interface delegates to the general local result. The bound
arguments are retained so the existing consumers keep their exact type. -/
theorem continuousOn_spatial_derivatives_of_scalarGenerator
    {a b : ℝ → ℝ} {I D : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) {U W : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (uncurry U) (D ×ˢ I)) (hW : ContinuousOn (uncurry W) (D ×ˢ I))
    (hC2 : ∀ t ∈ D, ContDiffOn ℝ 2 (U t) I)
    (hGen : ∀ t ∈ D, EqOn (scalarDiffusionGenerator a b (U t)) (W t) I)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ t ∈ D, ∀ x ∈ I, ‖W t x‖ ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (U p.1) p.2) (D ×ˢ I) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (U p.1)) p.2) (D ×ˢ I) :=
  continuousOn_spatial_derivatives_of_scalarGenerator_parameter R hc hk hU hW hC2 hGen

end InterlacingDiffusions.Stochastic.ScalarStartLaw
