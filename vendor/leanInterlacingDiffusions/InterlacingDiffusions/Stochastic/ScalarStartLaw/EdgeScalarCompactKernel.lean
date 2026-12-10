module

public import InterlacingDiffusions.Analysis.EdgeScalarConjugacy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactKernelSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryLifetime

/-! Compact conjugacy of the actual killed scalar laws appearing in §4. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem integral_discount_shift (r d : ℝ) (f : ℝ → ℝ) :
    (∫ s, Real.exp (-d * max s 0) * f s ∂scalarResolventTimeMeasure r) =
      ∫ s, f s ∂scalarResolventTimeMeasure (r + d) := by
  rw [integral_scalarResolventTimeMeasure, integral_scalarResolventTimeMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [max_eq_left (le_of_lt hs), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Compare two bounded signed time tests from all positive resolvent
parameters for which both sides of the rate shift are positive. -/
private theorem eq_exp_mul_of_shifted_timeIntegrals
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    {Cp Cq : ℝ} (hpB : ∀ t, ‖p t‖ ≤ Cp) (hqB : ∀ t, ‖q t‖ ≤ Cq)
    {c h : ℝ} (hh : 0 < h)
    (hEq : ∀ r : ℝ, 0 < r → 0 < r + c →
      (∫ s, q s ∂scalarResolventTimeMeasure (r + c)) =
        h * ∫ s, p s ∂scalarResolventTimeMeasure r)
    {t : ℝ} (ht : 0 < t)
    (hpR : Tendsto p (𝓝[>] t) (𝓝 (p t))) (hqR : Tendsto q (𝓝[>] t) (𝓝 (q t))) :
    q t = Real.exp (c * t) * h * p t := by
  let d := max (-c) 0
  have hd : 0 ≤ d := le_max_right _ _
  have hdc : 0 ≤ d + c := by linarith only [le_max_left (-c) 0]
  let w (v s : ℝ) := Real.exp (-v * max s 0)
  have hw (v : ℝ) : Continuous (w v) := by dsimp only [w]; fun_prop
  have hwB {v : ℝ} (hv : 0 ≤ v) (s : ℝ) : ‖w v s‖ ≤ 1 := by
    dsimp only [w]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (le_max_right _ _)
  let p' (s : ℝ) := w d s * p s
  let q' (s : ℝ) := w (d + c) s * q s / h
  have hp' (s : ℝ) : ‖p' s‖ ≤ max Cp (Cq / h) := by
    dsimp only [p']
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hwB hd s)).trans (hpB s)).trans
      (le_max_left _ _)
  have hq' (s : ℝ) : ‖q' s‖ ≤ max Cp (Cq / h) := by
    dsimp only [q']
    rw [norm_div, norm_mul, Real.norm_eq_abs h, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (hwB hdc s)).trans (hqB s)) hh.le).trans
      (le_max_right _ _)
  have hm (n : ℕ) : (∫ s, p' s ∂scalarResolventTimeMeasure ((n : ℝ) + 1)) =
      ∫ s, q' s ∂scalarResolventTimeMeasure ((n : ℝ) + 1) := by
    unfold p' q' w
    rw [integral_div, integral_discount_shift, integral_discount_shift]
    rw [← add_assoc, hEq _ (by positivity) (by rw [add_assoc]; positivity)]
    exact (mul_div_cancel_left₀ _ hh.ne').symm
  have hp'R : Tendsto p' (𝓝[>] t) (𝓝 (p' t)) :=
    ((hw d).continuousAt.continuousWithinAt.tendsto).mul hpR
  have hq'R : Tendsto q' (𝓝[>] t) (𝓝 (q' t)) :=
    (((hw (d + c)).continuousAt.continuousWithinAt.tendsto).mul hqR).div_const h
  have he := LifetimeScalarKernelFamily.eq_of_signed_timeIntegral_moments ((hw d).measurable.mul hp)
    (((hw (d + c)).measurable.mul hq).div_const h) hp' hq' hm ht hp'R hq'R
  change Real.exp (-d * max t 0) * p t =
    Real.exp (-(d + c) * max t 0) * q t / h at he
  rw [max_eq_left ht.le] at he
  have he' := (eq_div_iff hh.ne').mp he
  apply (mul_left_cancel₀ (Real.exp_pos (-(d + c) * t)).ne')
  have hwExp : Real.exp (-(d + c) * t) * Real.exp (c * t) = Real.exp (-d * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-(d + c) * t) * q t = Real.exp (-d * t) * p t * h := he'.symm
    _ = (Real.exp (-(d + c) * t) * Real.exp (c * t)) * p t * h := by rw [hwExp]
    _ = Real.exp (-(d + c) * t) * (Real.exp (c * t) * h * p t) := by ring

namespace UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}

private theorem integral_kernel_rightContinuous
    (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (x : Ioo l u) (t : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ y, f y ∂F.kernel R hI (x,s.toNNReal)) (𝓝[>] t)
      (𝓝 (∫ y, f y ∂F.kernel R hI (x,t.toNNReal))) := by
  simp_rw [F.kernel_apply]
  let L := F.horizonFamily x
  exact integral_killedMeasure_rightContinuous L.exitTime L.path f
    (fun s => by
      apply ℱ.le s
      exact L.survival_measurableSet s)
    (fun s => ((L.path_adapted s).mono (ℱ.le s)).measurable)
    ((L.path_continuous R x.prop.1 x.prop.2 hI).mono fun _ hω s _ => hω.continuousAt) t

/-- Before the physical exit from one compact interval, the Siegmund
dual transition is conjugate to the drift-shifted transition. Both
tests may take either sign. -/
theorem kernel_integral_edge_conjugacy
    (F : UncappedCompactScalarKernelFamily a (fun z => deriv a z + b z) l u hB ℱ hBa hind)
    (G : UncappedCompactScalarKernelFamily a (fun z => deriv a z - b z) l u hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I) (hb : ContDiffOn ℝ 1 b I)
    {A C anchor scale c : ℝ} (hAl : A < l) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hanchor : anchor ∈ I) (hscale : 0 < scale) (hc : ∀ z ∈ Icc l u, deriv b z = c)
    (x : Ioo l u) {t : ℝ} (ht : 0 < t) (f g : ℝ →ᵇ ℝ)
    (hg : EqOn g (edgeInverseScale a b anchor scale * f) (Icc l u)) :
    (∫ z, g z ∂G.kernel R.dual hI (x,t.toNNReal)) =
      Real.exp (c * t) * edgeInverseScale a b anchor scale x *
        ∫ z, f z ∂F.kernel R.edgeShift hI (x,t.toNNReal) := by
  let h := edgeInverseScale a b anchor scale
  have hh := R.edgeInverseScale_contDiffOn hb hanchor hscale
  let p (s : ℝ) := ∫ z, f z ∂F.kernel R.edgeShift hI (x,s.toNNReal)
  let q (s : ℝ) := ∫ z, g z ∂G.kernel R.dual hI (x,s.toNNReal)
  have hp : Measurable p :=
    ((f.continuous.measurable.stronglyMeasurable.integral_kernel
      (κ := F.kernel R.edgeShift hI)).comp_measurable
      (measurable_const.prodMk measurable_real_toNNReal)).measurable
  have hq : Measurable q :=
    ((g.continuous.measurable.stronglyMeasurable.integral_kernel
      (κ := G.kernel R.dual hI)).comp_measurable
      (measurable_const.prodMk measurable_real_toNNReal)).measurable
  have hm (r : ℝ) (hr : 0 < r) (hrc : 0 < r + c) :
      (∫ s, q s ∂scalarResolventTimeMeasure (r + c)) =
        h x * ∫ s, p s ∂scalarResolventTimeMeasure r := by
    dsimp only [p,q]
    rw [G.kernel_timeIntegral_eq_compactDirichletResolvent R.dual hI x hAl huC hseg hrc g,
      F.kernel_timeIntegral_eq_compactDirichletResolvent R.edgeShift hI x hAl huC hseg hr f]
    have hr' : 0 < r + c - c := by rwa [add_sub_cancel_right]
    have hcon := R.edgeInverseScale_compactDirichletResolvent hb hanchor hscale
      hAl (x.prop.1.trans x.prop.2) huC hseg hrc hr' hc f f.continuous.continuousOn
    have hx : (x : ℝ) ∈ Icc l u := ⟨x.prop.1.le,x.prop.2.le⟩
    obtain ⟨hG,hGE,hGl,hGu⟩ := R.dual.compactDirichletResolvent_spec
      hAl (x.prop.1.trans x.prop.2) huC hseg hrc g g.continuous.continuousOn
    obtain ⟨hH,hHE,hHl,hHu⟩ := R.dual.compactDirichletResolvent_spec
      hAl (x.prop.1.trans x.prop.2) huC hseg hrc (h * f)
      (hh.continuousOn.mul f.continuous.continuousOn)
    have hsame := R.dual.compact_dirichlet_poisson_unique hAl (x.prop.1.trans x.prop.2)
      huC hseg hrc hG hH (fun z hz => (hGE z hz).trans (hg hz)) hHE hGl hGu hHl hHu
    refine (hsame hx).trans ?_
    simpa only [Pi.mul_apply, add_sub_cancel_right, h] using hcon hx
  exact eq_exp_mul_of_shifted_timeIntegrals hp hq
    (fun s => norm_integral_boundedContinuous_le_of_mass_le_one
      _ (F.kernel_mass_le_one R.edgeShift hI (x,s.toNNReal)) f)
    (fun s => norm_integral_boundedContinuous_le_of_mass_le_one
      _ (G.kernel_mass_le_one R.dual hI (x,s.toNNReal)) g)
    (edgeInverseScale_pos _ _ _ hscale _) hm ht
    (F.integral_kernel_rightContinuous R.edgeShift hI x t f)
    (G.integral_kernel_rightContinuous R.dual hI x t g)

end UncappedCompactScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
