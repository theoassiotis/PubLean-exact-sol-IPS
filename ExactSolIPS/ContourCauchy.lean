module

public import ExactSolIPS.ContourCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped Topology Interval

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

theorem isCompact_contourTrace (γ : Contour) : IsCompact (γ.path '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn γ.continuous

private theorem contourIntegrable_iff_restrict (γ : Contour) (f : ℂ → ℂ) :
    ContourIntegrable γ f ↔
      Integrable (fun t => deriv γ.path t * f (γ.path t)) (volume.restrict (Ioc 0 1)) :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)

/-- The Cauchy transform along the piecewise smooth contour is
holomorphic away from its compact trace. Differentiation keeps its exact
parametrized integral and orientation. -/
theorem hasDerivAt_contourCauchyTransform (γ : Contour) (f : ℂ → ℂ)
    (hf : ContinuousOn f (γ.path '' Icc 0 1)) {z : ℂ}
    (hz : z ∉ γ.path '' Icc 0 1) :
    HasDerivAt (fun q => contourIntegral γ (fun w => f w / (w-q)))
      (contourIntegral γ (fun w => f w / (w-z)^2)) z := by
  let S := γ.path '' Icc 0 1
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hS : IsCompact S := isCompact_contourTrace γ
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds hz)
  have hr2 : 0 < r/2 := half_pos hr
  have hSep {q w : ℂ} (hq : q ∈ ball z (r/2)) (hw : w ∈ S) : r/2 ≤ ‖w-q‖ := by
    have hwz : r ≤ dist w z := le_of_not_gt (fun h => hBall (mem_ball.mpr h) hw)
    have hqz : dist q z < r/2 := mem_ball.mp hq
    have ht := dist_triangle w q z
    rw [dist_eq_norm w q] at ht
    linarith
  have hAvoid {q : ℂ} (hq : q ∈ ball z (r/2)) : q ∉ S := by
    intro hqS
    have h := hSep hq hqS
    simp only [sub_self,norm_zero] at h
    linarith
  have hInt (q : ℂ) (hq : q ∉ S) :
      Integrable (fun t => deriv γ.path t * (f (γ.path t)/(γ.path t-q))) μ := by
    apply (contourIntegrable_iff_restrict γ (fun w => f w/(w-q))).mp
    apply contourIntegrable_of_continuousOn γ
    exact hf.div (continuousOn_id.sub continuousOn_const) (fun w hw =>
      sub_ne_zero.mpr (fun he => hq (he ▸ hw)))
  have hIntD : Integrable (fun t => deriv γ.path t * (f (γ.path t)/(γ.path t-z)^2)) μ := by
    apply (contourIntegrable_iff_restrict γ (fun w => f w/(w-z)^2)).mp
    apply contourIntegrable_of_continuousOn γ
    exact hf.div ((continuousOn_id.sub continuousOn_const).pow 2) (fun w hw =>
      pow_ne_zero _ (sub_ne_zero.mpr (fun he => hz (he ▸ hw))))
  have hSpeed : Integrable (fun t => deriv γ.path t) μ := by
    simpa only [mul_one] using (contourIntegrable_iff_restrict γ (fun _ => 1)).mp
      (contourIntegrable_of_continuousOn γ (fun _ => 1) continuousOn_const)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hf
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hfBound (w : ℂ) (hw : w ∈ S) : ‖f w‖ ≤ K := (hC w hw).trans (le_max_left _ _)
  let bound (t : ℝ) := ‖deriv γ.path t‖ * (K/(r/2)^2)
  have hBoundInt : Integrable bound μ := hSpeed.norm.mul_const _
  have htTrace : ∀ᵐ t ∂μ, γ.path t ∈ S :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
      mem_image_of_mem _ ⟨ht.1.le,ht.2⟩
  have hBound : ∀ᵐ t ∂μ, ∀ q ∈ ball z (r/2),
      ‖deriv γ.path t * (f (γ.path t)/(γ.path t-q)^2)‖ ≤ bound t := by
    filter_upwards [htTrace] with t ht q hq
    rw [norm_mul, norm_div, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact div_le_div₀ hK (hfBound _ ht) (sq_pos_of_pos hr2)
      (pow_le_pow_left₀ hr2.le (hSep hq ht) 2)
  have hDiff : ∀ᵐ t ∂μ, ∀ q ∈ ball z (r/2),
      HasDerivAt (fun q => deriv γ.path t * (f (γ.path t)/(γ.path t-q)))
        (deriv γ.path t * (f (γ.path t)/(γ.path t-q)^2)) q := by
    filter_upwards [htTrace] with t ht q hq
    have hne : γ.path t-q ≠ 0 := sub_ne_zero.mpr (fun he => hAvoid hq (he ▸ ht))
    have h := ((hasDerivAt_const q (f (γ.path t))).div
      ((hasDerivAt_id q).const_sub (γ.path t)) hne).const_mul (deriv γ.path t)
    simpa only [zero_mul, mul_neg, mul_one, sub_neg_eq_add, zero_add, id_eq, Pi.div_apply] using h
  have hParam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (ball_mem_nhds z hr2)
    (by filter_upwards [ball_mem_nhds z hr2] with q hq; exact (hInt q (hAvoid hq)).aestronglyMeasurable)
    (hInt z hz) hIntD.aestronglyMeasurable hBound hBoundInt hDiff
  simpa only [contourIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    μ, mul_div_assoc] using hParam.2

/-- Winding is holomorphic with zero derivative off the contour trace.
The differentiated pole is exact, with primitive `-(w-z)⁻¹`. -/
theorem hasDerivAt_winding_zero (γ : Contour) {z : ℂ}
    (hz : z ∉ γ.path '' Icc 0 1) : HasDerivAt (winding γ) 0 z := by
  have hZero : contourIntegral γ (fun w => 1 / (w-z)^2) = 0 := by
    simpa only [show (-1 : ℤ)-1 = -2 by norm_num, zpow_neg, zpow_ofNat, one_div] using
      contourIntegral_higherPole_eq_zero γ z hz (-1) (by norm_num)
  have h := (hasDerivAt_contourCauchyTransform γ (fun _ => 1) continuousOn_const hz).div_const
    contourNormalization
  rw [hZero, zero_div] at h
  simpa only [one_div, winding] using! h

theorem differentiableOn_winding (γ : Contour) :
    DifferentiableOn ℂ (winding γ) (γ.path '' Icc 0 1)ᶜ :=
  fun _ hz => (hasDerivAt_winding_zero γ hz).differentiableAt.differentiableWithinAt

/-- The zero-winding part of the complement of the contour trace is open.
This is the exterior domain used to patch the homological Cauchy transform. -/
theorem isOpen_zeroWinding (γ : Contour) :
    IsOpen {z | z ∉ γ.path '' Icc 0 1 ∧ winding γ z = 0} := by
  have hOpen := (isCompact_contourTrace γ).isClosed.isOpen_compl
  have hD := hOpen.isOpen_inter_preimage_of_fderiv_eq_zero (differentiableOn_winding γ)
    (fun _ hz => by simpa using (hasDerivAt_winding_zero γ hz).hasFDerivAt.fderiv) ({0} : Set ℂ)
  change IsOpen ((γ.path '' Icc 0 1)ᶜ ∩ (winding γ) ⁻¹' {0})
  exact hD

/-- The removable first divided difference is jointly continuous for a
holomorphic function, including along the diagonal. -/
theorem continuousOn_joint_dslope {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (U ×ˢ U) := by
  intro p hp
  rcases eq_or_ne p.1 p.2 with hDiag | hNe
  · rcases p with ⟨a,b⟩
    dsimp only [Prod.fst,Prod.snd] at hDiag hp
    subst b
    have hStrict := (hf a hp.1).hasStrictDerivAt.hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero
    let c := deriv f a
    let R (p : ℂ × ℂ) := (f p.1 - f p.2 - c*(p.1-p.2))/(p.1-p.2)
    have hR : Tendsto R (𝓝 (a,a)) (𝓝 0) := by
      simpa only [R,c,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm] using hStrict
    have hDeriv : ContinuousAt (deriv f) a :=
      hf.deriv.continuousOn.continuousAt (hU.mem_nhds hp.1)
    have hD : Tendsto (fun p : ℂ × ℂ => deriv f p.1 - c) (𝓝 (a,a)) (𝓝 0) := by
      simpa only [c,sub_self,Function.comp_def] using!
        (hDeriv.tendsto.comp (continuous_fst.tendsto (a,a))).sub_const c
    have hBound (p : ℂ × ℂ) : ‖dslope f p.1 p.2 - c‖ ≤ ‖R p‖ + ‖deriv f p.1-c‖ := by
      rcases eq_or_ne p.2 p.1 with h | h
      · rw [h, dslope_same]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · have he : dslope f p.1 p.2 - c = R p := by
          rw [dslope_of_ne _ h, slope_def_field]
          dsimp only [R]
          field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]
          ring
        rw [he]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hN : Tendsto (fun p : ℂ × ℂ => ‖dslope f p.1 p.2-c‖) (𝓝 (a,a)) (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hBound (by simpa using hR.norm.add hD.norm)
    have hT : Tendsto (fun p : ℂ × ℂ => dslope f p.1 p.2) (𝓝 (a,a)) (𝓝 c) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hN
    have hc : ContinuousAt (fun p : ℂ × ℂ => dslope f p.1 p.2) (a,a) := by
      change Tendsto _ (𝓝 (a,a)) (𝓝 (dslope f a a))
      simpa only [dslope_same,c] using hT
    exact hc.continuousWithinAt
  · have h₁ : ContinuousAt (fun p : ℂ × ℂ => f p.1) p :=
      ((hf p.1 hp.1).continuousAt).comp continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun p : ℂ × ℂ => f p.2) p :=
      ((hf p.2 hp.2).continuousAt).comp continuous_snd.continuousAt
    have hQ : ContinuousAt (fun p : ℂ × ℂ => (f p.2-f p.1)/(p.2-p.1)) p :=
      (h₂.sub h₁).div (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
        (sub_ne_zero.mpr hNe.symm)
    apply (hQ.congr ?_).continuousWithinAt
    have hNeN : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ q.2 :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hNe
    filter_upwards [hNeN] with q hq
    rw [dslope_of_ne _ hq.symm,slope_def_field]

/-- Integration of a jointly continuous holomorphic family over a fixed
piecewise smooth contour preserves complex differentiability. Cauchy's
estimate supplies the uniform derivative bound. -/
theorem differentiableOn_contourIntegral_family (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    (H : ℂ → ℂ → ℂ)
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ (γ.path '' Icc 0 1)))
    (hHol : ∀ w ∈ γ.path '' Icc 0 1, DifferentiableOn ℂ (fun q => H q w) U) :
    DifferentiableOn ℂ (fun q => contourIntegral γ (H q)) U := by
  intro z hz
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hClosed : closedBall z (3*r) ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRU
  let S := γ.path '' Icc 0 1
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hS : IsCompact S := isCompact_contourTrace γ
  have hComp : IsCompact (closedBall z (3*r) ×ˢ S) := (isCompact_closedBall _ _).prod hS
  obtain ⟨C,hC⟩ := hComp.exists_bound_of_continuousOn (hH.mono (prod_mono hClosed Subset.rfl))
  have hBoundD (q w : ℂ) (hq : q ∈ ball z r) (hw : w ∈ S) :
      ‖deriv (fun q => H q w) q‖ ≤ C/r := by
    have hSub : closedBall q r ⊆ closedBall z (3*r) :=
      closedBall_subset_closedBall' (by linarith [mem_ball.mp hq])
    have hOn := hHol w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · exact ⟨hOn.mono ((ball_subset_closedBall.trans hSub).trans hClosed),
        hOn.continuousOn.mono (by rw [closure_ball q hr.ne']; exact hSub.trans hClosed)⟩
    · intro a ha
      exact hC (a,w) ⟨hSub (sphere_subset_closedBall ha),hw⟩
  have hCont (q : ℂ) (hq : q ∈ U) : ContinuousOn (H q) S :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hq,hw⟩)
  have hInt (q : ℂ) (hq : q ∈ U) : Integrable (fun t => deriv γ.path t * H q (γ.path t)) μ :=
    (contourIntegrable_iff_restrict γ (H q)).mp (contourIntegrable_of_continuousOn γ (H q) (hCont q hq))
  have hSpeed : Integrable (fun t => deriv γ.path t) μ := by
    simpa only [mul_one] using (contourIntegrable_iff_restrict γ (fun _ => 1)).mp
      (contourIntegrable_of_continuousOn γ (fun _ => 1) continuousOn_const)
  have htTrace : ∀ᵐ t ∂μ, γ.path t ∈ S :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
      mem_image_of_mem _ ⟨ht.1.le,ht.2⟩
  let d (n : ℕ) : ℂ := ((r / (n+1 : ℝ) : ℝ) : ℂ)
  have hdPos (n : ℕ) : 0 < r / (n+1 : ℝ) := div_pos hr (by positivity)
  have hdT : Tendsto d atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      simpa only [mul_zero,mul_one_div,d,Function.comp_def,Complex.ofReal_zero] using! Complex.continuous_ofReal.continuousAt.tendsto.comp h
    · exact Complex.ofReal_ne_zero.mpr (hdPos n).ne'
  have hdU (n : ℕ) : z + d n ∈ U := by
    apply hClosed
    change dist (z + ((r / (n+1 : ℝ) : ℝ) : ℂ)) z ≤ 3*r
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hdPos n)]
    have hn : r/(n+1 : ℝ) ≤ r := div_le_self hr.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    linarith
  have hMeasD : AEStronglyMeasurable
      (fun t => deriv γ.path t * deriv (fun q => H q (γ.path t)) z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (d n)⁻¹ • (deriv γ.path t * H (z+d n) (γ.path t) -
        deriv γ.path t * H z (γ.path t)))
    · intro n
      simpa only [Pi.smul_apply,Pi.sub_apply] using!
        ((hInt _ (hdU n)).sub (hInt _ hz)).aestronglyMeasurable.const_smul (d n)⁻¹
    · filter_upwards [htTrace] with t ht
      exact (((hHol _ ht) z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.const_mul
        (deriv γ.path t) |>.tendsto_slope_zero.comp hdT
  have hParam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := ball z r) (bound := fun t => ‖deriv γ.path t‖ * (C/r))
    (ball_mem_nhds z hr)
    (by filter_upwards [hU.mem_nhds hz] with q hq; exact (hInt q hq).aestronglyMeasurable)
    (hInt z hz) hMeasD
    (by
      filter_upwards [htTrace] with t ht q hq
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hBoundD q _ hq ht) (norm_nonneg _))
    (hSpeed.norm.mul_const _)
    (by
      filter_upwards [htTrace] with t ht q hq
      exact (((hHol _ ht) q (hClosed (mem_closedBall.mpr (by linarith [mem_ball.mp hq])))).differentiableAt
        (hU.mem_nhds (hClosed (mem_closedBall.mpr (by linarith [mem_ball.mp hq]))))).hasDerivAt.const_mul _)
  have hDeriv : HasDerivAt (fun q => contourIntegral γ (H q))
      (∫ t, deriv γ.path t * deriv (fun q => H q (γ.path t)) z ∂μ) z := by
    simpa only [contourIntegral,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),μ] using hParam.2
  exact hDeriv.differentiableAt.differentiableWithinAt


/-- Symmetry of the removable scalar divided difference, including coinciding
arguments. -/
theorem dslope_complex_symm (f : ℂ → ℂ) (a b : ℂ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with h | h
  · subst b; rfl
  · rw [dslope_of_ne _ h.symm, dslope_of_ne _ h, slope_def_field, slope_def_field]
    field_simp
    ring

/-- The regularized Cauchy transform is holomorphic throughout the analytic
region, including when its argument lies on the contour. -/
theorem differentiableOn_contourIntegral_dslope (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hTrace : γ.path '' Icc 0 1 ⊆ U) :
    DifferentiableOn ℂ (fun q => contourIntegral γ (dslope f q)) U := by
  apply differentiableOn_contourIntegral_family γ hU (fun q w => dslope f q w)
  · exact (continuousOn_joint_dslope hU hf).mono (prod_mono Subset.rfl hTrace)
  · intro w hw
    have h := (Complex.differentiableOn_dslope (hU.mem_nhds (hTrace hw))).mpr hf.differentiableOn
    convert h using 1
    ext q
    exact dslope_complex_symm f q w

/-- The two Cauchy transforms agree precisely on the zero-winding exterior.
This identity records the normalization used by the contour. -/
theorem contourIntegral_dslope_eq_cauchyTransform (γ : Contour) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : ContinuousOn f U) (hTrace : γ.path '' Icc 0 1 ⊆ U)
    {z : ℂ} (hz : z ∉ γ.path '' Icc 0 1) (hWind : winding γ z = 0) :
    contourIntegral γ (dslope f z) = contourIntegral γ (fun w => f w/(w-z)) := by
  have hPole : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (γ.path '' Icc 0 1) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz))
  have hFi := contourIntegrable_of_continuousOn γ (fun w => f w/(w-z))
    ((hf.mono hTrace).div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz)))
  have hPi := contourIntegrable_of_continuousOn γ (fun w => (w-z)⁻¹ * f z) (hPole.mul continuousOn_const)
  have hZero : contourIntegral γ (fun w => (w-z)⁻¹) = 0 := by
    exact (div_eq_zero_iff.mp hWind).resolve_right (by
      simp [contourNormalization,Real.pi_ne_zero])
  calc
    contourIntegral γ (dslope f z) = contourIntegral γ (fun w => f w/(w-z) - (w-z)⁻¹ * f z) := by
      apply contourIntegral_congr_path
      intro t ht
      rw [dslope_of_ne _ (ne_of_mem_of_not_mem (mem_image_of_mem _ ht) hz),slope_def_field]
      ring
    _ = contourIntegral γ (fun w => f w/(w-z)) -
        contourIntegral γ (fun w => (w-z)⁻¹ * f z) := by
      unfold contourIntegral
      simp_rw [mul_sub]
      exact intervalIntegral.integral_sub hFi hPi
    _ = _ := by rw [contourIntegral_mul_const,hZero,zero_mul,sub_zero]


/-- The regularized transform on the analytic region and ordinary transform
on the zero-winding exterior patch to an entire function. No geometric
restriction on self intersections of the contour is imposed. -/
theorem differentiable_patchedCauchyTransform (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hTrace : γ.path '' Icc 0 1 ⊆ U)
    (hWind : ∀ z ∉ U, winding γ z = 0) :
    Differentiable ℂ (fun z => if z ∈ U then contourIntegral γ (dslope f z)
      else contourIntegral γ (fun w => f w/(w-z))) := by
  classical
  let V := {z | z ∉ γ.path '' Icc 0 1 ∧ winding γ z = 0}
  have hV : IsOpen V := isOpen_zeroWinding γ
  have hEq (z : ℂ) (hz : z ∈ V) :
      (if z ∈ U then contourIntegral γ (dslope f z)
        else contourIntegral γ (fun w => f w/(w-z))) =
        contourIntegral γ (fun w => f w/(w-z)) := by
    split_ifs
    · exact contourIntegral_dslope_eq_cauchyTransform γ hf.continuousOn hTrace hz.1 hz.2
    · rfl
  intro z
  by_cases hz : z ∈ U
  · have h := ((differentiableOn_contourIntegral_dslope γ hU hf hTrace) z hz).differentiableAt
      (hU.mem_nhds hz)
    apply h.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with q hq
    simp only [ite_eq_left hq]
  · have hzV : z ∈ V := ⟨fun hzS => hz (hTrace hzS), hWind z hz⟩
    have h := (hasDerivAt_contourCauchyTransform γ f (hf.continuousOn.mono hTrace) hzV.1).differentiableAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hzV] with q hq
    exact hEq q hq

/-- Total contour variation, finite because the contour has finitely many
smooth pieces. -/
def contourLengthBound (γ : Contour) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, ‖deriv γ.path t‖

theorem contourLengthBound_nonneg (γ : Contour) : 0 ≤ contourLengthBound γ :=
  integral_nonneg fun _ => norm_nonneg _

/-- A uniform bound for the actual contour integral, retaining its
parametrization and orientation. -/
theorem norm_contourIntegral_le (γ : Contour) (f : ℂ → ℂ)
    (hf : ContinuousOn f (γ.path '' Icc 0 1)) {B : ℝ}
    (hB : ∀ w ∈ γ.path '' Icc 0 1, ‖f w‖ ≤ B) :
    ‖contourIntegral γ f‖ ≤ contourLengthBound γ * B := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hFi := (contourIntegrable_iff_restrict γ f).mp (contourIntegrable_of_continuousOn γ f hf)
  have hSpeed : Integrable (fun t => deriv γ.path t) μ := by
    simpa only [mul_one] using (contourIntegrable_iff_restrict γ (fun _ => 1)).mp
      (contourIntegrable_of_continuousOn γ (fun _ => 1) continuousOn_const)
  rw [contourIntegral,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    ‖∫ t, deriv γ.path t * f (γ.path t) ∂μ‖ ≤ ∫ t, ‖deriv γ.path t * f (γ.path t)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖deriv γ.path t‖ * B ∂μ := by
      apply integral_mono_ae hFi.norm (hSpeed.norm.mul_const _)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _ (mem_image_of_mem _ ⟨ht.1.le,ht.2⟩)) (norm_nonneg _)
    _ = contourLengthBound γ * B := integral_mul_const _ _


/-- Every sufficiently remote point has zero winding, by a primitive on a
ball containing the trace. -/
theorem winding_eq_zero_of_trace_in_ball (γ : Contour) {R : ℝ}
    (hTrace : ∀ w ∈ γ.path '' Icc 0 1, ‖w‖ < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    winding γ z = 0 := by
  have hZero : contourIntegral γ (fun w => (w-z)⁻¹) = 0 := by
    apply contourIntegral_eq_zero_of_differentiableOn_ball γ _
      (c := 0) (R := R)
    · apply (differentiableOn_id.sub_const z).inv
      intro w hw
      apply sub_ne_zero.mpr
      intro h
      change w = z at h
      rw [mem_ball,dist_zero_right,h] at hw
      exact (not_lt_of_ge hz) hw
    · intro t ht
      rw [mem_ball,dist_zero_right]
      exact hTrace _ (mem_image_of_mem _ ht)
  exact div_eq_zero_iff.mpr (Or.inl hZero)

/-- Decay estimate for the Cauchy transform far from the compact trace. -/
theorem norm_contourCauchyTransform_le (γ : Contour) {f : ℂ → ℂ}
    (hf : ContinuousOn f (γ.path '' Icc 0 1)) {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (hTrace : ∀ w ∈ γ.path '' Icc 0 1, ‖w‖ ≤ R)
    (hF : ∀ w ∈ γ.path '' Icc 0 1, ‖f w‖ ≤ K)
    {z : ℂ} (hz : 2*R < ‖z‖) :
    ‖contourIntegral γ (fun w => f w/(w-z))‖ ≤ contourLengthBound γ * (2*K/‖z‖) := by
  have hSep (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : ‖z‖/2 ≤ ‖w-z‖ := by
    have h := norm_sub_norm_le z w
    rw [norm_sub_rev] at h
    linarith [hTrace w hw]
  have hAvoid (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : w-z ≠ 0 := by
    apply norm_pos_iff.mp
    have := hSep w hw
    linarith
  apply norm_contourIntegral_le γ _
    (hf.div (continuousOn_id.sub continuousOn_const) hAvoid)
  intro w hw
  change ‖f w / (w-z)‖ ≤ _
  rw [norm_div]
  calc
    ‖f w‖ / ‖w-z‖ ≤ K/(‖z‖/2) := div_le_div₀ hK (hF w hw) (by linarith) (hSep w hw)
    _ = 2*K/‖z‖ := by ring

/-- The ordinary Cauchy transform tends to zero at infinity. -/
theorem tendsto_contourCauchyTransform_zero (γ : Contour) {f : ℂ → ℂ}
    (hf : ContinuousOn f (γ.path '' Icc 0 1)) :
    Tendsto (fun z => contourIntegral γ (fun w => f w/(w-z))) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R₀,hR₀⟩ := (isCompact_contourTrace γ).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨K₀,hK₀⟩ := (isCompact_contourTrace γ).exists_bound_of_continuousOn hf
  let R := max 1 R₀
  let K := max 0 K₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK : 0 ≤ K := le_max_left _ _
  have hTrace (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : ‖w‖ ≤ R := (hR₀ w hw).trans (le_max_right _ _)
  have hF (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : ‖f w‖ ≤ K := (hK₀ w hw).trans (le_max_right _ _)
  have hN : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have hBound := (hN.const_div_atTop (contourLengthBound γ * (2*K)))
  have hT : Tendsto (fun z => ‖contourIntegral γ (fun w => f w/(w-z))‖) (cocompact ℂ) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
    filter_upwards [hN.eventually_gt_atTop (2*R)] with z hz
    simpa only [mul_div_assoc] using norm_contourCauchyTransform_le γ hf hR hK hTrace hF hz
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hT


/-- Homological Cauchy-transform theorem for the paper's exact contour:
the transform vanishes on every zero-winding component off its trace. -/
theorem contourCauchyTransform_eq_zero (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hTrace : γ.path '' Icc 0 1 ⊆ U)
    (hWind : ∀ z ∉ U, winding γ z = 0)
    {z : ℂ} (hz : z ∉ γ.path '' Icc 0 1) (hzWind : winding γ z = 0) :
    contourIntegral γ (fun w => f w/(w-z)) = 0 := by
  let G (q : ℂ) := if q ∈ U then contourIntegral γ (dslope f q)
    else contourIntegral γ (fun w => f w/(w-q))
  have hG : Differentiable ℂ G := differentiable_patchedCauchyTransform γ hU hf hTrace hWind
  obtain ⟨R,hR⟩ := (isCompact_contourTrace γ).exists_bound_of_continuousOn continuousOn_id
  simp only [id_eq] at hR
  have hEventually : G =ᶠ[cocompact ℂ] (fun q => contourIntegral γ (fun w => f w/(w-q))) := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (R+1)] with q hq
    have hTrace' (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : ‖w‖ < R+1 := by linarith [hR w hw]
    have hqAvoid : q ∉ γ.path '' Icc 0 1 := fun h => (not_lt_of_ge (hR q h)) (by linarith)
    have hWind' := winding_eq_zero_of_trace_in_ball γ hTrace' hq.le
    dsimp only [G]
    split_ifs
    · exact contourIntegral_dslope_eq_cauchyTransform γ hf.continuousOn hTrace hqAvoid hWind'
    · rfl
  have hT : Tendsto G (cocompact ℂ) (𝓝 0) :=
    (tendsto_contourCauchyTransform_zero γ (hf.continuousOn.mono hTrace)).congr' hEventually.symm
  have hZero := hG.apply_eq_of_tendsto_cocompact z hT
  dsimp only [G] at hZero
  split_ifs at hZero with h
  · rw [contourIntegral_dslope_eq_cauchyTransform γ hf.continuousOn hTrace hz hzWind] at hZero
    exact hZero
  · exact hZero

/-- Cauchy's theorem for an arbitrary piecewise smooth contour.
The only topological hypothesis is zero winding outside the analytic region.
Applying the vanishing-transform identity to `f` and `w ↦ w*f(w)` extracts
the constant coefficient without any limiting exchange of contour integrals. -/
theorem contourIntegral_eq_zero_of_analyticOnNhd (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hTrace : γ.path '' Icc 0 1 ⊆ U)
    (hWind : ∀ z ∉ U, winding γ z = 0) : contourIntegral γ f = 0 := by
  obtain ⟨R,hR⟩ := (isCompact_contourTrace γ).exists_bound_of_continuousOn continuousOn_id
  simp only [id_eq] at hR
  let z : ℂ := ((max 0 R + 1 : ℝ) : ℂ)
  have hzNorm : ‖z‖ = max 0 R+1 := by
    simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < max 0 R+1 by positivity)]
  have hTrace' (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : ‖w‖ < max 0 R+1 := by
    have h := hR w hw
    have := le_max_right 0 R
    linarith
  have hz : z ∉ γ.path '' Icc 0 1 := by
    intro h
    have := hTrace' z h
    linarith
  have hzWind : winding γ z = 0 := winding_eq_zero_of_trace_in_ball γ hTrace' (le_of_eq hzNorm.symm)
  have hF := contourCauchyTransform_eq_zero γ hU hf hTrace hWind hz hzWind
  have hWF := contourCauchyTransform_eq_zero γ hU (analyticOnNhd_id.mul hf) hTrace hWind hz hzWind
  have hQ : ContinuousOn (fun w => f w/(w-z)) (γ.path '' Icc 0 1) :=
    (hf.continuousOn.mono hTrace).div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz))
  have hFi := contourIntegrable_of_continuousOn γ f (hf.continuousOn.mono hTrace)
  have hQi := contourIntegrable_of_continuousOn γ (fun w => f w/(w-z)*z) (hQ.mul continuousOn_const)
  have hIdent : contourIntegral γ (fun w => w*f w/(w-z)) =
      contourIntegral γ f + contourIntegral γ (fun w => f w/(w-z)*z) := by
    calc
      _ = contourIntegral γ (fun w => f w + f w/(w-z)*z) := by
        apply contourIntegral_congr_path
        intro t ht
        have hn := sub_ne_zero.mpr (ne_of_mem_of_not_mem (mem_image_of_mem _ ht) hz)
        field_simp [hn]
        ring
      _ = _ := by
        unfold contourIntegral
        simp_rw [mul_add]
        exact intervalIntegral.integral_add hFi hQi
  rw [contourIntegral_mul_const,hF,zero_mul,add_zero] at hIdent
  exact hIdent.symm.trans hWF


/-- Winding is locally constant on the complement of the trace, for the
exact parametrized definition and every winding value. -/
theorem isOpen_windingFiber (γ : Contour) (c : ℂ) :
    IsOpen {z | z ∉ γ.path '' Icc 0 1 ∧ winding γ z = c} := by
  have hOpen := (isCompact_contourTrace γ).isClosed.isOpen_compl
  have hD := hOpen.isOpen_inter_preimage_of_fderiv_eq_zero (differentiableOn_winding γ)
    (fun _ hz => by simpa using (hasDerivAt_winding_zero γ hz).hasFDerivAt.fderiv) ({c} : Set ℂ)
  change IsOpen ((γ.path '' Icc 0 1)ᶜ ∩ (winding γ) ⁻¹' {c})
  exact hD

/-- Cauchy's simple-pole formula, with the exact winding and `2πi`
normalization of the paper's contour definitions. -/
theorem normalized_contourIntegral_simplePole (γ : Contour) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hTrace : γ.path '' Icc 0 1 ⊆ U)
    (hWind : ∀ q ∉ U, winding γ q = 0)
    {z : ℂ} (hzU : z ∈ U) (hz : z ∉ γ.path '' Icc 0 1) :
    contourIntegral γ (fun w => f w/(w-z)) / contourNormalization = winding γ z * f z := by
  have hD := (Complex.differentiableOn_dslope (hU.mem_nhds hzU)).mpr hf.differentiableOn
  have hDzero := contourIntegral_eq_zero_of_analyticOnNhd γ hU (hD.analyticOnNhd hU) hTrace hWind
  have hPole : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (γ.path '' Icc 0 1) :=
    (continuousOn_id.sub continuousOn_const).inv₀
      (fun w hw => sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz))
  have hDi := contourIntegrable_of_continuousOn γ (dslope f z) (hD.continuousOn.mono hTrace)
  have hPi := contourIntegrable_of_continuousOn γ (fun w => (w-z)⁻¹ * f z) (hPole.mul continuousOn_const)
  have hIdent : contourIntegral γ (fun w => f w/(w-z)) =
      contourIntegral γ (dslope f z) + contourIntegral γ (fun w => (w-z)⁻¹ * f z) := by
    calc
      _ = contourIntegral γ (fun w => dslope f z w + (w-z)⁻¹ * f z) := by
        apply contourIntegral_congr_path
        intro t ht
        rw [dslope_of_ne _ (ne_of_mem_of_not_mem (mem_image_of_mem _ ht) hz),slope_def_field]
        ring
      _ = _ := by
        unfold contourIntegral
        simp_rw [mul_add]
        exact intervalIntegral.integral_add hDi hPi
  rw [hIdent,hDzero,zero_add,contourIntegral_mul_const]
  unfold winding
  ring

/-- The exact local simple-pole input needed by the confluent Newton
residue argument. Admissibility supplies unit winding at every starting
location, including coinciding locations, and local constancy preserves it
in a full complex neighborhood of that location. -/
theorem eventually_normalized_simplePole_of_admissible {N : ℕ} {x : Fin N → ℝ}
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (γ : Contour) (hγ : AdmissibleContour x U γ) (j : Fin N) :
    ∀ᶠ w : ℂ in 𝓝 (x j : ℂ), w ∉ γ.path '' Icc 0 1 ∧
      contourIntegral γ (fun z => f z/(z-w))/contourNormalization = f w := by
  have hxU : (x j : ℂ) ∈ U := hγ.2.1 j j _ ⟨le_rfl,le_rfl⟩
  have hNear := (isOpen_windingFiber γ 1).mem_nhds (hγ.2.2.1 j)
  filter_upwards [hNear,hU.mem_nhds hxU] with w hw hwU
  refine ⟨hw.1,?_⟩
  rw [normalized_contourIntegral_simplePole γ hU hf (image_subset_iff.mpr hγ.1)
    hγ.2.2.2 hwU hw.1,hw.2,one_mul]

end
end ExactSolIPS
