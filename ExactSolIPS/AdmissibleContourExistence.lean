module

public import ExactSolIPS.ContourCauchy
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A positive ellipse enclosing real starting points inside an open complex neighbourhood. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped Interval NNReal Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An ellipse traversed once on the parameter interval `[0,1]`. -/
def ellipsePath (c a b : ℝ) (t : ℝ) : ℂ :=
  (c : ℂ) + (a * Real.cos (2 * Real.pi * t) : ℝ) +
    ((b * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I

theorem ellipsePath_contDiff (c a b : ℝ) : ContDiff ℝ 1 (ellipsePath c a b) := by
  have hRe : ContDiff ℝ 1 (fun t : ℝ => a * Real.cos (2 * Real.pi * t)) := by fun_prop
  have hIm : ContDiff ℝ 1 (fun t : ℝ => b * Real.sin (2 * Real.pi * t)) := by fun_prop
  exact (contDiff_const.add (Complex.ofRealCLM.contDiff.comp hRe)).add
    ((Complex.ofRealCLM.contDiff.comp hIm).mul contDiff_const)

/-- Positively oriented ellipse with horizontal semiaxis `a` and vertical semiaxis `b`. -/
def positiveEllipseContour (c a b : ℝ) : Contour where
  path := ellipsePath c a b
  pieces := 1
  knots i := (i.val : ℝ)
  startsAtZero := by simp
  endsAtOne := by simp
  orderedKnots := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij
  continuous := (ellipsePath_contDiff c a b).continuous.continuousOn
  closed := by
    simp [ellipsePath, Real.cos_two_pi,Real.sin_two_pi]
  differentiablePieces _ := (ellipsePath_contDiff c a b).contDiffOn

private theorem ellipsePath_re (c a b t : ℝ) :
    (ellipsePath c a b t).re = c + a * Real.cos (2 * Real.pi * t) := by
  simp only [ellipsePath,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero]

private theorem ellipsePath_im (c a b t : ℝ) :
    (ellipsePath c a b t).im = b * Real.sin (2 * Real.pi * t) := by
  simp only [ellipsePath,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    add_zero,zero_add]

private theorem rectangle_contains_ellipsePath (c a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(ellipsePath c a b t).re-c| ≤ a ∧ |(ellipsePath c a b t).im| ≤ b := by
  constructor
  · rw [ellipsePath_re, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) ha).trans_eq (mul_one _)
  · rw [ellipsePath_im, abs_mul, abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hb).trans_eq (mul_one _)

private theorem real_of_mem_interior_not_mem_ellipseTrace (c a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Ioo (c-a) (c+a)) :
    (x : ℂ) ∉ (positiveEllipseContour c a b).path '' Icc 0 1 := by
  rintro ⟨t,_,ht⟩
  change ellipsePath c a b t = (x : ℂ) at ht
  have him : b * Real.sin (2*Real.pi*t) = 0 := by
    simpa only [ellipsePath_im, Complex.ofReal_im] using congrArg Complex.im ht
  have hs : Real.sin (2*Real.pi*t) = 0 := (mul_eq_zero.mp him).resolve_left hb.ne'
  have hcos : |Real.cos (2*Real.pi*t)| = 1 := by
    have ht' := Real.sin_sq_add_cos_sq (2*Real.pi*t)
    rw [hs,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add] at ht'
    nlinarith [sq_abs (Real.cos (2*Real.pi*t)), abs_nonneg (Real.cos (2*Real.pi*t))]
  have hre : c + a*Real.cos (2*Real.pi*t) = x := by
    simpa only [ellipsePath_re, Complex.ofReal_re] using congrArg Complex.re ht
  have hdist : |x-c| = a := by
    rw [← hre, add_sub_cancel_left, abs_mul, abs_of_pos ha, hcos,mul_one]
  have hlt : |x-c| < a := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact hlt.ne hdist

private def ellipsePhase (t : ℝ) : ℂ := (2 * Real.pi * t : ℝ) * Complex.I

private def ellipseLogFactor (q : ℝ) (t : ℝ) : ℂ :=
  1 + (q : ℂ) * Complex.exp (-2 * ellipsePhase t)

private theorem ellipsePhase_eq (t : ℝ) : ellipsePhase t = contourNormalization * (t:ℂ) := by
  unfold ellipsePhase contourNormalization
  push_cast
  ring

private theorem ellipsePath_centered_factor (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ellipsePath c a b t - (c:ℂ) =
      (((a+b)/2 : ℝ):ℂ) * Complex.exp (ellipsePhase t) * ellipseLogFactor ((a-b)/(a+b)) t := by
  unfold ellipseLogFactor
  have hcancel : Complex.exp (ellipsePhase t) * Complex.exp (-2 * ellipsePhase t) =
      Complex.exp (-ellipsePhase t) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_assoc, mul_add, mul_one, ← mul_assoc, mul_comm (Complex.exp (ellipsePhase t))
    ((((a-b)/(a+b) : ℝ):ℂ)), mul_assoc, hcancel, mul_add]
  have hp : Complex.exp (ellipsePhase t) =
      (Real.cos (2*Real.pi*t) : ℂ) + (Real.sin (2*Real.pi*t) : ℂ)*Complex.I := by
    simp only [ellipsePhase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hm : Complex.exp (-ellipsePhase t) =
      (Real.cos (2*Real.pi*t) : ℂ) - (Real.sin (2*Real.pi*t) : ℂ)*Complex.I := by
    unfold ellipsePhase
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, sub_eq_add_neg]
  rw [hp, hm]
  unfold ellipsePath
  push_cast
  have hne : ((a:ℂ)+(b:ℂ)) ≠ 0 := by
    exact_mod_cast (add_pos ha hb).ne'
  field_simp [hne]
  ring

private theorem ellipseLogFactor_re_pos (q : ℝ) (hq : |q| < 1) (t : ℝ) :
    0 < (ellipseLogFactor q t).re := by
  have he : -2 * ellipsePhase t = (((-2) * (2*Real.pi*t) : ℝ):ℂ)*Complex.I := by
    unfold ellipsePhase
    push_cast
    ring
  have hnorm : ‖(q:ℂ) * Complex.exp (-2 * ellipsePhase t)‖ = |q| := by
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.abs_re_le_norm ((q:ℂ) * Complex.exp (-2*ellipsePhase t))
  rw [hnorm] at h
  unfold ellipseLogFactor
  rw [Complex.add_re,Complex.one_re]
  linarith [neg_abs_le ((q:ℂ) * Complex.exp (-2*ellipsePhase t)).re]

private theorem ellipseLogFactor_closed (q : ℝ) : ellipseLogFactor q 1 = ellipseLogFactor q 0 := by
  have h : Complex.exp (-2 * (2 * (Real.pi:ℂ) * Complex.I)) = 1 := by
    rw [show -2*(2*(Real.pi:ℂ)*Complex.I) = -((2*(Real.pi:ℂ)*Complex.I)+(2*(Real.pi:ℂ)*Complex.I)) by ring,
      Complex.exp_neg,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,inv_one]
  simp only [ellipseLogFactor,ellipsePhase_eq,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,Complex.exp_zero,contourNormalization,h]

private theorem winding_positiveEllipseContour_center (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    winding (positiveEllipseContour c a b) (c : ℂ) = 1 := by
  let q := (a-b)/(a+b)
  let k : ℂ := (((a+b)/2 : ℝ):ℂ)
  let E (t : ℝ) := Complex.exp (ellipsePhase t)
  let H (t : ℝ) := ellipseLogFactor q t
  let W (t : ℝ) := contourNormalization*(t:ℂ) + Complex.log (H t)
  let γ := positiveEllipseContour c a b
  have hk : k ≠ 0 := by
    have h : 0 < (a+b)/2 := by positivity
    change ((((a+b)/2 : ℝ):ℂ)) ≠ 0
    exact_mod_cast h.ne'
  have hq : |q| < 1 := by
    dsimp [q]
    rw [abs_div,abs_of_pos (add_pos ha hb),div_lt_iff₀ (add_pos ha hb),one_mul]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hHre (t : ℝ) : 0 < (H t).re := ellipseLogFactor_re_pos q hq t
  have hHne (t : ℝ) : H t ≠ 0 := by
    intro h
    have h' := hHre t
    rw [h,Complex.zero_re] at h'
    exact (lt_irrefl _ h')
  have hH (t : ℝ) : HasDerivAt H (deriv H t) t := by
    apply DifferentiableAt.hasDerivAt
    dsimp [H,ellipseLogFactor,ellipsePhase]
    fun_prop
  have hPhase (t : ℝ) : HasDerivAt ellipsePhase contourNormalization t := by
    have hd : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    rw [show ellipsePhase = (fun s : ℝ => contourNormalization * (s:ℂ)) from funext ellipsePhase_eq]
    simpa only [mul_one] using hd.const_mul contourNormalization
  have hE (t : ℝ) : HasDerivAt E (contourNormalization * E t) t := by
    change HasDerivAt (Complex.exp ∘ ellipsePhase) (contourNormalization * E t) t
    simpa only [E,mul_comm] using (Complex.hasDerivAt_exp (ellipsePhase t)).comp t (hPhase t)
  have hfactor (t : ℝ) : γ.path t - (c:ℂ) = k*E t*H t :=
    ellipsePath_centered_factor c a b ha hb t
  have hPathDeriv (t : ℝ) : deriv γ.path t =
      (k*(contourNormalization * E t))*H t + (k*E t)*deriv H t := by
    have h := (((hE t).const_mul k).mul (hH t)).const_add (c : ℂ)
    have hEq : γ.path = fun t => (c:ℂ) + (k * E t) * H t := by
      funext t
      linear_combination hfactor t
    rw [hEq]
    exact h.deriv
  have hTrace : (c : ℂ) ∉ γ.path '' Icc 0 1 :=
    real_of_mem_interior_not_mem_ellipseTrace c a b ha hb ⟨by linarith, by linarith⟩
  have hInt : ContourIntegrable γ (fun w => (w-(c:ℂ))⁻¹) :=
    contourIntegrable_of_continuousOn γ _
      ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
        sub_ne_zero.mpr fun hwc => by
          change w = (c:ℂ) at hwc
          exact hTrace (hwc ▸ hw))
  have hW_deriv (t : ℝ) : HasDerivAt W (deriv γ.path t * (γ.path t-(c:ℂ))⁻¹) t := by
    have hLog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hHre t)))).scomp t (hH t)
    have hd : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h := (hd.const_mul contourNormalization).add hLog
    have hExpr : deriv γ.path t * (γ.path t-(c:ℂ))⁻¹ =
        contourNormalization + deriv H t * (H t)⁻¹ := by
      rw [hPathDeriv,hfactor]
      have hEne : E t ≠ 0 := Complex.exp_ne_zero _
      field_simp [hk,hEne,hHne t]
    rw [hExpr]
    change HasDerivAt ((fun s : ℝ => contourNormalization * (s:ℂ)) + Complex.log ∘ H) _ t
    simpa only [mul_one,smul_eq_mul] using h
  have hW : ContinuousOn W (Icc 0 1) := fun t _ => (hW_deriv t).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hW
    (fun t _ => hW_deriv t) hInt
  have hEnds : W 1 - W 0 = contourNormalization := by
    unfold W H
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
    rw [ellipseLogFactor_closed]
    ring
  unfold winding
  rw [show contourIntegral γ (fun w => (w-(c:ℂ))⁻¹) = contourNormalization from hFTC.trans hEnds]
  exact div_self Complex.two_pi_I_ne_zero

/-- Every real point strictly between the ellipse's horizontal extrema has winding one. -/
theorem winding_positiveEllipseContour_inside_real (c a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Ioo (c-a) (c+a)) :
    (x : ℂ) ∉ (positiveEllipseContour c a b).path '' Icc 0 1 ∧
      winding (positiveEllipseContour c a b) (x:ℂ) = 1 := by
  let γ := positiveEllipseContour c a b
  let f (v : ℝ) := winding γ (v:ℂ)
  have hDeriv (v : ℝ) (hv : v ∈ Ioo (c-a) (c+a)) : HasDerivAt f 0 v := by
    have hEmbed : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (winding γ ∘ (fun u : ℝ => (u:ℂ))) 0 v
    simpa only [smul_zero] using
      (hasDerivAt_winding_zero γ (real_of_mem_interior_not_mem_ellipseTrace c a b ha hb hv)).scomp v hEmbed
  have he : f x = f c :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun v hv => (hDeriv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hDeriv v hv).deriv) hx ⟨by linarith,by linarith⟩
  exact ⟨real_of_mem_interior_not_mem_ellipseTrace c a b ha hb hx,
    he.trans (winding_positiveEllipseContour_center c a b ha hb)⟩

private theorem winding_eq_zero_of_rotatedRightHalfPlane (γ : Contour) (z v : ℂ)
    (h : ∀ w ∈ γ.path '' Icc 0 1, 0 < (v*(w-z)).re) : winding γ z = 0 := by
  have nonzero_prod (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : v*(w-z) ≠ 0 := by
    intro he
    have hh := h w hw
    rw [he, Complex.zero_re] at hh
    exact lt_irrefl _ hh
  have hF : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (γ.path '' Icc 0 1) := by
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro w hw hh
    change w-z = 0 at hh
    exact nonzero_prod w hw (by rw [hh,mul_zero])
  have hInt : contourIntegral γ (fun w => (w-z)⁻¹) = 0 := by
    apply contourIntegral_eq_zero_of_primitive γ _ (fun w => Complex.log (v*(w-z))) hF
    intro w hw
    have hv : v ≠ 0 := by
      intro he
      exact nonzero_prod w hw (by rw [he,zero_mul])
    have hwz : w-z ≠ 0 := by
      intro he
      exact nonzero_prod w hw (by rw [he,mul_zero])
    have hs : v*(w-z) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (h w hw))
    have hp := (Complex.hasDerivAt_log hs).comp w (((hasDerivAt_id w).sub_const z).const_mul v)
    have he : (v*(w-z))⁻¹ * (v*1) = (w-z)⁻¹ := by
      field_simp [hv,hwz]
    change HasDerivAt (Complex.log ∘ (fun u : ℂ => v*(u-z))) ((w-z)⁻¹) w
    rw [← he]
    exact hp
  simp [winding,hInt]

/-- The ellipse's winding vanishes outside the closed rectangle containing its trace. -/
theorem winding_positiveEllipseContour_outside_rectangle (c a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z : ℂ} (hz : ¬ (|z.re-c| ≤ a ∧ |z.im| ≤ b)) : winding (positiveEllipseContour c a b) z = 0 := by
  let γ := positiveEllipseContour c a b
  have hBound (w : ℂ) (hw : w ∈ γ.path '' Icc 0 1) : |w.re-c| ≤ a ∧ |w.im| ≤ b := by
    obtain ⟨t,_,rfl⟩ := hw
    exact rectangle_contains_ellipsePath c a b t ha hb
  rcases not_and_or.mp hz with hRe | hIm
  · rw [abs_le] at hRe
    rcases not_and_or.mp hRe with hleft | hright
    · apply winding_eq_zero_of_rotatedRightHalfPlane γ z (1:ℂ)
      intro w hw
      rw [one_mul,Complex.sub_re]
      linarith [(abs_le.mp (hBound w hw).1).1,lt_of_not_ge hleft]
    · apply winding_eq_zero_of_rotatedRightHalfPlane γ z (-1:ℂ)
      intro w hw
      rw [neg_mul,one_mul,Complex.neg_re,Complex.sub_re]
      linarith [(abs_le.mp (hBound w hw).1).2,lt_of_not_ge hright]
  · rw [abs_le] at hIm
    rcases not_and_or.mp hIm with hbelow | habove
    · apply winding_eq_zero_of_rotatedRightHalfPlane γ z (-Complex.I)
      intro w hw
      rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,Complex.sub_im]
      linarith [(abs_le.mp (hBound w hw).2).1,lt_of_not_ge hbelow]
    · apply winding_eq_zero_of_rotatedRightHalfPlane γ z Complex.I
      intro w hw
      rw [Complex.I_mul_re,Complex.sub_im]
      linarith [(abs_le.mp (hBound w hw).2).2,lt_of_not_ge habove]

/-- An open complex neighbourhood of a closed real segment admits an actual
positively oriented contour for every finite tuple in that segment. -/
theorem exists_admissibleContour_of_real_span {N : ℕ} (x : Fin N → ℝ) {U : Set ℂ}
    (hU : IsOpen U) {l r : ℝ} (hlr : l ≤ r)
    (hx : ∀ i, x i ∈ Icc l r) (hSpan : ∀ v ∈ Icc l r, (v : ℂ) ∈ U) :
    ∃ γ : Contour, AdmissibleContour x U γ := by
  let S : Set ℂ := Complex.ofReal '' Icc l r
  have hK : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hSU : S ⊆ U := by
    rintro _ ⟨v,hv,rfl⟩
    exact hSpan v hv
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_thickening_subset_open hU hSU
  let c := (l+r)/2
  let a := (r-l)/2+δ/4
  let b := δ/4
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hBox (z : ℂ) (hz : |z.re-c| ≤ a ∧ |z.im| ≤ b) : z ∈ U := by
    have hre := abs_le.mp hz.1
    have hreBounds : l-δ/4 ≤ z.re ∧ z.re ≤ r+δ/4 := by
      dsimp only [c,a] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    let v := max l (min r z.re)
    have hv : v ∈ Icc l r := ⟨le_max_left _ _,max_le hlr (min_le_left _ _)⟩
    have hvDistance : |z.re-v| ≤ δ/4 := by
      by_cases hleft : z.re < l
      · have he : v = l := by
          dsimp [v]
          rw [min_eq_right (hleft.le.trans hlr),max_eq_left hleft.le]
        rw [he]
        exact abs_le.mpr ⟨by linarith [hreBounds.1],by linarith⟩
      · by_cases hright : r < z.re
        · have he : v = r := by
            dsimp [v]
            rw [min_eq_left hright.le,max_eq_right hlr]
          rw [he]
          exact abs_le.mpr ⟨by linarith,by linarith [hreBounds.2]⟩
        · have he : v = z.re := by
            dsimp [v]
            rw [min_eq_right (le_of_not_gt hright),max_eq_right (le_of_not_gt hleft)]
          rw [he,sub_self,abs_zero]
          positivity
    apply hδU
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(v : ℂ),⟨v,hv,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hNorm := Complex.norm_le_abs_re_add_abs_im (z-(v:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hNorm
    have hzIm := hz.2
    dsimp only [b] at hzIm
    linarith
  let γ := positiveEllipseContour c a b
  refine ⟨γ,?_,?_,?_,?_⟩
  · intro t _
    exact hBox _ (rectangle_contains_ellipsePath c a b t ha.le hb.le)
  · intro i j v hv
    exact hSpan v ⟨(hx i).1.trans hv.1,hv.2.trans (hx j).2⟩
  · intro i
    apply winding_positiveEllipseContour_inside_real c a b ha hb
    constructor
    · dsimp [c,a]
      linarith [(hx i).1]
    · dsimp [c,a]
      linarith [(hx i).2]
  · intro z hz
    exact winding_positiveEllipseContour_outside_rectangle c a b ha.le hb.le (fun h => hz (hBox z h))

/-- Every nonempty tuple in the physical interval admits a contour in a
given open complex neighbourhood of that interval. -/
theorem exists_admissibleContour_of_real_interval {N : ℕ} (hN : 0 < N)
    {I : Interval} (x : Fin N → ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hRestricts : ∀ y ∈ I.carrier, (y : ℂ) ∈ U) (hx : ∀ i, x i ∈ I.carrier) :
    ∃ γ : Contour, AdmissibleContour x U γ := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  have hS : S.Nonempty := ⟨x ⟨0,hN⟩,Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  let l := S.min' hS
  let r := S.max' hS
  have hl : l ∈ S := S.min'_mem hS
  have hr : r ∈ S := S.max'_mem hS
  have hlr : l ≤ r := S.min'_le r hr
  have hIn (u : ℝ) (h : u ∈ S) : u ∈ I.carrier := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hx i
  apply exists_admissibleContour_of_real_span x hU hlr
  · intro i
    have hi : x i ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ _)
    exact ⟨S.min'_le _ hi,S.le_max' _ hi⟩
  · intro u hu
    apply hRestricts
    have hL := hIn l hl
    have hR := hIn r hr
    exact ⟨hL.1.trans_le (by exact_mod_cast hu.1),(show (u:EReal) ≤ (r:EReal) by
      exact_mod_cast hu.2).trans_lt hR.2⟩

/-- A density extension provides admissible contours at all positive time labels
and physical target coordinates. -/
theorem DensityExtension.exists_admissibleContours {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} (pC : DensityExtension p) {N M : ℕ} (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (times : Fin M → ℝ≥0) (ht : ∀ i, 0 < times i) :
    ∃ γ : Fin M → ℝ → Contour,
      ∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) (γ i y) := by
  classical
  have h (i : Fin M) (y : ℝ) : ∃ γ : Contour,
      y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ := by
    by_cases hy : y ∈ I.carrier
    · have hti : 0 < (times i : ℝ) := by exact_mod_cast ht i
      obtain ⟨γ,hγ⟩ := exists_admissibleContour_of_real_interval hN x
        (pC.analytic (times i) hti y hy).1
        (fun z hz => (pC.restricts (times i) hti y hy z hz).1) hx
      exact ⟨γ,fun _ => hγ⟩
    · exact ⟨positiveEllipseContour 0 1 1,fun h => (hy h).elim⟩
  choose γ hγ using h
  exact ⟨γ,hγ⟩

/-- A terminal-independent analytic region at each observation time
gives one contour for the entire finite time grid. -/
theorem DensityExtension.exists_common_admissibleContour {I : Interval} {C : Coefficients}
    {p : ScalarTransitions I C} (pC : DensityExtension p)
    (hRegion : ∀ t y, pC.region t y = pC.region t 0) {N M : ℕ} (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier)
    (times : Fin M → ℝ≥0) (ht : ∀ i, 0 < times i) :
    ∃ γ : Contour, ∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ := by
  let y₀ := x ⟨0,hN⟩
  have hy₀ : y₀ ∈ I.carrier := hx _
  let V := ⋂ i : Fin M, pC.region (times i) y₀
  have hti (i : Fin M) : 0 < (times i : ℝ) := NNReal.coe_pos.mpr (ht i)
  have hV : IsOpen V := isOpen_iInter_of_finite
    (fun i => (pC.analytic (times i) (hti i) y₀ hy₀).1)
  have hReal (z : ℝ) (hz : z ∈ I.carrier) : (z : ℂ) ∈ V :=
    mem_iInter.mpr fun i => (pC.restricts (times i) (hti i) y₀ hy₀ z hz).1
  obtain ⟨γ,hγ⟩ := exists_admissibleContour_of_real_interval hN x hV hReal hx
  refine ⟨γ,fun i y _ => ?_⟩
  have hSub : V ⊆ pC.region (times i) y := by
    intro z hz
    rw [hRegion _ y, ← hRegion _ y₀]
    exact mem_iInter.mp hz i
  exact ⟨fun t ht' => hSub (hγ.1 ht'),fun j k z hz => hSub (hγ.2.1 j k z hz),
    hγ.2.2.1,fun z hz => hγ.2.2.2 z (fun h => hz (hSub h))⟩

#print axioms DensityExtension.exists_admissibleContours
#print axioms DensityExtension.exists_common_admissibleContour

end
end ExactSolIPS
