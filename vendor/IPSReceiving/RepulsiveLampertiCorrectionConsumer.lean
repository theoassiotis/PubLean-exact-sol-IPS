import InterlacingDiffusions.Analysis.ScalarLamperti
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! On a compact positive chart, subtract the reciprocal transformed gap
from the Lamperti transform of the physical pair force. The remaining
quotient uses integral averages with positive denominator on the chart. -/

open Set MeasureTheory
open InterlacingDiffusions
open scoped Interval NNReal

noncomputable section

namespace ExactSolIPS

/-- Average slope along the real segment from `x` to `y`. -/
def lampertiAverageSlope (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv φ (x + t * (y - x))

/-- Taylor integral giving the second-order part of the same segment. -/
def lampertiAverageCurvature (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv φ) (x + t * (y - x))

/-- The exact reciprocal-gap decomposition on a compact positive chart.
The correction gives a formula on the diagonal as well. -/
theorem lampertiPairForce_eq_reciprocal_add_correction
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hChart : Icc l u ⊆ I)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    let φ := scalarLampertiPrimitive a c
    0 < lampertiAverageSlope φ x y ∧
    (x ≠ y → Real.sqrt (2*a x)/(x-y) = (φ x-φ y)⁻¹ -
      Real.sqrt (2*a x)*lampertiAverageCurvature φ x y/lampertiAverageSlope φ x y) := by
  intro φ
  let s (t : ℝ) := x+t*(y-x)
  let f (t : ℝ) := deriv φ (s t)
  let g (t : ℝ) := (1-t) * deriv (deriv φ) (s t)
  let m := lampertiAverageSlope φ x y
  let n := lampertiAverageCurvature φ x y
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) : s t ∈ I := by
    apply hChart
    have h := convex_Icc l u hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [smul_eq_mul,s]
    ring
  have hφ : ContDiffOn ℝ 2 φ I := R.lampertiPrimitive_contDiffOn hc
  have hφ' : ContDiffOn ℝ 1 (deriv φ) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen R.isOpen).mp hφ |>.2.2
  have hs : Continuous s := continuous_const.add (continuous_id.mul continuous_const)
  have hf : ContinuousOn f (Icc 0 1) := hφ'.continuousOn.comp hs.continuousOn hseg
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul
      ((hφ'.continuousOn_deriv_of_isOpen R.isOpen le_rfl).comp hs.continuousOn hseg)
  have hfi : IntervalIntegrable f volume 0 1 :=
    (by simpa only [uIcc_of_le h01] using hf : ContinuousOn f (uIcc 0 1)).intervalIntegrable
  have hgi : IntervalIntegrable g volume 0 1 :=
    (by simpa only [uIcc_of_le h01] using hg : ContinuousOn g (uIcc 0 1)).intervalIntegrable
  have hsd (t : ℝ) : HasDerivAt s (y-x) t := by
    exact (((hasDerivAt_id t).mul_const (y-x)).const_add x).congr_deriv (by simp)
  have hs0 : s 0 = x := by simp [s]
  have hs1 : s 1 = y := by dsimp [s]; ring
  have hFirst : (y-x)*m = φ y-φ x := by
    change (y-x)*(∫ t in (0:ℝ)..1, f t) = _
    rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := φ ∘ s) (f' := fun t => (y-x)*f t)
      (fun t ht => by
        have hst := hseg t (uIcc_of_le h01 ▸ ht)
        have hd := ((R.hasDerivAt_lampertiPrimitive hc hst).congr_deriv
          ((R.hasDerivAt_lampertiPrimitive hc hst).deriv.symm)).comp t (hsd t)
        exact hd.congr_deriv (mul_comm _ _)) (hfi.const_mul (y-x))
    simpa only [Function.comp_apply,hs0,hs1] using h
  have hSecond : m = deriv φ x+(y-x)*n := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1-t)*f t) (f' := fun t => - f t+(y-x)*g t)
      (fun t ht => by
        have hst := hseg t (uIcc_of_le h01 ▸ ht)
        have hD := ((hφ'.differentiableOn (by norm_num)).differentiableAt
          (R.isOpen.mem_nhds hst)).hasDerivAt.comp t (hsd t)
        have hOne : HasDerivAt (fun t : ℝ => 1-t) (-1) t :=
          (hasDerivAt_id t).const_sub 1
        refine (hOne.mul hD).congr_deriv ?_
        dsimp [f,g]
        ring) (hfi.neg.add (hgi.const_mul (y-x)))
    change (∫ t in (0:ℝ)..1, (-f) t + (y-x)*g t) = _ at h
    rw [intervalIntegral.integral_add hfi.neg (hgi.const_mul (y-x))] at h
    change (∫ t in (0 : ℝ)..1, -f t) + (∫ t in (0 : ℝ)..1, (y-x)*g t) = _ at h
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at h
    simp only [sub_self,zero_mul,sub_zero,one_mul,zero_sub] at h
    have hf0 : f 0 = deriv φ x := by simp [f,s]
    change -(m)+(y-x)*n = - f 0 at h
    rw [hf0] at h
    linarith only [h]
  have hLower (z : ℝ) (hz : z ∈ I) : 0 < deriv φ z := by
    rw [(R.hasDerivAt_lampertiPrimitive hc hz).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hz)))
  have hm : 0 < m := by
    obtain ⟨t,ht,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMinOn
      ⟨0,le_rfl,h01⟩ hf
    have htpos : 0 < f t := hLower (s t) (hseg t ht)
    have hComp := intervalIntegral.integral_mono_on (μ := volume) h01
      (intervalIntegrable_const (c := f t)) hfi (fun z hz => hMin hz)
    have hBound : f t ≤ m := by simpa [m,lampertiAverageSlope,f,s] using hComp
    exact htpos.trans_le hBound
  refine ⟨hm,fun hxy => ?_⟩
  have hGap : φ x-φ y = (x-y)*m := by linarith only [hFirst]
  have hNormalize : Real.sqrt (2*a x)*deriv φ x = 1 := by
    rw [mul_comm]
    exact R.lampertiPrimitive_normalizes_noise hc (hChart hx)
  have hDiff : x-y ≠ 0 := sub_ne_zero.mpr hxy
  change _ = _ - Real.sqrt (2*a x)*n/m
  have hAux : Real.sqrt (2*a x)*m = 1+(y-x)*(Real.sqrt (2*a x)*n) := by
    rw [hSecond,mul_add,hNormalize]
    ring
  rw [hGap]
  field_simp [hDiff,hm.ne']
  linarith only [hAux]

private theorem weightedSegmentAverage_lipschitzOnWith
    {f w : ℝ → ℝ} {l u : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc l u)) (hw : ContinuousOn w (Icc 0 1))
    (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1) :
    LipschitzOnWith L (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, w t * f (p.1+t*(p.2-p.1)))
      (Icc l u ×ˢ Icc l u) := by
  let s (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1+t*(p.2-p.1)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hs (p : ℝ × ℝ) (hp : p ∈ Icc l u ×ˢ Icc l u) (t : ℝ) (ht : t ∈ Icc 0 1) :
      s p t ∈ Icc l u := by
    have h := convex_Icc l u hp.1 hp.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [smul_eq_mul,s]
    ring
  have hInt (p : ℝ × ℝ) (hp : p ∈ Icc l u ×ˢ Icc l u) :
      IntervalIntegrable (fun t => w t*f (s p t)) volume 0 1 := by
    have hsc : Continuous (s p) := continuous_const.add (continuous_id.mul continuous_const)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h01]
    have hCont : ContinuousOn (fun t => f (s p t)) (Icc 0 1) :=
      hf.continuousOn.comp hsc.continuousOn (hs p hp)
    change ContinuousOn (w * (fun t => f (s p t))) (Icc 0 1)
    exact hw.mul hCont
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  change dist (∫ t in (0 : ℝ)..1, w t * f (s p t)) (∫ t in (0 : ℝ)..1, w t * f (s q t)) ≤ _
  rw [Real.dist_eq,← intervalIntegral.integral_sub (hInt p hp) (hInt q hq),← Real.norm_eq_abs]
  have hBound (t : ℝ) (ht : t ∈ Icc 0 1) : dist (s p t) (s q t) ≤ dist p q := by
    have hFirst : |p.1-q.1| ≤ dist p q := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_left _ _
    have hSecond : |p.2-q.2| ≤ dist p q := by rw [← Real.dist_eq,Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq,show s p t - s q t = (1-t)*(p.1-q.1)+t*(p.2-q.2) by dsimp [s]; ring]
    calc
      _ ≤ |(1-t)*(p.1-q.1)| + |t*(p.2-q.2)| := abs_add_le _ _
      _ = (1-t)*|p.1-q.1|+t*|p.2-q.2| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-t)*dist p q+t*dist p q := add_le_add
        (mul_le_mul_of_nonneg_left hFirst (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hSecond ht.1)
      _ = dist p q := by ring
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (1:ℝ)) (C := (L:ℝ)*dist p q)
    (f := fun t => w t*f (s p t)-w t*f (s q t)) (fun t ht => by
      have ht' : t ∈ Icc 0 1 := (uIcc_of_le h01) ▸ uIoc_subset_uIcc ht
      have hL := hf.dist_le_mul (s p t) (hs p hp t ht') (s q t) (hs q hq t ht')
      rw [Real.norm_eq_abs,← mul_sub,abs_mul]
      calc
        _ ≤ 1*|f (s p t)-f (s q t)| := mul_le_mul_of_nonneg_right (hw₁ t ht') (abs_nonneg _)
        _ = dist (f (s p t)) (f (s q t)) := by rw [Real.dist_eq,one_mul]
        _ ≤ (L:ℝ)*dist p q := hL.trans (mul_le_mul_of_nonneg_left (hBound t ht') L.coe_nonneg))
  simpa only [sub_zero,abs_one,mul_one] using hNorm

/-- The two coefficient averages preserve a Lipschitz bound of their
integrands across the diagonal of a compact chart. -/
theorem lampertiAverageSlope_curvature_lipschitzOnWith {φ : ℝ → ℝ} {l u : ℝ}
    {L₁ L₂ : ℝ≥0} (h₁ : LipschitzOnWith L₁ (deriv φ) (Icc l u))
    (h₂ : LipschitzOnWith L₂ (deriv (deriv φ)) (Icc l u)) :
    LipschitzOnWith L₁ (fun p : ℝ × ℝ => lampertiAverageSlope φ p.1 p.2) (Icc l u ×ˢ Icc l u) ∧
    LipschitzOnWith L₂ (fun p : ℝ × ℝ => lampertiAverageCurvature φ p.1 p.2) (Icc l u ×ˢ Icc l u) := by
  refine ⟨?_,?_⟩
  · simpa only [one_mul,lampertiAverageSlope] using
      weightedSegmentAverage_lipschitzOnWith h₁ (w := fun _ => 1) continuousOn_const (by simp)
  · apply weightedSegmentAverage_lipschitzOnWith h₂ (continuous_const.sub continuous_id).continuousOn
    intro t ht
    change |1-t| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_self _ ht.1

private theorem exists_lipschitzOnWith_real_mul {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f g : E → ℝ} {F G : ℝ≥0} (hs : IsCompact s)
    (hf : LipschitzOnWith F f s) (hg : LipschitzOnWith G g s) :
    ∃ L, LipschitzOnWith L (fun x => f x*g x) s := by
  obtain ⟨Bf,hBf⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Bg,hBg⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨Bf.toNNReal*G+F*Bg.toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hfx : |f x| ≤ (Bf.toNNReal : ℝ) := (Real.norm_eq_abs _ ▸ hBf x hx).trans (Real.le_coe_toNNReal _)
  have hgy : |g y| ≤ (Bg.toNNReal : ℝ) := (Real.norm_eq_abs _ ▸ hBg y hy).trans (Real.le_coe_toNNReal _)
  have hdf := hf.dist_le_mul x hx y hy
  have hdg := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hdf hdg ⊢
  rw [show f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
  calc
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ (Bf.toNNReal:ℝ)*((G:ℝ)*dist x y)+((F:ℝ)*dist x y)*(Bg.toNNReal:ℝ) :=
      add_le_add (mul_le_mul hfx hdg (abs_nonneg _) (NNReal.coe_nonneg _))
        (mul_le_mul hdf hgy (abs_nonneg _) (mul_nonneg F.coe_nonneg dist_nonneg))
    _ = _ := by push_cast; ring

private theorem exists_lipschitzOnWith_real_inv {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {g : E → ℝ} {G : ℝ≥0} (hs : IsCompact s) (hne : s.Nonempty)
    (hg : LipschitzOnWith G g s) (hpos : ∀ x ∈ s, 0 < g x) :
    ∃ L, LipschitzOnWith L (fun x => (g x)⁻¹) s := by
  obtain ⟨p,hp,hMin⟩ := hs.exists_isMinOn hne hg.continuousOn
  let c : ℝ≥0 := ⟨g p,(hpos p hp).le⟩
  have hc : 0 < (c:ℝ) := hpos p hp
  refine ⟨G/(c*c),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hxy : 0 < g x*g y := mul_pos (hpos x hx) (hpos y hy)
  have hmul : (c:ℝ)*(c:ℝ) ≤ g x*g y :=
    mul_le_mul (hMin hx) (hMin hy) hc.le (hpos x hx).le
  have hD := hg.dist_le_mul y hy x hx
  rw [Real.dist_eq,dist_comm y x] at hD
  rw [Real.dist_eq,show (g x)⁻¹-(g y)⁻¹ = (g y-g x)/(g x*g y) by
    field_simp [(hpos x hx).ne',(hpos y hy).ne'] ]
  rw [abs_div,abs_of_pos hxy]
  calc
    _ ≤ |g y-g x|/((c:ℝ)*(c:ℝ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hc) hmul
    _ ≤ ((G:ℝ)*dist x y)/((c:ℝ)*(c:ℝ)) := div_le_div_of_nonneg_right hD (mul_nonneg hc.le hc.le)
    _ = _ := by push_cast; ring

/-- The pair correction is Lipschitz across the diagonal on every compact
positive chart when the diffusion coefficient is twice continuously
differentiable. This includes the polynomial coefficient in (25). -/
theorem exists_lipschitzOnWith_lampertiPairCorrection
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (ha : ContDiffOn ℝ 2 a I) {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u)
    (hChart : Icc l u ⊆ I) :
    let φ := scalarLampertiPrimitive a c
    ∃ L, LipschitzOnWith L (fun p : ℝ × ℝ =>
      -(Real.sqrt (2*a p.1)*lampertiAverageCurvature φ p.1 p.2)/lampertiAverageSlope φ p.1 p.2)
      (Icc l u ×ˢ Icc l u) := by
  intro φ
  let σ : ℝ → ℝ := fun z => Real.sqrt (2*a z)
  have hσ : ContDiffOn ℝ 2 σ I := ContDiffOn.sqrt (contDiffOn_const.mul ha)
    (fun z hz => (mul_pos (by norm_num) (R.positive z hz)).ne')
  have hφ' : ContDiffOn ℝ 2 (deriv φ) I := by
    apply (hσ.inv fun z hz => (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hz))).ne').congr
    intro z hz
    exact (R.hasDerivAt_lampertiPrimitive hc hz).deriv
  have hφ'' : ContDiffOn ℝ 1 (deriv (deriv φ)) I := hφ'.deriv_of_isOpen R.isOpen (by norm_num)
  obtain ⟨D,hD⟩ := (hσ.mono hChart).exists_lipschitzOnWith (by norm_num) (convex_Icc l u) isCompact_Icc
  obtain ⟨D₁,hD₁⟩ := (hφ'.mono hChart).exists_lipschitzOnWith (by norm_num) (convex_Icc l u) isCompact_Icc
  obtain ⟨D₂,hD₂⟩ := (hφ''.mono hChart).exists_lipschitzOnWith (by norm_num) (convex_Icc l u) isCompact_Icc
  obtain ⟨hSlope,hCurve⟩ := lampertiAverageSlope_curvature_lipschitzOnWith hD₁ hD₂
  let S := Icc l u ×ˢ Icc l u
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS₀ : S.Nonempty := ⟨(l,l),⟨le_rfl,hlu⟩,⟨le_rfl,hlu⟩⟩
  have hLift : LipschitzOnWith D (fun p : ℝ × ℝ => σ p.1) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have hDist : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact (hD.dist_le_mul p.1 hp.1 q.1 hq.1).trans
      (mul_le_mul_of_nonneg_left hDist D.coe_nonneg)
  obtain ⟨D₃,hD₃⟩ := exists_lipschitzOnWith_real_mul hS hLift hCurve
  obtain ⟨D₄,hD₄⟩ := exists_lipschitzOnWith_real_inv hS hS₀ hSlope
    (fun p hp => (lampertiPairForce_eq_reciprocal_add_correction R hc hChart hp.1 hp.2).1)
  obtain ⟨L,hL⟩ := exists_lipschitzOnWith_real_mul hS hD₃ hD₄
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  change dist (-(σ p.1*lampertiAverageCurvature φ p.1 p.2)/lampertiAverageSlope φ p.1 p.2)
    (-(σ q.1*lampertiAverageCurvature φ q.1 q.2)/lampertiAverageSlope φ q.1 q.2) ≤ _
  rw [neg_div,neg_div,dist_neg_neg,div_eq_mul_inv,div_eq_mul_inv]
  exact hL.dist_le_mul p hp q hq

#print axioms lampertiPairForce_eq_reciprocal_add_correction
#print axioms lampertiAverageSlope_curvature_lipschitzOnWith
#print axioms exists_lipschitzOnWith_lampertiPairCorrection

end ExactSolIPS
