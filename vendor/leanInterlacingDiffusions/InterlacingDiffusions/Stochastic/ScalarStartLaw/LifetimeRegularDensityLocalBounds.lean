module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRieszBounds
import Mathlib.Tactic

/-! Compact small-time envelopes for the actual Lebesgue density. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem scalarSpeedDensity_local_norm_and_increment
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l u : ℝ} (hc : c ∈ I) (hk : 0 < k) (hJ : Icc l u ⊆ I) :
    let m := scalarSpeedDensity a b c k
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
      (∀ x ∈ Icc l u, ‖m x‖ ≤ A) ∧
      ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, ‖m y-m x‖ ≤ L*‖y-x‖ := by
  let m := scalarSpeedDensity a b c k
  let m' (x : ℝ) := -((deriv a x-b x)/a x)*m x
  have hM := R.speedDensity_continuousOn hc hk
  have ha' := R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have hM' : ContinuousOn m' I :=
    (((ha'.sub R.drift).div R.diffusion.continuousOn (fun x hx => (R.positive x hx).ne')).neg).mul hM
  obtain ⟨A,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono hJ)
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM'.mono hJ)
  refine ⟨max A 0,max L 0,le_max_right _ _,le_max_right _ _,fun x hx => (hB x hx).trans (le_max_left _ _),?_⟩
  intro x hx y hy
  exact (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (R.hasDerivAt_speedDensity hc (hJ hz) hk).differentiableAt)
    (fun z hz => by rw [(R.hasDerivAt_speedDensity hc (hJ hz) hk).deriv]; exact (hL z hz).trans (le_max_left _ _))
    hx hy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k

theorem actualLifetimeRegularDensity_eq_half_time_inner (t : ℝ≥0) (x y : I) :
    p t x.val y.val = m y.val*(inner ℂ (q (t/2) x) (q (t/2) y)).re := by
  simp only [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,halfTimeRieszDensity,
    scalarSpeedWeight,indicator_of_mem y.property,actualLifetimeRieszRow_apply_inside]

theorem actualLifetimeRegularDensity_local_small_time_bounds
    {l v w u : ℝ} (hlv : l < v) (hvw : v < w) (hwu : w < u) (hJ : Icc l u ⊆ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
      let M := C/(t : ℝ)^2
      (∀ (x y : I), x.val ∈ Icc l u → y.val ∈ Icc l u → ‖p t x.val y.val‖ ≤ M) ∧
      (∀ (x x' y : I), x.val ∈ Icc l u → x'.val ∈ Icc l u → y.val ∈ Icc l u →
        ‖p t x'.val y.val-p t x.val y.val‖ ≤ M*‖x'.val-x.val‖) ∧
      ∀ (x y y' : I), x.val ∈ Icc l u → y.val ∈ Icc l u → y'.val ∈ Icc l u →
        ‖p t x.val y'.val-p t x.val y.val‖ ≤ M*‖y'.val-y.val‖ := by
  obtain ⟨A,L,hA,hL,hm,hml⟩ := scalarSpeedDensity_local_norm_and_increment R hc hk hJ
  obtain ⟨D,hD,hq,hql⟩ := actualKernelL2Riesz_local_inv_time_bounds F R hNull hc hk hlv hvw hwu hJ
  refine ⟨(A+L)*(2*D)^2,by positivity,fun t ht ht₁ => ?_⟩
  let s : ℝ≥0 := t/2
  let K := 2*D/(t : ℝ)
  have hs : 0 < s := div_pos ht (by norm_num)
  have hs₁ : s ≤ 1 := (div_le_self t.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) : (s : ℝ) ≤ (t : ℝ)).trans
    (show (t : ℝ) ≤ 1 by exact_mod_cast ht₁)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKs : D/(s : ℝ) = K := by dsimp [K,s]; ring
  have hQ (x : I) (hx : x.val ∈ Icc l u) : ‖q s x‖ ≤ K := hKs ▸ hq s hs hs₁ x hx
  have hQL (x y : I) (hx : x.val ∈ Icc l u) (hy : y.val ∈ Icc l u) :
      ‖q s y-q s x‖ ≤ K*‖y.val-x.val‖ := hKs ▸ hql s hs hs₁ x y hx hy
  have hReInner (q₁ q₂ : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
      ‖(inner ℂ q₁ q₂).re‖ ≤ ‖q₁‖*‖q₂‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hP (x y : I) : p t x.val y.val = m y.val*(inner ℂ (q s x) (q s y)).re :=
    actualLifetimeRegularDensity_eq_half_time_inner F R hNull hc hk t x y
  have hM : (A+L)*K^2 = (A+L)*(2*D)^2/(t : ℝ)^2 := by dsimp [K]; ring
  have hA₁ : A ≤ A+L := le_add_of_nonneg_right hL
  refine ⟨fun x y hx hy => ?_,fun x x' y hx hx' hy => ?_,fun x y y' hx hy hy' => ?_⟩
  · rw [hP,norm_mul,← hM]
    have hi := (hReInner (q s x) (q s y)).trans (mul_le_mul (hQ x hx) (hQ y hy) (norm_nonneg _) hK)
    exact (mul_le_mul ((hm y.val hy).trans hA₁) hi (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [hP,hP,← mul_sub,← Complex.sub_re,← inner_sub_left,norm_mul,← hM]
    have hi := (hReInner (q s x'-q s x) (q s y)).trans
      (mul_le_mul (hQL x x' hx hx') (hQ y hy) (norm_nonneg _) (by positivity))
    exact (mul_le_mul ((hm y.val hy).trans hA₁) hi (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · let d (z : I) := (inner ℂ (q s x) (q s z)).re
    have hi := (hReInner (q s x) (q s y')).trans
      (mul_le_mul (hQ x hx) (hQ y' hy') (norm_nonneg _) hK)
    have hd : ‖d y'-d y‖ ≤ K*(K*‖y'.val-y.val‖) := by
      rw [show d y'-d y = (inner ℂ (q s x) (q s y'-q s y)).re by
        simp only [d,inner_sub_right,Complex.sub_re]]
      exact (hReInner (q s x) (q s y'-q s y)).trans
        (mul_le_mul (hQ x hx) (hQL y y' hy hy') (norm_nonneg _) hK)
    rw [hP,hP,← hM]
    change ‖m y'.val*d y'-m y.val*d y‖ ≤ _
    rw [show m y'.val*d y'-m y.val*d y =
      (m y'.val-m y.val)*d y' + m y.val*(d y'-d y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (L*‖y'.val-y.val‖)*(K*K) + A*(K*(K*‖y'.val-y.val‖)) :=
        add_le_add
          (mul_le_mul (hml y.val hy y'.val hy') hi (norm_nonneg _) (by positivity))
          (mul_le_mul (hm y.val hy) hd (norm_nonneg _) hA)
      _ = _ := by ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
