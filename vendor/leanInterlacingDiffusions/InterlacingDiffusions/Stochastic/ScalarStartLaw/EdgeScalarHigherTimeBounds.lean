module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarDensityTimeJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelRieszBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityLocalBounds
import Mathlib.Tactic

/-! Actual compact inverse-time envelopes for all finite time derivatives of
scalar density rows. No higher spatial coefficient regularity is required. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem edgeHigher_speedDensity_local_norm_and_increment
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
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "H" => Lp ℂ 2 (scalarSpeedMeasure a b I c k)
local notation "T" => (fun r : ℝ => actualLifetimeL2Operator F R
  (fun N _ hN => hNull N hN) hc hk (Real.toNNReal r))
local notation "q" => actualKernelL2Riesz F R hNull hc hk
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "m" => scalarSpeedDensity a b c k

def edgeHigherTimeFactor (n : ℕ) : ℝ := if n=0 then 1 else (2*(n:ℝ))^n

lemma edgeHigherTimeFactor_nonneg (n : ℕ) : 0≤edgeHigherTimeFactor n := by
  unfold edgeHigherTimeFactor
  split <;> positivity

/-- Includes derivative order zero using the actual semigroup contraction. -/
theorem edgeHigher_operator_half_time_bound (n : ℕ) {t : ℝ} (ht : 0<t) :
    ‖iteratedDeriv n T (t/2)‖ ≤ edgeHigherTimeFactor n/t^n := by
  by_cases hn : n=0
  · subst n
    simp only [iteratedDeriv_zero,edgeHigherTimeFactor,pow_zero,div_one]
    exact actualLifetimeL2Operator_opNorm_le F R (fun N _ hN => hNull N hN) hc hk _
  · have hh := actualLifetimeL2Operator_iteratedDeriv_norm_le F R
      (fun N _ hN => hNull N hN) hc hk (Nat.pos_of_ne_zero hn) (half_pos ht)
    calc
      _ ≤ ((n:ℝ)/(t/2))^n := hh
      _ = _ := by
        rw [show (n:ℝ)/(t/2)=(2*(n:ℝ))/t by ring,div_pow,edgeHigherTimeFactor,ite_eq_right hn]

/-- Every actual time derivative has compact inverse-power value and spatial
increment bounds; the exponent is its time order plus two. -/
theorem actualLifetimeRegularDensityReal_timeJet_local_small_time_bounds
    (n : ℕ) {l v w u : ℝ} (hlv : l<v) (hvw : v<w) (hwu : w<u) (hJ : Icc l u⊆I) :
    ∃ C : ℝ,0≤C ∧ ∀ t : ℝ≥0,0<t → t≤1 →
      let U (x y : I) := iteratedDeriv n (fun r => p r x.val y.val) (t:ℝ)
      let M := C/(t:ℝ)^(n+2)
      (∀x y : I,x.val∈Icc l u → y.val∈Icc l u → ‖U x y‖≤M) ∧
      (∀x x' y : I,x.val∈Icc l u → x'.val∈Icc l u → y.val∈Icc l u →
        ‖U x' y-U x y‖≤M*‖x'.val-x.val‖) ∧
      (∀x y y' : I,x.val∈Icc l u → y.val∈Icc l u → y'.val∈Icc l u →
        ‖U x y'-U x y‖≤M*‖y'.val-y.val‖) := by
  obtain ⟨A,L,hA,hL,hm,hml⟩ := edgeHigher_speedDensity_local_norm_and_increment R hc hk hJ
  obtain ⟨D,hD,hq,hql⟩ := actualKernelL2Riesz_local_inv_time_bounds F R hNull hc hk hlv hvw hwu hJ
  have hFactor := edgeHigherTimeFactor_nonneg n
  refine ⟨(A+L)*(4*D)^2*edgeHigherTimeFactor n,by positivity,fun t ht ht1 => ?_⟩
  let s : ℝ≥0 := t/4
  let K := 4*D/(t:ℝ)
  let J := edgeHigherTimeFactor n/(t:ℝ)^n
  let Q := iteratedDeriv n T ((t:ℝ)/2)
  have htR : 0<(t:ℝ) := NNReal.coe_pos.mpr ht
  have hs : 0<s := div_pos ht (by norm_num)
  have hs1 : s≤1 := by dsimp [s]; exact (div_le_self t.coe_nonneg (by norm_num : (1:ℝ)≤4)).trans (by exact_mod_cast ht1)
  have hKs : D/(s:ℝ)=K := by dsimp [s,K]; ring
  have hK : 0≤K := by dsimp [K]; positivity
  have hJ0 : 0≤J := div_nonneg (edgeHigherTimeFactor_nonneg n) (pow_nonneg htR.le _)
  have hQ : ‖Q‖≤J := edgeHigher_operator_half_time_bound F R hNull hc hk n htR
  have hqB (x : I) (hx : x.val∈Icc l u) : ‖q s x‖≤K := hKs ▸ hq s hs hs1 x hx
  have hqL (x y : I) (hx : x.val∈Icc l u) (hy : y.val∈Icc l u) :
      ‖q s y-q s x‖≤K*‖y.val-x.val‖ := hKs ▸ hql s hs hs1 x y hx hy
  have hi (a₁ a₂ : H) : ‖(inner ℂ a₁ (Q a₂)).re‖≤‖a₁‖*(J*‖a₂‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left ((Q.le_opNorm a₂).trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) (norm_nonneg _)))
  let U (x y : I) := iteratedDeriv n (fun r => p r x.val y.val) (t:ℝ)
  have hP (x y : I) : U x y=m y.val*(inner ℂ (q s x) (Q (q s y))).re := by
    have hst : 2*(s:ℝ)<(t:ℝ) := by dsimp [s]; linarith
    have he := actualLifetimeRegularDensityReal_iteratedDeriv_eq_anchor F R hNull hc hk n hs hst x y
    have htEq : (t:ℝ)-2*(s:ℝ)=(t:ℝ)/2 := by dsimp [s]; ring
    simpa only [U,Q,htEq] using he
  have hM : (A+L)*K^2*J=(A+L)*(4*D)^2*edgeHigherTimeFactor n/(t:ℝ)^(n+2) := by
    dsimp [K,J]
    rw [pow_add]
    ring
  have hA1 : A≤A+L := le_add_of_nonneg_right hL
  refine ⟨fun x y hx hy => ?_,fun x x' y hx hx' hy => ?_,fun x y y' hx hy hy' => ?_⟩
  · change ‖U x y‖≤_
    rw [hP,norm_mul,← hM]
    have hh := (hi (q s x) (q s y)).trans
      (mul_le_mul (hqB x hx) (mul_le_mul_of_nonneg_left (hqB y hy) hJ0)
        (by positivity) hK)
    exact (mul_le_mul ((hm y.val hy).trans hA1) hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · change ‖U x' y-U x y‖≤_
    rw [hP,hP,← mul_sub,← Complex.sub_re,← inner_sub_left,norm_mul,← hM]
    have hh := (hi (q s x'-q s x) (q s y)).trans
      (mul_le_mul (hqL x x' hx hx') (mul_le_mul_of_nonneg_left (hqB y hy) hJ0)
        (by positivity) (by positivity))
    exact (mul_le_mul ((hm y.val hy).trans hA1) hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · change ‖U x y'-U x y‖≤_
    let d (z : I) := (inner ℂ (q s x) (Q (q s z))).re
    have hi' := (hi (q s x) (q s y')).trans
      (mul_le_mul (hqB x hx) (mul_le_mul_of_nonneg_left (hqB y' hy') hJ0) (by positivity) hK)
    have hd : ‖d y'-d y‖≤K*(J*(K*‖y'.val-y.val‖)) := by
      rw [show d y'-d y=(inner ℂ (q s x) (Q (q s y'-q s y))).re by
        simp only [d,map_sub,inner_sub_right,Complex.sub_re]]
      exact (hi (q s x) (q s y'-q s y)).trans
        (mul_le_mul (hqB x hx) (mul_le_mul_of_nonneg_left (hqL y y' hy hy') hJ0) (by positivity) hK)
    rw [hP,hP,← hM]
    change ‖m y'.val*d y'-m y.val*d y‖≤_
    rw [show m y'.val*d y'-m y.val*d y=(m y'.val-m y.val)*d y'+m y.val*(d y'-d y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (L*‖y'.val-y.val‖)*(K*(J*K))+A*(K*(J*(K*‖y'.val-y.val‖))) :=
        add_le_add (mul_le_mul (hml y.val hy y'.val hy') hi' (norm_nonneg _) (by positivity))
          (mul_le_mul (hm y.val hy) hd (norm_nonneg _) hA)
      _ = _ := by ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
