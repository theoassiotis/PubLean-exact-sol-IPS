module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelRieszRepresentation

/-! The fixed positive-time semigroup split gives the actual continued
density's joint time derivative through the reflecting wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "m" => scalarSpeedDensity a b c k
local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "State" => insert wall I

variable (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
  (hq : ∀ {t : ℝ≥0}, 0 < t → ∀ x ∈ insert wall I, ∀ (A : Set ℝ)
    (hA : MeasurableSet A) (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.realTimeKernel hNull R D L hb hρ hNoise t x).real A : ℂ))
  (hCont : ∀ {t : ℝ≥0}, 0 < t → ContinuousOn (q t) (insert wall I))

include hc hk in
/-- A fixed pair of speed-L² vectors differentiates through the
positive-time scalar semigroup. -/
theorem hasDerivAt_realInner_l2Operator_shift (v w : H) {d t : ℝ} (ht : d < t) :
    HasDerivAt (fun s => (inner ℂ v (T (s-d) w)).re)
      (inner ℂ v ((deriv T (t-d)) w)).re t := by
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H w).restrictScalars ℝ
  let pair : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have hd := F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc hk (sub_pos.mpr ht)
  have hs : HasDerivAt (fun s : ℝ => s-d) 1 t := (hasDerivAt_id t).sub_const d
  have hTrans : HasDerivAt (fun s : ℝ => T (s-d)) (deriv T (t-d)) t := by
    simpa only [Function.comp_def,one_smul] using hd.scomp t hs
  exact (pair.comp ev).hasFDerivAt.comp_hasDerivAt t hTrans

theorem real_toNNReal_sub_coe {t : ℝ} {r : ℝ≥0} (h : (r : ℝ) ≤ t) :
    t.toNNReal - r = (t-(r : ℝ)).toNNReal := by
  apply NNReal.eq
  have ht : 0 ≤ t := r.coe_nonneg.trans h
  have hle : r ≤ t.toNNReal := (Real.le_toNNReal_iff_coe_le ht).2 h
  rw [NNReal.coe_sub hle, Real.coe_toNNReal t ht, Real.coe_toNNReal _ (sub_nonneg.mpr h)]

include G hc hk q₀ huv hEnd hq hCont in
private theorem averagedDensity_hasDerivAt_fixedRiesz {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : 2 * (r : ℝ) < t) {x : ℝ} (hx : x ∈ State) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun s => p s.toNNReal u v x y)
      (m y * (inner ℂ (q r x) ((deriv T (t-2*(r : ℝ))) (q r y))).re) t := by
  have hStep := (F.hasDerivAt_realInner_l2Operator_shift R D hNull hc hk L hb hρ hNoise
    (q r x) (q r y) ht).const_mul (m y)
  apply hStep.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hsReal : 2*(r : ℝ) < s := hs
  have hS0 : 0 ≤ s := (mul_nonneg (by norm_num) r.coe_nonneg).trans hsReal.le
  have hAnchor : r ≤ s.toNNReal / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).2
    change ((r : ℝ)*2 : ℝ) ≤ (s.toNNReal : ℝ)
    rw [Real.coe_toNNReal s hS0,mul_comm]
    exact hsReal.le
  have hRow := F.averagedDensity_eq_fixedRiesz G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd q hq hCont hr hAnchor hx hy
  rw [real_toNNReal_sub_coe (r := 2*r) (by simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using hsReal.le)] at hRow
  exact hRow

/-- A cover by positive-time domains after a fixed elapsed anchor transfers
joint continuity of the local formulas to the whole positive-time domain. -/
theorem continuousOn_of_positive_time_anchors {Z : Type*} [TopologicalSpace Z]
    {X : Set ℝ} {h : ℝ} (hh : 0 < h) {f : ℝ × ℝ × Z → ℝ}
    (formula : ℝ≥0 → ℝ × ℝ × Z → ℝ)
    (hF : ∀ r : ℝ≥0, 0 < r → ContinuousOn (formula r) (Ioi (h * (r : ℝ)) ×ˢ (X ×ˢ univ)))
    (hEq : ∀ r : ℝ≥0, 0 < r → EqOn f (formula r) (Ioi (h * (r : ℝ)) ×ˢ (X ×ˢ univ))) :
    ContinuousOn f (Ioi 0 ×ˢ (X ×ˢ univ)) := by
  apply continuousOn_of_locally_continuousOn
  intro z hz
  let r := (z.1 / (h+1)).toNNReal
  have hD : 0 < h+1 := by linarith
  have hr0 : 0 < z.1/(h+1) := div_pos hz.1 hD
  have hr : 0 < r := Real.toNNReal_pos.mpr hr0
  have hrR : (r : ℝ) = z.1 / (h+1) := Real.coe_toNNReal _ hr0.le
  have hlt : h*(r : ℝ) < z.1 := by
    rw [hrR, mul_div, div_lt_iff₀ hD]
    nlinarith only [show 0 < z.1 from hz.1]
  let U : Set (ℝ × ℝ × Z) := Prod.fst ⁻¹' Ioi (h*(r : ℝ))
  refine ⟨U,isOpen_Ioi.preimage continuous_fst,hlt,?_⟩
  exact ((hF r hr).congr (hEq r hr)).mono
    (fun _ hz' => ⟨hz'.2,hz'.1.2⟩)

include G hc hk q₀ huv hEnd hq hCont in
/-- The actual density has a genuine time derivative at every positive time,
jointly continuous in time, the half-closed physical start, and an
interior terminal point. -/
theorem exists_averagedDensity_joint_timeDerivative_insertWall_of_riesz :
    ∃ dt : ℝ → ℝ → I → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
        (Ioi 0 ×ˢ (State ×ˢ univ)) ∧
      ∀ t > 0, ∀ x ∈ State, ∀ y : I,
        HasDerivAt (fun s => p s.toNNReal u v x y.val) (dt t x y) t := by
  let dt (t x : ℝ) (y : I) := deriv (fun s : ℝ => p s.toNNReal u v x y.val) t
  refine ⟨dt,?_,?_⟩
  · let formula (r : ℝ≥0) (w : ℝ × ℝ × I) :=
      m w.2.2.val * (inner ℂ (q r w.2.1) ((deriv T (w.1-2*(r : ℝ))) (q r w.2.2.val))).re
    apply continuousOn_of_positive_time_anchors (h := 2) (by norm_num) formula
    · intro r hr
      let D₀ := Ioi (2*(r : ℝ)) ×ˢ (State ×ˢ (univ : Set I))
      have hQx : ContinuousOn (fun w : ℝ × ℝ × I => q r w.2.1) D₀ :=
        (hCont hr).comp continuous_snd.fst.continuousOn (fun _ h => h.2.1)
      have hQy : ContinuousOn (fun w : ℝ × ℝ × I => q r w.2.2.val) D₀ :=
        (hCont hr).comp (continuous_subtype_val.comp continuous_snd.snd).continuousOn
          (fun w _ => mem_insert_of_mem wall w.2.2.property)
      have hM : ContinuousOn (fun w : ℝ × ℝ × I => m w.2.2.val) D₀ :=
        (R.speedDensity_continuousOn hc hk).comp
          (continuous_subtype_val.comp continuous_snd.snd).continuousOn (fun w _ => w.2.2.property)
      have hOp : ContinuousOn (fun w : ℝ × ℝ × I => deriv T (w.1-2*(r : ℝ))) D₀ :=
        (F.l2Operator_deriv_continuousOn hNull R D L hb hρ hNoise hc hk).comp
          (continuous_fst.sub continuous_const).continuousOn (fun _ h => sub_pos.mpr h.1)
      exact hM.mul (Complex.continuous_re.comp_continuousOn (hQx.inner (hOp.clm_apply hQy)))
    · intro r hr w hw
      exact (F.averagedDensity_hasDerivAt_fixedRiesz G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd q hq hCont hr hw.1 hw.2.1 w.2.2.property).deriv
  · intro t ht x hx y
    let r := (t/3).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
    have hrt : 2*(r : ℝ) < t := by
      rw [show (r : ℝ) = t/3 from Real.coe_toNNReal _ (by positivity)]
      linarith
    exact (F.averagedDensity_hasDerivAt_fixedRiesz G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd q hq hCont hr hrt hx y.property).differentiableAt.hasDerivAt

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
