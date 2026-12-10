module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityBoundaryTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCDFSideIndicator

/-! The fixed semigroup split with the speed-L² compact-side indicator
gives the true full CDF's time derivative through the reflecting wall. -/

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
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "State" => insert wall I
local notation "test" => regularWallCDFSideIndicator W R D hc hk

variable (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
  (hq : ∀ {t : ℝ≥0}, 0 < t → ∀ x ∈ insert wall I, ∀ (A : Set ℝ)
    (hA : MeasurableSet A) (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.realTimeKernel hNull R D L hb hρ hNoise t x).real A : ℂ))
  (hCont : ∀ {t : ℝ≥0}, 0 < t → ContinuousOn (q t) (insert wall I))

include G hc hk q₀ huv hEnd hq in
theorem absorbedRealCDF_eq_fixedRiesz {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ≥0} (hrt : r ≤ t) {x : ℝ} (hx : x ∈ State) (y : I) :
    let val := (inner ℂ (q r x) (S (t-r) (test y))).re
    F.absorbedRealCDF t x y.val = if isLower then val else 1-val := by
  let val := (inner ℂ (q r x) (S (t-r) (test y))).re
  have ht : 0 < t := hr.trans_le hrt
  have hC := F.absorbedRealCDF_eq_regularWall_side_law R D ⟨x,hx⟩ t y
  have hRow : κ t x = F.law ⟨x,hx⟩ t :=
    F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise _ hx
  have hp : (inner ℂ (q t x) (test y)).re =
      (κ t x).real (regularWallCDFSide isLower wall y.val) := by
    unfold regularWallCDFSideIndicator
    rw [hq ht x hx]
    exact Complex.ofReal_re _
  have hEq : (inner ℂ (q t x) (test y)).re = val := by
    have hqt := F.rieszRows_add G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
      q hq hr (t-r) hx
    rw [add_tsub_cancel_of_le hrt] at hqt
    have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk (t-r)).isSymmetric
    rw [hqt]
    exact congrArg Complex.re (hSym _ _)
  rw [← hRow, ← hp, hEq] at hC
  exact hC

include G hc hk q₀ huv hEnd hq in
private theorem absorbedRealCDF_hasDerivAt_fixedRiesz {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : (r : ℝ) < t) {x : ℝ} (hx : x ∈ State) (y : I) :
    let dt := (inner ℂ (q r x) ((deriv T (t-(r : ℝ))) (test y))).re
    HasDerivAt (fun s => F.absorbedRealCDF s.toNNReal x y.val)
      (if isLower then dt else -dt) t := by
  let val (s : ℝ) := (inner ℂ (q r x) (T (s-(r : ℝ)) (test y))).re
  let dt := (inner ℂ (q r x) ((deriv T (t-(r : ℝ))) (test y))).re
  have hVal : HasDerivAt val dt t :=
    F.hasDerivAt_realInner_l2Operator_shift R D hNull hc hk L hb hρ hNoise
      (q r x) (test y) ht
  have hRow : (fun s : ℝ => F.absorbedRealCDF s.toNNReal x y.val) =ᶠ[𝓝 t]
      fun s => if isLower then val s else 1-val s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hCase : (r : ℝ) ≤ s := (show (r : ℝ) < s from hs).le
    have hrs : r ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le (r.coe_nonneg.trans hCase)).2 hCase
    have h := F.absorbedRealCDF_eq_fixedRiesz G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd q hq hr hrs hx y
    dsimp only at h
    rw [real_toNNReal_sub_coe hCase] at h
    exact h
  change HasDerivAt (fun s => F.absorbedRealCDF s.toNNReal x y.val)
    (if isLower then dt else -dt) t
  by_cases h : isLower = true
  · rw [if_pos h]
    apply hVal.congr_of_eventuallyEq
    simpa only [if_pos h] using hRow
  · rw [if_neg h]
    have hNeg : HasDerivAt (fun s => 1-val s) (-dt) t := hVal.const_sub 1
    apply hNeg.congr_of_eventuallyEq
    simpa only [if_neg h] using hRow

include G hc hk q₀ huv hEnd hq hCont in
/-- Joint time derivative of the actual full CDF at positive times,
including reflecting starts and any mass absorbed at the opposite end. -/
theorem exists_absorbedRealCDF_joint_timeDerivative_insertWall_of_riesz :
    ∃ dt : ℝ → ℝ → I → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
        (Ioi 0 ×ˢ (State ×ˢ univ)) ∧
      ∀ t > 0, ∀ x ∈ State, ∀ y : I,
        HasDerivAt (fun s : ℝ => F.absorbedRealCDF s.toNNReal x y.val) (dt t x y) t := by
  let dt (t x : ℝ) (y : I) := deriv (fun s : ℝ => F.absorbedRealCDF s.toNNReal x y.val) t
  refine ⟨dt,?_,?_⟩
  · let f (r : ℝ≥0) (w : ℝ × ℝ × I) :=
      (inner ℂ (q r w.2.1) ((deriv T (w.1-(r : ℝ))) (test w.2.2))).re
    let formula (r : ℝ≥0) (w : ℝ × ℝ × I) := if isLower then f r w else -(f r w)
    apply continuousOn_of_positive_time_anchors (h := 1) (by norm_num) formula
    · intro r hr
      let D₀ := Ioi (1*(r : ℝ)) ×ˢ (State ×ˢ (univ : Set I))
      have hQx : ContinuousOn (fun w : ℝ × ℝ × I => q r w.2.1) D₀ :=
        (hCont hr).comp continuous_snd.fst.continuousOn (fun _ h => h.2.1)
      have hTest : Continuous (fun w : ℝ × ℝ × I => test w.2.2) :=
        (regularWallCDFSideIndicator_continuous W R D hc hk).comp continuous_snd.snd
      have hOp : ContinuousOn (fun w : ℝ × ℝ × I => deriv T (w.1-(r : ℝ))) D₀ :=
        (F.l2Operator_deriv_continuousOn hNull R D L hb hρ hNoise hc hk).comp
          (continuous_fst.sub continuous_const).continuousOn (fun _ h =>
            sub_pos.mpr (by simpa only [one_mul] using (show 1*(r : ℝ) < _ from h.1)))
      have hf : ContinuousOn (f r) D₀ :=
        Complex.continuous_re.comp_continuousOn (hQx.inner (hOp.clm_apply hTest.continuousOn))
      by_cases h : isLower = true
      · simpa only [formula,if_pos h] using hf
      · have hNeg : ContinuousOn (fun w : ℝ × ℝ × I => -(f r w)) D₀ := hf.neg
        simpa only [formula,if_neg h] using hNeg
    · intro r hr w hw
      have ht : (r : ℝ) < w.1 := by
        simpa only [one_mul] using (show 1*(r : ℝ) < w.1 from hw.1)
      exact (F.absorbedRealCDF_hasDerivAt_fixedRiesz G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd q hq hr ht hw.2.1 w.2.2).deriv
  · intro t ht x hx y
    let r := (t/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
    have hrt : (r : ℝ) < t := by
      rw [show (r : ℝ) = t/2 from Real.coe_toNNReal _ (by positivity)]
      linarith
    exact (F.absorbedRealCDF_hasDerivAt_fixedRiesz G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd q hq hr hrt hx y).differentiableAt.hasDerivAt

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
