module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCompactKernelAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RieszKernelIdentity
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise representations of the literal one-wall density using actual
speed-L² evaluations. The source start may be the reflecting wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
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
local notation "State" => insert wall I

variable (q : ℝ≥0 → ℝ → Lp ℂ 2 (scalarSpeedMeasure a b I c k))
  (hq : ∀ {t : ℝ≥0}, 0 < t → ∀ x ∈ insert wall I, ∀ (A : Set ℝ)
    (hA : MeasurableSet A) (hνA : scalarSpeedMeasure a b I c k A ≠ ∞),
    inner ℂ (q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) =
      ((F.realTimeKernel hNull R D L hb hρ hNoise t x).real A : ℂ))
  (hCont : ∀ {t : ℝ≥0}, 0 < t → ContinuousOn (q t) (insert wall I))

include G hc hk q₀ huv hEnd in
private theorem realTimeKernel_absolutelyContinuous_speed_all {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) : κ t x ≪ ν := by
  by_cases hx : x ∈ State
  · exact F.realTimeKernel_absolutelyContinuous_speed_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx
  · change F.realStartKernel hNull R D L hb hρ hNoise (x,t) ≪ _
    rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hNoise _ hx]
    exact Measure.AbsolutelyContinuous.zero _

include G hc hk q₀ huv hEnd hq in
/-- Every actual positive-time Riesz row evolves by the original
self-adjoint elapsed operator, including the physical starting endpoint. -/
theorem rieszRows_add {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) {x : ℝ} (hx : x ∈ State) :
    q (r+s) x = S s (q r x) := by
  have hrs : 0 < r+s := hr.trans_le (le_add_of_nonneg_right s.coe_nonneg)
  have hACr := F.realTimeKernel_absolutelyContinuous_speed_all G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd hr x
  have hACrs := F.realTimeKernel_absolutelyContinuous_speed_all G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd hrs x
  have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk s).isSymmetric
  have hC := F.realTimeKernel_add hNull R D L hb hρ hNoise r s
  apply ext_inner_right (𝕜 := ℂ)
  intro f
  obtain ⟨hf,he⟩ := rieszEvaluation_integral hACrs (q (r+s) x) f (hq hrs x hx)
  have hF := F.l2Operator_apply_ae hNull R D L hb hρ hNoise hc hk s f
  calc
    inner ℂ (q (r+s) x) f = ∫ y, f y ∂κ (r+s) x := he
    _ = ∫ y, (∫ w, f w ∂κ s y) ∂κ r x := by
      rw [hC] at hf ⊢
      exact Kernel.integral_comp hf
    _ = ∫ y, S s f y ∂κ r x := integral_congr_ae (hACr.ae_le hF.symm)
    _ = inner ℂ (q r x) (S s f) := (rieszEvaluation_integral hACr (q r x) (S s f) (hq hr x hx)).2.symm
    _ = inner ℂ (S s (q r x)) f := (hSym _ _).symm

include R in
private theorem speed_eq_restrict_withDensity :
    ν = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (m y)) := by
  have hν : (ν).restrict I = ν := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R))
  rw [← hν]
  change (volume.withDensity (fun y => ENNReal.ofReal (scalarSpeedWeight a b I c k y))).restrict I = _
  rw [restrict_withDensity R.isOpen.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with y hy
  rw [scalarSpeedWeight,indicator_of_mem hy]

include G hc hk q₀ huv hEnd hq hCont in
/-- At every positive time, the actual continued Lebesgue density is
the terminal speed factor times the true half-time Riesz pairing. -/
theorem averagedDensity_eq_halfTimeRiesz {t : ℝ≥0} (ht : 0 < t) {x y : ℝ}
    (hx : x ∈ State) (hy : y ∈ I) :
    p t u v x y = m y * (inner ℂ (q (t/2) x) (q (t/2) y)).re := by
  let s := t/2
  let r (z : ℝ) := halfTimeRieszDensity ν (q s) x z
  have hs : 0 < s := div_pos ht (by norm_num)
  have hκ (z : ℝ) : κ s z univ ≤ 1 :=
    F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (z,s)
  have hState : ∀ᵐ z ∂ν, z ∈ State := by
    filter_upwards [show ∀ᵐ z ∂ν, z ∈ I from ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)] with z hz
    exact mem_insert_of_mem wall hz
  have hRev := F.speedPairMeasure_swap hNull R D L hb hρ hNoise hc hk s
  have hAC := F.realTimeKernel_absolutelyContinuous_speed_all G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd hs
  have hHalf := (kernel_comp_eq_withDensity_halfTimeRieszDensity ν (κ s) hκ hRev hState
    hAC (q s) (hq hs) x hx).2
  have hCK : κ s ∘ₖ κ s = κ t := by
    rw [← F.realTimeKernel_add hNull R D L hb hρ hNoise s s, show s+s = t from add_halves t]
  rw [hCK] at hHalf
  have hR : ContinuousOn r I := by
    unfold r halfTimeRieszDensity
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_const.inner ((hCont hs).mono (subset_insert wall I)))
  have hR₀ (z : ℝ) (hz : z ∈ I) : 0 ≤ r z :=
    halfTimeRieszDensity_nonneg ν (κ s) hAC (q s) (hq hs) hx (mem_insert_of_mem wall hz)
  have hm := R.speedDensity_continuousOn hc hk
  have hD := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  have hp : ContinuousOn (p t u v x) I := by
    have he : Continuous (fun z : ℝ => ((t : ℝ),x,z)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      hD.comp he.continuousOn (fun z hz => ⟨NNReal.coe_pos.mpr ht,hx,hz⟩)
  have hConv : (ν).withDensity (fun z => ENNReal.ofReal (r z)) =
      (volume.restrict I).withDensity (fun z => ENNReal.ofReal (m z * r z)) := by
    rw [speed_eq_restrict_withDensity R, ← withDensity_mul₀
      (hm.aemeasurable R.isOpen.measurableSet).ennreal_ofReal
      (hR.aemeasurable R.isOpen.measurableSet).ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with z hz
    exact (ENNReal.ofReal_mul (R.speedDensity_pos hk hz).le).symm
  have hSame := (F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht hx).symm.trans (hHalf.trans hConv)
  have hAe₀ := (withDensity_eq_iff_of_sigmaFinite (hp.aemeasurable R.isOpen.measurableSet).ennreal_ofReal
    ((hm.mul hR).aemeasurable R.isOpen.measurableSet).ennreal_ofReal).mp hSame
  have hAe : (p t u v x) =ᵐ[volume.restrict I] fun z => m z * r z := by
    filter_upwards [hAe₀,ae_restrict_mem R.isOpen.measurableSet] with z he hz
    have h := congrArg ENNReal.toReal he
    change (ENNReal.ofReal (p t u v x z)).toReal = (ENNReal.ofReal (m z * r z)).toReal at h
    rw [ENNReal.toReal_ofReal (F.averagedDensity_nonneg_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx hz),
      ENNReal.toReal_ofReal (mul_nonneg (R.speedDensity_pos hk hz).le (hR₀ z hz))] at h
    exact h
  exact Measure.eqOn_open_of_ae_eq hAe R.isOpen hp (hm.mul hR) hy

include G hc hk q₀ huv hEnd hq hCont in
/-- Only the original middle operator varies in positive elapsed time
when the density is factored through a fixed earlier Riesz row. -/
theorem averagedDensity_eq_fixedRiesz {r : ℝ≥0} (hr : 0 < r) {t : ℝ≥0}
    (hrt : r ≤ t/2) {x y : ℝ} (hx : x ∈ State) (hy : y ∈ I) :
    p t u v x y = m y * (inner ℂ (q r x) ((S (t-2*r)) (q r y))).re := by
  let s : ℝ≥0 := t/2-r
  have ht : 0 < t := by
    by_contra! ht
    have he : t = 0 := le_antisymm ht t.coe_nonneg
    rw [he,zero_div] at hrt
    exact hr.not_ge hrt
  have hs : r+s = t/2 := add_tsub_cancel_of_le hrt
  have hst : s+s = t-2*r := by
    symm
    apply tsub_eq_of_eq_add
    calc t = (t/2)+(t/2) := (add_halves t).symm
      _ = (s+s)+2*r := by rw [← hs,two_mul]; ac_rfl
  have hRow (z : ℝ) (hz : z ∈ State) : q (t/2) z = S s (q r z) := by
    rw [← hs]
    exact F.rieszRows_add G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd q hq hr s hz
  have hSym := (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk s).isSymmetric
  have hS : S (t-2*r) = S s * S s :=
    hst ▸ F.l2Operator_add hNull R D L hb hρ hNoise hc hk s s
  rw [F.averagedDensity_eq_halfTimeRiesz G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd q hq hCont ht hx hy, hRow x hx,hRow y (mem_insert_of_mem wall hy),hS]
  exact congrArg (fun z : ℂ => m y * z.re) (hSym _ _)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
