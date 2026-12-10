module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityAtStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalRows

/-! Actual one-wall terminal primitives for the compact fibre projection. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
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
local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem averagedDensity_continuousOn_terminal_insertWall {t : ℝ≥0}
    (ht : 0 < t) {x : ℝ} (hx : x ∈ insert wall I) : ContinuousOn (p t u v x) I := by
  rcases mem_insert_iff.mp hx with h | hx
  · subst x
    exact F.averagedDensity_continuousOn_terminal_regularWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht
  · exact F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht u v ⟨x,hx⟩ huv.le

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- For any live physical start, the terminal derivative of the full
continued CDF is the literal continued density on the interior. -/
theorem absorbedRealCDF_terminal_deriv_insertWall {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ insert wall I) (y : I) :
    HasDerivAt (F.absorbedRealCDF t x) (p t u v x y.val) y.val := by
  rcases mem_insert_iff.mp hx with h | hx
  · subst x
    let f := p t u v wall
    have hf := F.averagedDensity_continuousOn_terminal_regularWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht
    have hD := (hasDerivAt_const y.val (F.absorbedRealCDF t wall y.val)).add
      (intervalIntegral.integral_hasDerivAt_right
        (IntervalIntegrable.refl (f := f) (a := y.val))
        (hf.stronglyMeasurableAtFilter R.isOpen y.val y.property)
        (hf.continuousAt (R.isOpen.mem_nhds y.property)))
    rw [zero_add] at hD
    apply hD.congr_of_eventuallyEq
    have hK (l r : I) (hlr : l.val ≤ r.val) :
        F.absorbedRealCDF t wall r.val-F.absorbedRealCDF t wall l.val =
          ∫ z in l.val..r.val, f z := by
      rw [F.absorbedRealCDF_sub_eq_law_Ioc t (mem_insert wall I) l.property r.property hlr,
        ← F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (wall,t) (mem_insert wall I),
        intervalIntegral.integral_of_le hlr]
      exact F.realTimeKernel_Ioc_eq_integral_averagedDensity_regularWall G R D hNull hc hk
        L hb hρ hNoise q₀ u v huv hEnd ht l r hlr
    filter_upwards [R.isOpen.mem_nhds y.property] with z hz
    change F.absorbedRealCDF t wall z =
      F.absorbedRealCDF t wall y.val + ∫ r in y.val..z, f r
    rcases le_total y.val z with h | h
    · linarith only [hK y ⟨z,hz⟩ h]
    · rw [intervalIntegral.integral_symm z y.val]
      linarith only [hK ⟨z,hz⟩ y h]
  · exact F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht u v ⟨x,hx⟩ y huv

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem actualOneWallTerminal_A_primitiveData (J : DiffusionTerminalCompactExhaustion I)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ insert wall I) :
    J.PrimitiveData (p t u v x) (F.absorbedRealCDF t x) := by
  have hF (z : ℝ) (hz : z ∈ I) :=
    F.absorbedRealCDF_terminal_deriv_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht hx ⟨z,hz⟩
  exact J.primitiveData_of_continuousOn
    (F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht hx)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) hF

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem actualOneWallTerminal_C_primitiveData (J : DiffusionTerminalCompactExhaustion I)
    {t : ℝ≥0} (ht : 0 < t) (y : I) :
    J.PrimitiveData (diffusionTerminalC (p t u v) mhat y.val)
      (diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val) := by
  have hF (z : ℝ) (hz : z ∈ I) :=
    F.diffusionTerminalPrimitive_hasDerivAt G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd ht u v y ⟨z,hz⟩ huv
  have hC := (F.averagedDensity_start_deriv_continuousOn_pair G hNull R D L hb hρ hNoise
    hc hk q₀.property hEnd ht u v huv).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨y.property,hz⟩)
  exact J.primitiveData_of_continuousOn (continuousOn_const.mul hC)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) hF

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
theorem tendsto_actualOneWallTerminal_C_primitive_of_dual_density {t : ℝ≥0}
    (ht : 0 < t) (y : I) (u₀ : ℕ → ℝ) (hu₀ : ∀ n, u₀ n ∈ I)
    (hTrace : Tendsto (fun n => phat t (u₀ n) y.val) atTop (𝓝 0)) :
    Tendsto (fun n => diffusionTerminalPrimitive (F.absorbedRealCDF t) mhat y.val (u₀ n))
      atTop (𝓝 0) := by
  have h := hTrace.div_const (mhat y.val)
  rw [zero_div] at h
  exact h.congr (fun n => (F.diffusionTerminalPrimitive_eq G hNull R D L hb hρ hNoise
    hc hk q₀.property hEnd ht y ⟨u₀ n,hu₀ n⟩).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
