module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCompactKernelAction

/-! The genuine one-wall density has integrable compact terminal rows of mass at most one. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1900000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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
local notation "State" => insert wall I


include G hc hk q₀ huv hEnd in
/-- The actual regular reflecting A row has terminal mass at most one on
each compact interior carrier, uniformly in all half-closed starts. -/
theorem integrableOn_abs_averagedDensity_and_integral_le_one
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ State) :
    IntegrableOn (fun z => |p t u v x z|) K volume ∧
      (∫ z in K, |p t u v x z|) ≤ 1 := by
  have hC := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  have hP : ContinuousOn (p t u v x) K := by
    let g (z : ℝ) : ℝ × ℝ × ℝ := ((t : ℝ),x,z)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hMap : MapsTo g K (Ioi (0 : ℝ) ×ˢ (State ×ˢ I)) :=
      fun z hz => ⟨NNReal.coe_pos.mpr ht,hx,hKI hz⟩
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using hC.comp hg.continuousOn hMap
  have hI : IntegrableOn (p t u v x) K volume := hP.integrableOn_compact hK
  have hPos : ∀ᵐ z ∂volume.restrict K, 0 ≤ p t u v x z := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact F.averagedDensity_nonneg_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht hx (hKI hz)
  have hEq : (fun z => |p t u v x z|) =ᵐ[volume.restrict K] (p t u v x) :=
    hPos.mono fun _ hz => abs_of_nonneg hz
  have hMass : κ t x K ≤ 1 :=
    (measure_mono (subset_univ K)).trans (F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t))
  have hr : (κ t x K).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hMass)
  rw [F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht hx,withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKI,
    ← ofReal_integral_eq_lintegral_ofReal hI hPos,ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)] at hr
  exact ⟨hI.congr hEq.symm,(integral_congr_ae hEq).trans_le hr⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
