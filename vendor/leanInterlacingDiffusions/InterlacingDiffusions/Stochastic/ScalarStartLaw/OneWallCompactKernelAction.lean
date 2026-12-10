module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryFirstJets
public import InterlacingDiffusions.Analysis.C12IntegralOn
public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import InterlacingDiffusions.Analysis.C12LocalTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The literal one-wall kernel has compact Borel actions with genuine
classical backward jets on the interior. The same actions are jointly
continuous through the reflecting wall. A nonnegative Borel test is
absorbed into the finite terminal measure. -/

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
local notation "Pos" => Ioi (0 : ℝ)
local notation "State" => insert wall I

include G hc hk q₀ huv hEnd in
/-- The same actual density describes every positive-time row on the
physical half-closed state interval. -/
theorem realTimeKernel_eq_withDensity_averagedDensity_insertWall {t : ℝ≥0}
    (ht : 0 < t) {x : ℝ} (hx : x ∈ State) :
    κ t x = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (p t u v x y)) := by
  rcases mem_insert_iff.mp hx with rfl | hx
  · exact F.realTimeKernel_eq_withDensity_averagedDensity_regularWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht
  · exact F.realTimeKernel_eq_withDensity_averagedDensity G hNull R D L hb hρ hNoise
      hc hk q₀.property hEnd ht u v ⟨x,hx⟩ huv

include G hc hk q₀ huv hEnd in
theorem realTimeKernel_absolutelyContinuous_speed_insertWall {t : ℝ≥0}
    (ht : 0 < t) {x : ℝ} (hx : x ∈ State) :
    κ t x ≪ scalarSpeedMeasure a b I c k := by
  rw [F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht hx]
  exact (withDensity_absolutelyContinuous _ _).trans
    (volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk)

include G hc hk q₀ huv hEnd in
theorem averagedDensity_nonneg_insertWall {t : ℝ≥0} (ht : 0 < t) {x : ℝ}
    (hx : x ∈ State) {y : ℝ} (hy : y ∈ I) : 0 ≤ p t u v x y := by
  rcases mem_insert_iff.mp hx with rfl | hx
  · exact F.averagedDensity_nonneg_regularWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht ⟨y,hy⟩
  · exact F.averagedDensity_nonneg G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      ht u v ⟨x,hx⟩ ⟨y,hy⟩ huv

include G hc hk q₀ huv hEnd in
private theorem integral_realTimeKernel_eq_density' (g : ℝ → ℝ) {t : ℝ≥0}
    (ht : 0 < t) {x : ℝ} (hx : x ∈ State) :
    ∫ y, g y ∂κ t x = ∫ y in I, p t u v x y * g y := by
  have hcP := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  have hP : ContinuousOn (p t u v x) I := by
    have he : Continuous (fun y : ℝ => ((t : ℝ),x,y)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      hcP.comp he.continuousOn (fun y hy => ⟨NNReal.coe_pos.mpr ht,hx,hy⟩)
  rw [F.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht hx,
    integral_withDensity_eq_integral_toReal_smul₀ ((hP.aemeasurable R.isOpen.measurableSet).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with y hy
  rw [ENNReal.toReal_ofReal
    (F.averagedDensity_nonneg_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht hx hy), smul_eq_mul]

private theorem finite_measure_withDensity_of_nonnegative_bounded {K : Set ℝ}
    (hK : IsCompact K) (g : ℝ → ℝ) (C : ℝ) (hG : ∀ y, g y ≤ C) :
    IsFiniteMeasure ((volume.restrict K).withDensity (fun y => ENNReal.ofReal (g y))) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr
    (hK.measure_lt_top (μ := volume)).ne
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono (show ∀ y, ENNReal.ofReal (g y) ≤ ENNReal.ofReal C from
      fun y => ENNReal.ofReal_le_ofReal (hG y))).trans_lt
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

include G hc hk q₀ huv hEnd in
/-- A nonnegative bounded Borel function supported on a compact interior
terminal set gives a classical backward solution and an actual continuous
kernel action at the reflecting start. -/
theorem exists_realTimeKernel_compactTest_backward (K : Set ℝ) (hK : IsCompact K)
    (hKI : K ⊆ I) (g : ℝ → ℝ) (hg : Measurable g) (hG₀ : ∀ y, 0 ≤ g y)
    (C : ℝ) (hG : ∀ y, g y ≤ C) (hSupp : ∀ y ∉ K, g y = 0) :
    let U (t x : ℝ) := ∫ y, g y ∂κ t.toNNReal x
    ∃ J : C12JetsOn (Pos ×ˢ I) U,
      ContinuousOn (uncurry U) (Pos ×ˢ State) ∧
      ∀ t > 0, ∀ x ∈ I, HasDerivAt (fun s => U s x)
        (scalarDiffusionGenerator a b (U t) x) t := by
  let U (t x : ℝ) := ∫ y, g y ∂κ t.toNNReal x
  let A (z : K) (t x : ℝ) := p t.toNNReal u v x z
  let μ := (volume.restrict K).withDensity (fun y => ENNReal.ofReal (g y))
  let ν : Measure K := μ.comap Subtype.val
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasure μ := finite_measure_withDensity_of_nonnegative_bounded hK g C hG
  letI : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hK
  let V (t x : ℝ) := ∫ z, A z t x ∂ν
  have hSame (t x : ℝ) (ht : 0 < t) (hx : x ∈ State) : V t x = U t x := by
    change (∫ z : K, p t.toNNReal u v x z ∂ν) = _
    rw [show (∫ z : K, p t.toNNReal u v x z ∂ν) = ∫ y in K, p t.toNNReal u v x y ∂μ from
      integral_subtype_comap hK.measurableSet _,
      restrict_withDensity hK.measurableSet, show (volume.restrict K).restrict K =
        volume.restrict K by rw [Measure.restrict_restrict hK.measurableSet, inter_self]]
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    unfold U
    rw [F.integral_realTimeKernel_eq_density' G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
      g (Real.toNNReal_pos.mpr ht) hx]
    have hRestr : (volume.restrict I).restrict K = volume.restrict K := by
      rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKI]
    rw [← hRestr, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (ENNReal.ofReal (g y)).toReal • p t.toNNReal u v x y =
          p t.toNNReal u v x y * g y
        rw [ENNReal.toReal_ofReal (hG₀ y), smul_eq_mul, mul_comm]
    · intro y hy
      simp only [hSupp y hy, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  have hCont := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  let e (z : (ℝ × ℝ) × K) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2)
  have hE : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hContV : ContinuousOn (uncurry V) (Pos ×ˢ State) := by
    apply CompactParametricIntegral.continuousOn_integral ν
    exact hCont.comp hE.continuousOn (fun z hz => ⟨hz.1.1,hz.1.2,hKI z.2.property⟩)
  obtain ⟨J,hJ⟩ := F.exists_averagedDensity_joint_backward_jets_oneWall G R hNull hc hk D
    L hb hρ hNoise q₀.property hEnd u v huv
  let terminal (z : K) : I := ⟨z.val,hKI z.property⟩
  have hTerminal : Continuous terminal := continuous_subtype_val.subtype_mk _
  let J' := J.comp_terminal terminal hTerminal
  have hOpen : IsOpen (Pos ×ˢ I) := isOpen_Ioi.prod R.isOpen
  let Test : C12JetsOn (Pos ×ˢ I) V :=
    C12JetsOn.integral ν J'.jets hOpen J'.value J'.time J'.space J'.hessian
  have hEq : EqOn (uncurry V) (uncurry U) (Pos ×ˢ I) :=
    fun _ hz => hSame _ _ hz.1 (mem_insert_of_mem wall hz.2)
  let Test' := Test.congr hOpen hEq
  refine ⟨Test',hContV.congr (fun _ hz => (hSame _ _ hz.1 hz.2).symm),fun t ht x hx => ?_⟩
  have hp : (t,x) ∈ Pos ×ˢ I := ⟨ht,hx⟩
  apply (Test'.hasDerivAt_time t x hp).congr_deriv
  rw [scalarDiffusionGenerator, (Test'.scalar_hasDerivAt_second hOpen hp).deriv,
    (Test'.scalar_hasDerivAt_space hp).deriv]
  have hi := C12JetsOn.integrable_jets ν J'.jets J'.value J'.time J'.space J'.hessian hp
  change (∫ z, (J'.jets z).time t x ∂ν) =
    a x * (∫ z, (J'.jets z).hessian t x ∂ν) 1 1 +
      b x * (∫ z, (J'.jets z).space t x ∂ν) 1
  rw [ContinuousLinearMap.integral_apply hi.2.2.2,
    ContinuousLinearMap.integral_apply (hi.2.2.2.apply_continuousLinearMap 1),
    ContinuousLinearMap.integral_apply hi.2.2.1, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi.2.2.2.apply_continuousLinearMap 1).apply_continuousLinearMap 1 |>.const_mul _)
      (hi.2.2.1.apply_continuousLinearMap 1 |>.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun z => hJ (terminal z) t x hp)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
