module

public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import InterlacingDiffusions.Stochastic.RegularAbsorbingCRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAbsorbedDensityRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityJointJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCDFSideIndicator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelEvaluation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbedFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFBoundaryTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFNeumann
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSiegmundReverse
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedSiegmund

/-! The actual C entry at the regular absorbing primal left endpoint
in Proposition 5.7. Strictly positive-time differentiation uses the
actual reflecting dual's shrinking left-side speed-L² test. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

section Continuation
variable {a b : ℝ → ℝ} {S I : Set ℝ} {wall c k : ℝ}
  (E : ScalarOneWallExhaustion I true wall) (R : ScalarDiffusionRegularOn a b I)
  (D : ScalarRegularEndpointLimits a b I wall) (hc : c ∈ I) (hk : 0 < k)
  (hS : IsOpen S) {p : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
  {t : ℝ} (ht : t ∈ S)
  (hPDE : ∀ x ∈ I, J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)

include E R D hc hk hS J ht hPDE in
/-- A zero primal time trace determines a continuous C extension with
zero inward derivative, without assuming a particular exterior density value. -/
theorem exists_regularAbsorbingLeft_CContinuation_of_timeTrace
    (hTime : Tendsto (J.time t) (𝓝[I] wall) (𝓝 0)) :
    ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k p t) I ∧
      ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Ici wall) wall := by
  let C₀ := scalarBlockCEntry a b c k p t
  have hSide : I ∈ 𝓝[>] wall :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨E.cutoff 0,E.wall_gap 0,E.inside 0⟩
  have hLe : 𝓝[>] wall ≤ 𝓝[I] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide)
  obtain ⟨d,hd,hDenom⟩ := E.exists_positive_scaleWeightedDiffusion_trace_of_bcPlus R D hc hk
  have hDer := R.tendsto_deriv_scalarBlockCEntry_zero_of_absorbing_trace hS hc hk J ht hPDE
    (𝓝[I] wall) self_mem_nhdsWithin hd.ne' hTime hDenom
  have hBound : {x | x ∈ I ∧ ‖deriv C₀ x‖ < 1} ∈ 𝓝[>] wall := by
    have hSmall : {x | ‖deriv C₀ x‖ < 1} ∈ 𝓝[>] wall :=
      (hDer.norm.mono_left hLe) (Iio_mem_nhds (by simp))
    exact inter_mem hSide hSmall
  obtain ⟨r,hr,hInt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hBound
  have hDiff (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ C₀ x :=
    (R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx (hPDE x hx)).differentiableAt
  have hL : LipschitzOnWith 1 C₀ (Ioo wall r) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using
      (convex_Ioo wall r).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hDiff z (hInt (Ioo_subset_Ioc_self hz)).1)
        (fun z hz => (hInt (Ioo_subset_Ioc_self hz)).2.le) hy hx
  obtain ⟨C₁,hLip,hAgree⟩ := hL.extend_real
  let C := Function.update C₀ wall (C₁ wall)
  have hW : wall ∉ I := D.endpoint_outside
  have hEq : EqOn C C₀ I := fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hW) ..
  have hNear : Ioo wall r ∈ 𝓝[>] wall := Ioo_mem_nhdsGT hr
  have hWithin : Ioo wall r ∈ 𝓝[I] wall := by
    have he : 𝓝[>] wall = 𝓝[I] wall := by
      apply le_antisymm hLe
      apply le_inf nhdsWithin_le_nhds (le_principal_iff.mpr _)
      exact mem_of_superset self_mem_nhdsWithin (fun x hx => E.strict_side_of_mem R.ordConnected hW hx)
    exact he ▸ hNear
  have hCont : ContinuousWithinAt C I wall := by
    change Tendsto C (𝓝[I] wall) (𝓝 (C wall))
    rw [show C wall = C₁ wall from Function.update_self _ _ _]
    apply (hLip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hWithin] with x hx
    exact (hAgree hx).symm.trans (hEq (hInt (Ioo_subset_Ioc_self hx)).1).symm
  have hEqAt (x : ℝ) (hx : x ∈ I) : C =ᶠ[𝓝 x] C₀ := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz
    exact hEq hz
  have hLim : Tendsto (deriv C) (𝓝[>] wall) (𝓝 0) := by
    apply (hDer.mono_left hLe).congr'
    filter_upwards [hSide] with x hx
    exact (hEqAt x hx).deriv_eq.symm
  exact ⟨C,hEq,hCont,hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => ((hDiff x hx).congr_of_eventuallyEq (hEqAt x hx)).differentiableWithinAt)
    hCont hSide hLim⟩
end Continuation

section ShrinkingStrip
variable {a b : ℝ → ℝ} {I : Set ℝ} {wall c k : ℝ}
  (W : ScalarOneWallExhaustion I true wall)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hk : 0 < k)

/-- The actual left side test collapses to the zero speed-L² vector at the reflecting wall. -/
theorem regularWallCDFSideIndicator_tendsto_zero_lower :
    Tendsto (regularWallCDFSideIndicator W R D hc hk)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
  let ν := scalarSpeedMeasure a b I c k
  let L := scalarEndpointStartFilter I (wall : EReal)
  obtain ⟨j,hj⟩ := W.covers c hc
  have hDom : Icc wall (W.cutoff j) \ {wall} ⊆ I := W.chart_subset j
  have hcJ : c ∈ Icc wall (W.cutoff j) :=
    ⟨(W.strict_side_of_mem R.ordConnected D.endpoint_outside hc).le,hj.le⟩
  have hSpeed := (D.continuousOn_scale_speed_compact R hDom (W.wall_gap j).le hcJ hk).2.1
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hSpeed
  have hVal : Tendsto (fun x : I => x.val) L (𝓝 wall) := by
    change Filter.map (fun x : I => x.val) L ≤ 𝓝 wall
    rw [show Filter.map (fun x : I => x.val) L = 𝓝[I] wall from
      map_val_scalarEndpointStartFilter_coe wall]
    exact nhdsWithin_le_nhds
  have hNear : ∀ᶠ x : I in L, x.val < W.cutoff j := hVal (Iio_mem_nhds (W.wall_gap j))
  have hMass (x : I) (hx : x.val < W.cutoff j) :
      ν (Icc wall x.val) ≤ ENNReal.ofReal M * ENNReal.ofReal (x.val-wall) := by
    rw [show ν = volume.withDensity (fun x => ENNReal.ofReal (scalarSpeedWeight a b I c k x)) from rfl,
      withDensity_apply _ measurableSet_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc wall x.val, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hyI : y ∈ I
        · rw [scalarSpeedWeight,indicator_of_mem hyI]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using hM y ⟨hy.1,hy.2.trans hx.le⟩))
        · simp [scalarSpeedWeight,hyI]
      _ = _ := by rw [setLIntegral_const,Real.volume_Icc,mul_comm]
  have hDiff : Tendsto (fun x : I => ENNReal.ofReal (x.val-wall)) L (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hVal.sub_const wall)
    simpa only [sub_self,Function.comp_def,ENNReal.ofReal_zero] using h
  have hMajor : Tendsto (fun x : I => ENNReal.ofReal M * ENNReal.ofReal (x.val-wall)) L (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hDiff (Or.inr ENNReal.ofReal_ne_top)
  have hMassZero : Tendsto (fun x : I => ν (regularWallCDFSide true wall x.val)) L (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hNear] with x hx
    exact hMass x hx
  have hReal : Tendsto (fun x : I => (ν (regularWallCDFSide true wall x.val)).toReal) L (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hMassZero
  have hNorm : Tendsto (fun x : I => ‖regularWallCDFSideIndicator W R D hc hk x‖) L (𝓝 0) := by
    have h := hReal.rpow_const_nhds_zero (p := (1 / (2 : ℝ≥0∞).toReal)) (by norm_num)
    simpa [regularWallCDFSideIndicator,norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞),measureReal_def] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
end ShrinkingStrip

/-- Mixed differentiation of the actual CDF representation turns compact
spatial Lipschitz control of the short evaluation row and collapse of the
strip test into a zero primal time-jet trace. -/
theorem mixedPrimalTimeTrace_of_dual_strip
    {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ℓ : Filter α} {I J : Set ℝ} (hI : IsOpen I) (hOrd : OrdConnected I)
    {δ : ℝ} (U p pTime : α → ℝ → ℝ → ℝ)
    (q : ℝ → H) (A : ℝ → H →L[ℂ] H) (g : α → H)
    (hg : Tendsto g ℓ (𝓝 0)) {M : ℝ≥0} (hQ : LipschitzOnWith M q J)
    (hUt : ∀ y t, δ < t → ∀ z ∈ I,
      HasDerivAt (fun s => U y s z) (inner ℂ (q z) (A t (g y))).re t)
    (hUz : ∀ y t, δ < t → ∀ z ∈ I, HasDerivAt (U y t) (-p y t z) z)
    (hPt : ∀ y t, δ < t → ∀ z ∈ I, HasDerivAt (fun s => p y s z) (pTime y t z) t)
    (hP : ∀ y, ContinuousOn (uncurry (p y)) (Ioi δ ×ˢ I))
    (hPTime : ∀ y, ContinuousOn (uncurry (pTime y)) (Ioi δ ×ˢ I))
    {t z : ℝ} (ht : δ < t) (hz : z ∈ I) (hJ : J ∈ 𝓝 z) :
    Tendsto (fun y => pTime y t z) ℓ (𝓝 0) := by
  have hZJ : z ∈ J := mem_of_mem_nhds hJ
  have hBound (y : α) : ‖pTime y t z‖ ≤ (M : ℝ) * ‖A t‖ * ‖g y‖ := by
    have hDer := hasDerivAt_time_of_space_derivative hI hOrd isOpen_Ioi
      (p := fun z t => U y t z) (pt := fun z t => -p y t z)
      (px := fun z t => (inner ℂ (q z) (A t (g y))).re) (ptx := fun z t => -pTime y t z)
      (fun z hz t ht => hUz y t ht z hz) (fun z hz t ht => hUt y t ht z hz)
      (fun z hz t ht => (hPt y t ht z hz).neg)
      (((hP y).neg).comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩))
      (((hPTime y).neg).comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)) hz ht
    let K (z : ℝ) := (inner ℂ (q z) (A t (g y))).re
    have hDerivative : ‖deriv K z‖ ≤ (M : ℝ)*‖A t (g y)‖ := by
      apply norm_deriv_le_of_lip' (by positivity)
      filter_upwards [hJ] with v hv
      have hLip : ‖q v-q z‖ ≤ (M : ℝ)*‖v-z‖ := by
        simpa only [dist_eq_norm] using hQ.dist_le_mul v hv z hZJ
      change ‖(inner ℂ (q v) (A t (g y))).re - (inner ℂ (q z) (A t (g y))).re‖ ≤ _
      rw [← Complex.sub_re,← inner_sub_left,Real.norm_eq_abs]
      calc
        _ ≤ ‖inner ℂ (q v-q z) (A t (g y))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖q v-q z‖*‖A t (g y)‖ := norm_inner_le_norm _ _
        _ ≤ ((M : ℝ)*‖A t (g y)‖)*‖v-z‖ := by
          simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hLip (norm_nonneg (A t (g y)))
    rw [show deriv K z = -pTime y t z from hDer.deriv,norm_neg] at hDerivative
    exact hDerivative.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A t).le_opNorm (g y)) M.coe_nonneg)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hNorm : Tendsto (fun y => (M : ℝ)*‖A t‖*‖g y‖) ℓ (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hg.norm.const_mul ((M : ℝ)*‖A t‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNorm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hBound)

section LocalRiesz
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a d I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a d I c k q₀.val = ⊤)

local notation "ν" => scalarSpeedMeasure a d I c k
local notation "K" => Y.realTimeKernel hNull R D L hb hρ hNoise

include G hc hk q₀ u v huv hEnd in
/-- Every indicator-representing row of the actual one-wall kernel is
locally Lipschitz in Hilbert norm on each closed chart. -/
theorem oneWallRieszRows_lipschitzOn_chart
    {t : ℝ≥0} (ht : 0 < t) (n : ℕ) (q : ℝ → Lp ℂ 2 (scalarSpeedMeasure a d I c k))
    (hq : ∀ x ∈ insert wall I, ∀ (A : Set ℝ) (hA : MeasurableSet A)
      (hνA : scalarSpeedMeasure a d I c k A ≠ ∞),
      inner ℂ (q x) (indicatorConstLp 2 hA hνA (1 : ℂ)) = ((K t x).real A : ℂ)) :
    ∃ M : ℝ≥0, LipschitzOnWith M q (Icc (W.lower n) (W.upper n)) := by
  let J := Icc (W.lower n) (W.upper n)
  obtain ⟨C,D₀,hC,hD,hB⟩ := Y.exists_realTimeKernel_compactTest_L2_bounds G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd n
  let M := C+D₀/(t : ℝ)
  have hM : 0 ≤ M := add_nonneg hC (div_nonneg hD t.coe_nonneg)
  have hTest : CompactNonnegativeL2Bounds ν (K t) I J M := by
    constructor
    intro Kt hKt hKtI f g hg hG₀ Cg hG hSupp hfg
    obtain ⟨hVal,hLip⟩ := hB t ht f Kt hKt hKtI g hg hG₀ Cg
      (fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hG y)) hSupp hfg
    refine ⟨?_,?_⟩
    · intro x hx
      simpa only [Real.norm_eq_abs] using hVal x hx
    · intro x hx z hz
      simpa only [Real.norm_eq_abs] using
        (show ‖(∫ y, g y ∂K t z) - ∫ y, g y ∂K t x‖ ≤ M * ‖f‖ * ‖z-x‖ from hLip z hz x hx)
  have hFin (x : ℝ) (_ : x ∈ J) : IsFiniteMeasure (K t x) :=
    ⟨(Y.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (x,t)).trans_lt ENNReal.one_lt_top⟩
  have hAC (x : ℝ) (hx : x ∈ J) : K t x ≪ ν :=
    Y.realTimeKernel_absolutelyContinuous_speed_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht (W.chart_subset_state n hx)
  let hν := scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R
  let e := restrictedKernelL2Evaluation E hν hFin hAC hM hTest
  have hSame (x : J) : (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)) (q x.val) = e x := by
    let := hFin x.val x.property
    ext f
    rw [InnerProductSpace.toDual_apply_apply,restrictedKernelL2Evaluation_apply]
    exact (rieszEvaluation_integral (hAC x.val x.property) (q x.val) f
      (hq x.val (W.chart_subset_state n x.property))).2
  refine ⟨⟨4*M,by positivity⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  rw [dist_eq_norm]
  change ‖q x-q z‖ ≤ (4*M)*dist x z
  have hd := restrictedKernelL2Evaluation_sub_norm_le E hν hFin hAC hM hTest ⟨z,hz⟩ ⟨x,hx⟩
  simpa only [e,← hSame,← map_sub,LinearIsometryEquiv.norm_map,Real.dist_eq,Real.norm_eq_abs] using hd
end LocalRiesz

section SourceFlux
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

include R D hd hNull hc hk q₀ hEnd in
/-- The actual primal left CDF and the left-side reflecting dual CDF
are complementary at interior thresholds. Endpoint masses stay in the
respective full physical laws. -/
theorem regularAbsorbingLeft_absorbedRealCDF_complement
    {t : ℝ≥0} (ht : 0 < t) (y z : I) :
    F.absorbedRealCDF t y.val z.val = 1-Y.absorbedRealCDF t z.val y.val := by
  let R' : ScalarDiffusionRegularOn a d I := { R.dual with drift := R.dual.drift.congr hd }
  let X := F.interior y
  let Z := Y.actual ⟨z.val,mem_insert_of_mem wall z.property⟩
  have hDual := regularAbsorbing_oneWall_siegmund_of_opposite_nonregular_noYW X Z R D hd
    (fun N _ => hNull N) hc hk q₀.property hEnd y.property z.property t
  let μ := Z.absorbedLaw t
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    ((Measurable.of_uncurry_left (f := Z.absorbedPath) (x := t) Z.absorbedPath_jointlyMeasurable).aemeasurable)).mpr
    inferInstance
  have hNo := Z.absorbedLaw_singleton_of_mem R' D ht (mem_insert_of_mem wall y.property)
  have hCompl := scalar_measureReal_Iic_add_Ici_of_no_atom μ (y.val : EReal) measurableSet_Ici hNo
  rw [F.absorbedRealCDF_apply y.property,Y.absorbedRealCDF_apply (mem_insert_of_mem wall z.property)]
  change (X.absorbedLaw t).real (Iic (z.val : EReal)) = 1-μ.real (Iic (y.val : EReal))
  change (X.absorbedLaw t).real (Iic (z.val : EReal)) = μ.real (Ici (y.val : EReal)) at hDual
  linarith only [hDual,hCompl]
end SourceFlux

section PrimalTimeTrace
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include Y D hd q₀ hEnd hb hρ hNoise in
/-- The actual killed primal density has zero positive-time backward
jet at its single regular absorbing lower endpoint. -/
theorem actualLifetimeRegularDensityReal_timeDeriv_tendsto_regularAbsorbingLeft
    {t : ℝ} (ht : 0 < t) (z : I) :
    Tendsto (fun y => deriv (fun r => p r y z.val) t) (𝓝[I] wall) (𝓝 0) := by
  let R' : ScalarDiffusionRegularOn a d I := { R.dual with drift := R.dual.drift.congr hd }
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hFeller := R'.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  have hEndD : scalarFellerUpperSigma a d I c kd q₀.val = ⊤ ∨
      scalarFellerUpperN a d I c kd q₀.val = ⊤ := by
    rcases hEnd with h | h
    · exact Or.inr (hFeller.2.2.2.trans ((R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans h))
    · exact Or.inl (hFeller.2.1.trans ((R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property).trans h))
  let G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind :=
    (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind (fun N _ => hNull N) R'.dual hc E).some
  obtain ⟨l,r,hl,hr,hlr⟩ := scalar_open_interval_margin R.isOpen hc
  let u : I := ⟨c,hc⟩
  let v : I := ⟨r,hlr ⟨(hl.trans hr).le,le_rfl⟩⟩
  have huv : u.val < v.val := hr
  obtain ⟨q,hq,_⟩ := Y.exists_realTimeKernel_rieszRows G R' D hNull hc hkd L hb hρ hNoise q₀ u v huv hEndD
  let δ : ℝ≥0 := (t/2).toNNReal
  have hδ : 0 < δ := Real.toNNReal_pos.mpr (by positivity)
  have hδR : (δ : ℝ) < t := by
    change ((t/2).toNNReal : ℝ) < t
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  obtain ⟨n,hn⟩ := W.covers z.val z.property
  let J := Icc (W.lower n) (W.upper n)
  have hJ : J ∈ 𝓝 z.val := Icc_mem_nhds
    (W.strict_side_of_mem R.ordConnected D.endpoint_outside z.property) hn
  obtain ⟨M,hM⟩ := oneWallRieszRows_lipschitzOn_chart Y G R' D hNull hc hkd
    L hb hρ hNoise q₀ u v huv hEndD hδ n (q δ) (hq hδ)
  let U (y : I) (s x : ℝ) := Y.absorbedRealCDF s.toNNReal x y.val
  let V (y : I) (s x : ℝ) := p s y.val x
  let Vt (y : I) (s x : ℝ) := deriv (fun r => p r y.val x) s
  let g := regularWallCDFSideIndicator W R' D hc hkd
  let S (s : ℝ) := Y.l2Operator hNull R' D L hb hρ hNoise hc hkd s.toNNReal
  let A (s : ℝ) := deriv S (s-(δ : ℝ))
  have hg : Tendsto g (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) :=
    regularWallCDFSideIndicator_tendsto_zero_lower W R' D hc hkd
  have hUt (y : I) (s : ℝ) (hs : (δ : ℝ) < s) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun u => U y u x) (inner ℂ (q δ x) (A s (g y))).re s := by
    have hStep := Y.hasDerivAt_realInner_l2Operator_shift R' D hNull hc hkd L hb hρ hNoise
      (q δ x) (g y) hs
    apply hStep.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr' : (δ : ℝ) ≤ r := (show (δ : ℝ) < r from hr).le
    have hrs : δ ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (δ.coe_nonneg.trans hr')).2 hr'
    have he := Y.absorbedRealCDF_eq_fixedRiesz G R' D hNull hc hkd L hb hρ hNoise
      q₀ u v huv hEndD q hq hδ hrs (mem_insert_of_mem wall hx) y
    simp only [ite_true,real_toNNReal_sub_coe hr'] at he
    exact he
  have hUz (y : I) (s : ℝ) (hs : (δ : ℝ) < s) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (U y s) (-V y s x) x := by
    have hs0 : 0 < s := δ.coe_nonneg.trans_lt hs
    have hPos := Real.toNNReal_pos.mpr hs0
    have hD := (actual_absorbedCDF_terminal_deriv F R hNull hc hk hPos y ⟨x,hx⟩).const_sub 1
    apply hD.congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with r hr
    have he := regularAbsorbingLeft_absorbedRealCDF_complement F Y R D hd hNull hc hk
      q₀ hEnd hPos y ⟨r,hr⟩
    change U y s r = 1-F.absorbedRealCDF s.toNNReal y.val r
    change F.absorbedRealCDF s.toNNReal y.val r = 1-U y s r at he
    linarith only [he]
  have hVt (y : I) (s : ℝ) (hs : (δ : ℝ) < s) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun r => V y r x) (Vt y s x) s :=
    actualLifetimeRegularDensityReal_hasDerivAt_time F R hNull hc hk (δ.coe_nonneg.trans_lt hs) y ⟨x,hx⟩
  have hV (y : I) : ContinuousOn (uncurry (V y)) (Ioi (δ : ℝ) ×ˢ I) := by
    intro u hu
    let e (r : ℝ × ℝ) : ℝ × ℝ × ℝ := (r.1,y.val,r.2)
    have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact ((actualLifetimeRegularDensityReal_continuousAt F R hNull hc hk (z := e u)
      (δ.coe_nonneg.trans_lt hu.1) y.property hu.2).comp he.continuousAt).continuousWithinAt
  have hVT (y : I) : ContinuousOn (uncurry (Vt y)) (Ioi (δ : ℝ) ×ˢ I) := by
    intro u hu
    let e (r : ℝ × ℝ) : ℝ × ℝ × ℝ := (r.1,y.val,r.2)
    have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact ((actualLifetimeRegularDensityReal_time_deriv_continuousAt F R hNull hc hk (z := e u)
      (δ.coe_nonneg.trans_lt hu.1) y.property hu.2).comp he.continuousAt).continuousWithinAt
  have hTrace := mixedPrimalTimeTrace_of_dual_strip R.isOpen R.ordConnected U V Vt
    (q δ) A g hg hM hUt hUz hVt hV hVT hδR z.property hJ
  have hMap := map_val_scalarEndpointStartFilter_coe (I := I) wall
  rw [← hMap]
  exact tendsto_map' hTrace
end PrimalTimeTrace

section PhysicalLowerAbsorbing
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include D hWall hSide q₀ hEnd hb hρ hNoise in
/-- At a single regular absorbing primal left wall, the actual
positive-time density time jet vanishes. The literal interior C entry
continues to the reflecting dual start with zero inward derivative. -/
theorem actualLifetimeRegularDensityReal_timeTrace_and_CContinuation_regularAbsorbingLeft
    {t : ℝ} (ht : 0 < t) (z : I) :
    let pz (r y : ℝ) := p r y z.val
    Tendsto (fun y => deriv (fun r => pz r y) t) (𝓝[I] wall) (𝓝 0) ∧
      ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k pz t) I ∧
        ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Ici wall) wall := by
  let pz (r y : ℝ) := p r y z.val
  have hside (x : ℝ) (hx : x ∈ I) : if true then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I true wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hB) (hBa := hBa) (hind := hind) hNull Rd Dd L hbd hρ hNoise hWall hside
  have hTime := actualLifetimeRegularDensityReal_timeDeriv_tendsto_regularAbsorbingLeft
    F Y R Dd hd hNull hc hk q₀ hEnd L hbd hρ hNoise ht z
  obtain ⟨J,hJ,hPDE⟩ := exists_actualLifetimeRegularDensityReal_backward_jets F R hNull hc hk z
  refine ⟨hTime,exists_regularAbsorbingLeft_CContinuation_of_timeTrace W R D hc hk isOpen_Ioi J ht (hPDE t ht) ?_⟩
  rw [hJ]
  exact hTime
end PhysicalLowerAbsorbing

section InwardFlux
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, wall < z)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include hWall hSide in
private theorem scalarAbsorbingLower_eq_physical_wall :
    scalarAbsorbingLower I = (wall : EReal) := by
  have he : (wall : EReal) ∈ closure (Real.toEReal '' I) :=
    mem_closure_image continuous_coe_real_ereal.continuousAt hWall
  have hI : closure (Real.toEReal '' I) ⊆ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
    closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact coe_mem_scalarAbsorbingBounds hz) isClosed_Icc
  apply le_antisymm (hI he).1
  apply le_sInf
  rintro _ ⟨z,hz,rfl⟩
  exact EReal.coe_le_coe (hSide z hz).le

include E R D hWall hSide hc hk in
private theorem scalarFellerLowerSigma_lt_top_of_BCplus :
    scalarFellerLowerSigma a b I c k q₀.val < ⊤ := by
  have hside (x : ℝ) (hx : x ∈ I) : if true then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I true wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hFeller := Rd.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  rw [← R.dual_fellerLowerN_eq_lowerSigma hc hk q₀.property,← hFeller.2.2.1]
  exact scalarFellerN_lt_top_at_regularWall (W := W) Rd Dd hc hkd q₀

include D hWall hSide in
/-- The genuine killed density has its physical Dirichlet value at the
regular absorbing start and tends to that value from the interior. -/
theorem actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingLeft
    {t : ℝ} (ht : 0 < t) (q₀ z : I) :
    p t wall z.val = 0 ∧ ContinuousWithinAt (fun y => p t y z.val) I wall := by
  have hWallValue : p t wall z.val = 0 := by
    unfold actualLifetimeRegularDensityReal actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity
      halfTimeRieszDensity
    simp [actualLifetimeRieszRow,D.endpoint_outside]
  refine ⟨hWallValue,?_⟩
  change Tendsto (fun y => p t y z.val) (𝓝[I] wall) (𝓝 (p t wall z.val))
  rw [hWallValue, ← map_val_scalarEndpointStartFilter_coe (I := I) wall]
  apply tendsto_map'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSigma := scalarFellerLowerSigma_lt_top_of_BCplus (E := E) R D hWall hSide hc hk q₀
  have hEffective : scalarAbsorbingLower I = (wall : EReal) := scalarAbsorbingLower_eq_physical_wall hWall hSide
  have hTr := F.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top R hNull hc hk
    (K := {z.val}) isCompact_singleton (singleton_subset_iff.mpr z.property) q₀ hSigma t.toNNReal hε
  rw [hEffective] at hTr
  filter_upwards [hTr] with y hy
  simpa only [Function.comp_def,Real.dist_eq,sub_zero,actualLifetimeRegularDensityReal] using
    hy t.toNNReal (Real.toNNReal_pos.mpr ht) le_rfl z.val (mem_singleton _)

include D hWall hSide q₀ hEnd hb hρ hNoise in
/-- The Neumann C value at the physical reflecting dual wall is the actual
inward derivative of the Dirichlet primal density with the source scale
factor. The continued C entry has zero inward derivative. -/
theorem actualLifetimeRegularDensityReal_CContinuation_inwardFlux_regularAbsorbingLeft
    {t : ℝ} (ht : 0 < t) (z : I) :
    let pz (r y : ℝ) := p r y z.val
    Tendsto (fun y => deriv (fun r => pz r y) t) (𝓝[I] wall) (𝓝 0) ∧
      ∃ C : ℝ → ℝ, EqOn C (scalarBlockCEntry a b c k pz t) I ∧
        ContinuousWithinAt C I wall ∧ HasDerivWithinAt C 0 (Ici wall) wall ∧
        HasDerivWithinAt (pz t) (-(scalarScaleDensity a b c k wall)*C wall) (Ici wall) wall := by
  let pz (r y : ℝ) := p r y z.val
  obtain ⟨hT,C,hEq,hC,hNeumann⟩ :=
    actualLifetimeRegularDensityReal_timeTrace_and_CContinuation_regularAbsorbingLeft
      F R D hWall hSide hNull hc hk q₀ hEnd L hb hρ hNoise ht z
  have hside (x : ℝ) (hx : x ∈ I) : if true then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I true wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨n,hn⟩ := W.covers c hc
  have hcJ : c ∈ Icc wall (W.cutoff n) := ⟨(hSide c hc).le,hn.le⟩
  have hScale := (ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint R true
    (W.wall_gap n) D (W.chart_subset n) hcJ hk).1
  have hSide' : I ∈ 𝓝[>] wall :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨W.cutoff 0,W.wall_gap 0,W.inside 0⟩
  have hLe : 𝓝[>] wall ≤ 𝓝[I] wall :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hSide')
  have hF : ContinuousWithinAt (pz t) I wall :=
    (actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingLeft
      F R D hWall hSide hNull hc hk ht q₀ z).2
  have hDiff (y : ℝ) (hy : y ∈ I) : DifferentiableWithinAt ℝ (pz t) I y := by
    have hd := actualLifetimeRegularDensity_differentiableAt_start F R hNull hc hk
      (Real.toNNReal_pos.mpr ht) hy z
    exact hd.differentiableWithinAt
  have hDer : Tendsto (deriv (pz t)) (𝓝[I] wall)
      (𝓝 (-(scalarScaleDensity a b c k wall)*C wall)) := by
    apply (hScale.neg.mul hC.tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hEq hy]
    unfold scalarBlockCEntry
    have hM := (scalarScaleDensity_pos a b c hk y).ne'
    field_simp
    rfl
  exact ⟨hT,C,hEq,hC,hNeumann,hasDerivWithinAt_Ici_of_tendsto_deriv hDiff hF hSide' (hDer.mono_left hLe)⟩
end InwardFlux

end InterlacingDiffusions.Stochastic.ScalarStartLaw
