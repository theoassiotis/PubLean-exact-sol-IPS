module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingCEntryTrace

/-! The genuine actual primal density time jet vanishes at a regular
absorbing right endpoint, with a natural or exit primal left endpoint.
The proof uses the right reflected-dual strip in the actual speed-L²
semigroup, retaining the complement sign of the right-side CDF. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

section ShrinkingStrip
variable {a b : ℝ → ℝ} {I : Set ℝ} {wall c k : ℝ}
  (W : ScalarOneWallExhaustion I false wall)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hk : 0 < k)

/-- The actual right side test collapses to the zero speed-L² vector at the reflecting wall. -/
theorem regularWallCDFSideIndicator_tendsto_zero_upper :
    Tendsto (regularWallCDFSideIndicator W R D hc hk)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
  let ν := scalarSpeedMeasure a b I c k
  let L := scalarEndpointStartFilter I (wall : EReal)
  obtain ⟨j,hj⟩ := W.covers c hc
  have hDom : Icc (W.cutoff j) wall \ {wall} ⊆ I := W.chart_subset j
  have hcJ : c ∈ Icc (W.cutoff j) wall :=
    ⟨hj.le,(W.strict_side_of_mem R.ordConnected D.endpoint_outside hc).le⟩
  have hSpeed := (D.continuousOn_scale_speed_compact R hDom (W.wall_gap j).le hcJ hk).2.1
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hSpeed
  have hVal : Tendsto (fun x : I => x.val) L (𝓝 wall) := by
    change Filter.map (fun x : I => x.val) L ≤ 𝓝 wall
    rw [show Filter.map (fun x : I => x.val) L = 𝓝[I] wall from
      map_val_scalarEndpointStartFilter_coe wall]
    exact nhdsWithin_le_nhds
  have hNear : ∀ᶠ x : I in L, W.cutoff j < x.val := hVal (Ioi_mem_nhds (W.wall_gap j))
  have hMass (x : I) (hx : W.cutoff j < x.val) :
      ν (Icc x.val wall) ≤ ENNReal.ofReal M * ENNReal.ofReal (wall-x.val) := by
    rw [show ν = volume.withDensity (fun x => ENNReal.ofReal (scalarSpeedWeight a b I c k x)) from rfl,
      withDensity_apply _ measurableSet_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc x.val wall, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hyI : y ∈ I
        · rw [scalarSpeedWeight,indicator_of_mem hyI]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using hM y ⟨hx.le.trans hy.1,hy.2⟩))
        · simp [scalarSpeedWeight,hyI]
      _ = _ := by rw [setLIntegral_const,Real.volume_Icc,mul_comm]
  have hDiff : Tendsto (fun x : I => ENNReal.ofReal (wall-x.val)) L (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := wall)).sub hVal)
    simpa only [sub_self,Function.comp_def,ENNReal.ofReal_zero] using h
  have hMajor : Tendsto (fun x : I => ENNReal.ofReal M * ENNReal.ofReal (wall-x.val)) L (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hDiff (Or.inr ENNReal.ofReal_ne_top)
  have hMassZero : Tendsto (fun x : I => ν (regularWallCDFSide false wall x.val)) L (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMajor
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hNear] with x hx
    exact (measure_mono Ioc_subset_Icc_self).trans (hMass x hx)
  have hReal : Tendsto (fun x : I => (ν (regularWallCDFSide false wall x.val)).toReal) L (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hMassZero
  have hNorm : Tendsto (fun x : I => ‖regularWallCDFSideIndicator W R D hc hk x‖) L (𝓝 0) := by
    have h := hReal.rpow_const_nhds_zero (p := (1 / (2 : ℝ≥0∞).toReal)) (by norm_num)
    simpa [regularWallCDFSideIndicator,norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞),measureReal_def] using h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
end ShrinkingStrip

section LocalRiesz
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerSigma a d I c k q₀.val = ⊤ ∨
    scalarFellerLowerN a d I c k q₀.val = ⊤)

local notation "ν" => scalarSpeedMeasure a d I c k
local notation "K" => Y.realTimeKernel hNull R D L hb hρ hNoise

include G hc hk q₀ u v huv hEnd in
/-- Every indicator-representing row of the actual one-wall kernel is
locally Lipschitz in Hilbert norm on each closed chart. -/
theorem oneWallRightRieszRows_lipschitzOn_chart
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

section PrimalTimeTrace
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk

include Y D hd q₀ hN hb hρ hNoise in
/-- The actual killed primal density has zero positive-time backward
jet at its single regular absorbing upper endpoint. -/
theorem actualLifetimeRegularDensityReal_timeDeriv_tendsto_regularAbsorbingRight
    {t : ℝ} (ht : 0 < t) (z : I) :
    Tendsto (fun y => deriv (fun r => p r y z.val) t) (𝓝[I] wall) (𝓝 0) := by
  let R' : ScalarDiffusionRegularOn a d I := { R.dual with drift := R.dual.drift.congr hd }
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hFeller := R'.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  have hEndD : scalarFellerLowerSigma a d I c kd q₀.val = ⊤ ∨
      scalarFellerLowerN a d I c kd q₀.val = ⊤ := by
    exact Or.inl (hFeller.1.trans ((R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property).trans hN))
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
    hn (W.strict_side_of_mem R.ordConnected D.endpoint_outside z.property)
  obtain ⟨M,hM⟩ := oneWallRightRieszRows_lipschitzOn_chart Y G R' D hNull hc hkd
    L hb hρ hNoise q₀ u v huv hEndD hδ n (q δ) (hq hδ)
  let U (y : I) (s x : ℝ) := Y.absorbedRealCDF s.toNNReal x y.val
  let V (y : I) (s x : ℝ) := p s y.val x
  let Vt (y : I) (s x : ℝ) := deriv (fun r => p r y.val x) s
  let g := regularWallCDFSideIndicator W R' D hc hkd
  let S (s : ℝ) := Y.l2Operator hNull R' D L hb hρ hNoise hc hkd s.toNNReal
  let A (s : ℝ) := -(deriv S (s-(δ : ℝ)))
  have hg : Tendsto g (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) :=
    regularWallCDFSideIndicator_tendsto_zero_upper W R' D hc hkd
  have hUt (y : I) (s : ℝ) (hs : (δ : ℝ) < s) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun u => U y u x) (inner ℂ (q δ x) (A s (g y))).re s := by
    have hStep := Y.hasDerivAt_realInner_l2Operator_shift R' D hNull hc hkd L hb hρ hNoise
      (q δ x) (g y) hs
    have hNeg := hStep.const_sub 1
    have hExpected : HasDerivAt (fun r => 1-(inner ℂ (q δ x) (S (r-(δ : ℝ)) (g y))).re)
        (inner ℂ (q δ x) (A s (g y))).re s := by
      simpa only [A,neg_apply,inner_neg_right,Complex.neg_re] using hNeg
    apply hExpected.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr' : (δ : ℝ) ≤ r := (show (δ : ℝ) < r from hr).le
    have hrs : δ ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (δ.coe_nonneg.trans hr')).2 hr'
    have he := Y.absorbedRealCDF_eq_fixedRiesz G R' D hNull hc hkd L hb hρ hNoise
      q₀ u v huv hEndD q hq hδ hrs (mem_insert_of_mem wall hx) y
    simp only [Bool.false_eq_true,ite_false,real_toNNReal_sub_coe hr'] at he
    exact he
  have hUz (y : I) (s : ℝ) (hs : (δ : ℝ) < s) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (U y s) (-V y s x) x := by
    have hs0 : 0 < s := δ.coe_nonneg.trans_lt hs
    have hPos := Real.toNNReal_pos.mpr hs0
    have hD := (actual_absorbedCDF_terminal_deriv F R hNull hc hk hPos y ⟨x,hx⟩).const_sub 1
    apply hD.congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with r hr
    have he := regularAbsorbing_oneWall_absorbedRealCDF_complement F Y R R' D hd hNull hc hk
      q₀ hN hPos y ⟨r,hr⟩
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

end InterlacingDiffusions.Stochastic.ScalarStartLaw
