module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightCDEntries
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingCEntryClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRegularDensityCJointJets
public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure

/-! Closed-wall spatial and time jets of the actual C entry at a single
regular absorbing primal right endpoint in (10)–(11). -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace ContDiff
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

/-- Mixed differentiation of a local Riesz action and its quantitative
bound on a target neighborhood. -/
private theorem mixed_time_derivative_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I S J : Set ℝ} (hI : IsOpen I) (hOrd : OrdConnected I) (hS : IsOpen S)
    (U p p' : ℝ → ℝ → ℝ) (q : ℝ → H) (A : ℝ → H) {M : ℝ≥0}
    (hQ : LipschitzOnWith M q J)
    (hUt : ∀ t ∈ S, ∀ z ∈ I, HasDerivAt (fun s => U s z) (inner ℂ (q z) (A t)).re t)
    (hUz : ∀ t ∈ S, ∀ z ∈ I, HasDerivAt (U t) (-p t z) z)
    (hPt : ∀ t ∈ S, ∀ z ∈ I, HasDerivAt (fun s => p s z) (p' t z) t)
    (hP : ContinuousOn (uncurry p) (S ×ˢ I)) (hP' : ContinuousOn (uncurry p') (S ×ˢ I))
    {t z : ℝ} (ht : t ∈ S) (hz : z ∈ I) (hJ : J ∈ 𝓝 z) :
    HasDerivAt (fun r => (inner ℂ (q r) (A t)).re) (-p' t z) z ∧
      ‖p' t z‖ ≤ (M : ℝ)*‖A t‖ := by
  have hDer := hasDerivAt_time_of_space_derivative hI hOrd hS
    (p := fun z t => U t z) (pt := fun z t => -p t z)
    (px := fun z t => (inner ℂ (q z) (A t)).re) (ptx := fun z t => -p' t z)
    (fun z hz t ht => hUz t ht z hz) (fun z hz t ht => hUt t ht z hz)
    (fun z hz t ht => (hPt t ht z hz).neg)
    (hP.neg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩))
    (hP'.neg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)) hz ht
  refine ⟨hDer,?_⟩
  have hDerivative : ‖deriv (fun r => (inner ℂ (q r) (A t)).re) z‖ ≤ (M : ℝ)*‖A t‖ := by
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards [hJ] with v hv
    have hLip : ‖q v-q z‖ ≤ (M : ℝ)*‖v-z‖ := by
      simpa only [dist_eq_norm] using hQ.dist_le_mul v hv z (mem_of_mem_nhds hJ)
    rw [← Complex.sub_re,← inner_sub_left,Real.norm_eq_abs]
    calc
      _ ≤ ‖inner ℂ (q v-q z) (A t)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖q v-q z‖*‖A t‖ := norm_inner_le_norm _ _
      _ ≤ ((M : ℝ)*‖A t‖)*‖v-z‖ := by
        simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hLip (norm_nonneg (A t))
  rwa [hDer.deriv,norm_neg] at hDerivative

section TimeTraces
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "kd" => (1/(a c*k))
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "actualP" => actualLifetimeRegularDensityReal X R hNull hc hk

local notation "actualPt" => regularAbsorbingPrimalTime X R hNull hc hk
local notation "actualPtt" => regularAbsorbingPrimalTimeSecond X R hNull hc hk

private theorem primal_density_eq_zero_of_notMem {x : ℝ} (hx : x ∉ I) (y : ℝ) :
    (fun t => actualP t x y) = 0 := by
  funext t
  unfold actualLifetimeRegularDensityReal actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity
    halfTimeRieszDensity
  simp [actualLifetimeRieszRow,hx]

private theorem primalTime_jets_eq_zero_of_notMem {x : ℝ} (hx : x ∉ I) (t y : ℝ) :
    actualPt t x y = 0 ∧ actualPtt t x y = 0 := by
  have he := primal_density_eq_zero_of_notMem X R hNull hc hk hx y
  have h1 (r : ℝ) : actualPt r x y = 0 := by simp [regularAbsorbingPrimalTime,he]
  exact ⟨h1 t,by simp [regularAbsorbingPrimalTimeSecond,h1]⟩

private theorem primalTime_hasDerivAt (x y : I) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => actualPt s x.val y.val) (actualPtt t x.val y.val) t := by
  let s := (t/4).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (by positivity)
  have hst : 2*(s : ℝ) < t := by
    change 2*((t/4).toNNReal : ℝ)<t
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  exact (actualLifetimeRegularDensityReal_time_deriv_hasDerivAt_anchor X R hNull hc hk hs hst x y).differentiableAt.hasDerivAt

include G Y R' D' hd hbd hρ hNoise q₀ u v huv hN in
/-- On any interior terminal chart and any positive time band the first
and second primal time jets are bounded by one constant times the actual
speed-L² norm of the dual's shrinking right-side test. -/
private theorem primalTime_locally_bounded_by_dualStrip
    (n : ℕ) {l r : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc l r, ∀ x y : I, y.val ∈ Ioo (W.lower n) (W.upper n) →
      ‖actualPt t x.val y.val‖ ≤ C*‖regularWallCDFSideIndicator W R' D' hc hkd x‖ ∧
      ‖actualPtt t x.val y.val‖ ≤ C*‖regularWallCDFSideIndicator W R' D' hc hkd x‖ := by
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
  obtain ⟨q,hq,_⟩ := Y.exists_realTimeKernel_rieszRows G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  let δ : ℝ≥0 := (l/2).toNNReal
  have hδ : 0 < δ := Real.toNNReal_pos.mpr (by positivity)
  have hδl : (δ : ℝ) < l := by
    change ((l/2).toNNReal : ℝ)<l
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  obtain ⟨M,hM⟩ := oneWallRightRieszRows_lipschitzOn_chart Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD hδ n (q δ) (hq hδ)
  let S (s : ℝ) := Y.l2Operator hNull R' D' L hbd hρ hNoise hc hkd s.toNNReal
  let A (s : ℝ) := -(deriv S (s-(δ : ℝ)))
  let A' (s : ℝ) := -(deriv (deriv S) (s-(δ : ℝ)))
  have hA : ContinuousOn A (Icc l r) :=
    (Y.l2Operator_deriv_continuousOn hNull R' D' L hbd hρ hNoise hc hkd).comp
      (continuous_id.sub continuous_const).continuousOn (fun s hs => sub_pos.mpr (hδl.trans_le hs.1)) |>.neg
  have hA' : ContinuousOn A' (Icc l r) := by
    let a₀ (s : ℝ) := (s-(δ : ℝ))/2
    let a₁ (s : ℝ) := s-(δ : ℝ)-a₀ s
    have hPos0 (s : ℝ) (hs : s ∈ Icc l r) : 0 < a₀ s := half_pos (sub_pos.mpr (hδl.trans_le hs.1))
    have hPos1 (s : ℝ) (hs : s ∈ Icc l r) : 0 < a₁ s := by
      change 0 < s-(δ : ℝ)-(s-(δ : ℝ))/2
      linarith [hδl.trans_le hs.1]
    have hC := Y.l2Operator_deriv_continuousOn hNull R' D' L hbd hρ hNoise hc hkd
    have h0 := hC.comp ((continuous_id.sub continuous_const).div_const (2:ℝ)).continuousOn
      (fun s hs => hPos0 s hs)
    have h1 := hC.comp ((continuous_id.sub continuous_const).sub
      ((continuous_id.sub continuous_const).div_const (2:ℝ))).continuousOn (fun s hs => hPos1 s hs)
    apply (h0.mul h1).neg.congr
    intro s hs
    exact congrArg Neg.neg ((Y.l2Operator_hasDerivAt_deriv hNull R' D' L hbd hρ hNoise hc hkd
      (hPos0 s hs) (sub_pos.mp (hPos1 s hs))).deriv)
  obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨C₁,hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'
  let C := max 0 (max C₀ C₁)
  have hCC : 0 ≤ C := le_max_left _ _
  refine ⟨(M : ℝ)*C,mul_nonneg M.coe_nonneg hCC,?_⟩
  intro t ht x y hy
  have hJ := Icc_mem_nhds hy.1 hy.2
  let g := regularWallCDFSideIndicator W R' D' hc hkd x
  let U (s z : ℝ) := Y.absorbedRealCDF s.toNNReal z x.val
  let U₁ (s z : ℝ) := (inner ℂ (q δ z) (A s g)).re
  let V (s z : ℝ) := actualP s x.val z
  let V₁ (s z : ℝ) := actualPt s x.val z
  let V₂ (s z : ℝ) := actualPtt s x.val z
  let Dom := Ioi (δ : ℝ) ×ˢ I
  have hUt (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (fun u => U u z) (U₁ s z) s := by
    have hStep := Y.hasDerivAt_realInner_l2Operator_shift R' D' hNull hc hkd L hbd hρ hNoise
      (q δ z) g hs
    have hNeg := hStep.const_sub 1
    have hExpected : HasDerivAt (fun r => 1-(inner ℂ (q δ z) (S (r-(δ : ℝ)) g)).re) (U₁ s z) s := by
      simpa only [U₁,A,neg_apply,inner_neg_right,Complex.neg_re] using hNeg
    apply hExpected.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr' : (δ : ℝ) ≤ r := (show (δ : ℝ) < r from hr).le
    have hrs : δ ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (δ.coe_nonneg.trans hr')).2 hr'
    have he := Y.absorbedRealCDF_eq_fixedRiesz G R' D' hNull hc hkd L hbd hρ hNoise
      q₀ u v huv hEndD q hq hδ hrs (mem_insert_of_mem wall hz) x
    simp only [Bool.false_eq_true,ite_false,real_toNNReal_sub_coe hr'] at he
    exact he
  have hUz (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (U s) (-V s z) z := by
    have hp := Real.toNNReal_pos.mpr (δ.coe_nonneg.trans_lt (show (δ : ℝ) < s from hs))
    apply ((actual_absorbedCDF_terminal_deriv X R hNull hc hk hp x ⟨z,hz⟩).const_sub 1).congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hz] with z' hz'
    have he := regularAbsorbing_oneWall_absorbedRealCDF_complement X Y R R' D' hd hNull hc hk q₀ hN hp x ⟨z',hz'⟩
    change U s z' = 1-X.absorbedRealCDF s.toNNReal x.val z'
    change X.absorbedRealCDF s.toNNReal x.val z' = 1-U s z' at he
    linarith only [he]
  have hVt (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (fun r => V r z) (V₁ s z) s :=
    actualLifetimeRegularDensityReal_hasDerivAt_time X R hNull hc hk
      (δ.coe_nonneg.trans_lt (show (δ : ℝ)<s from hs)) x ⟨z,hz⟩
  have hV₁t (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (fun r => V₁ r z) (V₂ s z) s :=
    primalTime_hasDerivAt X R hNull hc hk x ⟨z,hz⟩ (δ.coe_nonneg.trans_lt (show (δ : ℝ)<s from hs))
  let e (r : ℝ × ℝ) : ℝ × ℝ × ℝ := (r.1,x.val,r.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hV : ContinuousOn (uncurry V) Dom := fun z hz =>
    ((actualLifetimeRegularDensityReal_continuousAt X R hNull hc hk (z := e z)
      (δ.coe_nonneg.trans_lt hz.1) x.property hz.2).comp he.continuousAt).continuousWithinAt
  have hV₁ : ContinuousOn (uncurry V₁) Dom := fun z hz =>
    ((actualLifetimeRegularDensityReal_time_deriv_continuousAt X R hNull hc hk (z := e z)
      (δ.coe_nonneg.trans_lt hz.1) x.property hz.2).comp he.continuousAt).continuousWithinAt
  have hV₂ : ContinuousOn (uncurry V₂) Dom := fun z hz =>
    ((actualLifetimeRegularDensityReal_second_time_deriv_continuousAt X R hNull hc hk (z := e z)
      (δ.coe_nonneg.trans_lt hz.1) x.property hz.2).comp he.continuousAt).continuousWithinAt
  have hMix (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (U₁ s) (-V₁ s z) z := by
    exact hasDerivAt_time_of_space_derivative R.isOpen R.ordConnected isOpen_Ioi
      (p := fun z t => U t z) (pt := fun z t => -V t z)
      (px := fun z t => U₁ t z) (ptx := fun z t => -V₁ t z)
      (fun z hz t ht => hUz t ht z hz) (fun z hz t ht => hUt t ht z hz)
      (fun z hz t ht => (hVt t ht z hz).neg)
      (hV.neg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩))
      (hV₁.neg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)) hz hs
  have hU₁t (s : ℝ) (hs : s ∈ Ioi (δ : ℝ)) (z : ℝ) (_hz : z ∈ I) :
      HasDerivAt (fun u => U₁ u z) (inner ℂ (q δ z) (A' s g)).re s := by
    have hs' : 0 < s-(δ : ℝ) := sub_pos.mpr hs
    have hop := (Y.l2Operator_hasDerivAt_deriv hNull R' D' L hbd hρ hNoise hc hkd
      (half_pos hs') (half_lt_self hs')).differentiableAt.hasDerivAt
    have hShift := hop.scomp_of_eq s ((hasDerivAt_id s).sub_const (δ : ℝ)) rfl
    simp only [one_smul] at hShift
    let H := Lp ℂ 2 (scalarSpeedMeasure a d I c kd)
    let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H g).restrictScalars ℝ
    let pair : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (q δ z)).restrictScalars ℝ)
    exact (pair.comp ev).hasFDerivAt.comp_hasDerivAt s hShift.neg
  have htδ : t ∈ Ioi (δ : ℝ) := hδl.trans_le ht.1
  have hb0 := (mixed_time_derivative_bound R.isOpen R.ordConnected isOpen_Ioi U V V₁
    (q δ) (fun s => A s g) hM hUt hUz hVt hV hV₁ htδ y.property hJ).2
  have hb1 := (mixed_time_derivative_bound R.isOpen R.ordConnected isOpen_Ioi U₁ V₁ V₂
    (q δ) (fun s => A' s g) hM hU₁t hMix hV₁t hV₁ hV₂ htδ y.property hJ).2
  constructor
  · exact hb0.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (((A t).le_opNorm g).trans (mul_le_mul_of_nonneg_right
        ((hC₀ t ht).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg g))) M.coe_nonneg)
  · exact hb1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (((A' t).le_opNorm g).trans (mul_le_mul_of_nonneg_right
        ((hC₁ t ht).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg g))) M.coe_nonneg)


private theorem primalTime_continuous_closedWall
    (f : ℝ → ℝ → ℝ → ℝ)
    (hInterior : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 → q.2.1 ∈ I → q.2.2 ∈ I →
      ContinuousAt (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2) q)
    (hWall : ∀ t y : ℝ, f t wall y = 0)
    (hBound : ∀ n (l r : ℝ), 0 < l → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc l r, ∀ x y : I, y.val ∈ Ioo (W.lower n) (W.upper n) →
        ‖f t x.val y.val‖ ≤ C*‖regularWallCDFSideIndicator W R' D' hc hkd x‖) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2)
      (Ioi (0:ℝ) ×ˢ (insert wall I ×ˢ I)) := by
  intro z hz
  have ht : 0 < z.1 := hz.1
  have hy : z.2.2 ∈ I := hz.2.2
  by_cases hx : z.2.1 ∈ I
  · exact (hInterior z ht hx hy).continuousWithinAt
  have hxe : z.2.1 = wall := hz.2.1.resolve_right hx
  have hyw : z.2.2 < wall := W.strict_side_of_mem R'.ordConnected D'.endpoint_outside hy
  obtain ⟨n,hn⟩ := W.covers z.2.2 hy
  have hChart : Ioo (W.lower n) (W.upper n) ∈ 𝓝 z.2.2 :=
    Ioo_mem_nhds hn hyw
  obtain ⟨C,hC,hEstimate⟩ := hBound n (z.1/2) (z.1+1) (by positivity)
  change Tendsto _ _ (𝓝 (f z.1 z.2.1 z.2.2))
  rw [hxe,hWall]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let Lx := scalarEndpointStartFilter I (wall : EReal)
  let H (x : ℝ) := ∀ hx : x ∈ I, ‖regularWallCDFSideIndicator W R' D' hc hkd ⟨x,hx⟩‖ < ε/(C+1)
  have hD : Tendsto (fun x : I => ‖regularWallCDFSideIndicator W R' D' hc hkd x‖) Lx (𝓝 (0:ℝ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (regularWallCDFSideIndicator_tendsto_zero_upper W R' D' hc hkd)
  have hE : ∀ᶠ x : I in Lx, H x.val := by
    filter_upwards [hD (Iio_mem_nhds (show 0 < ε/(C+1) from div_pos hε (by positivity)))] with x hx
    exact fun _ => hx
  have hI : ∀ᶠ x in 𝓝[I] wall, H x := by
    rw [← map_val_scalarEndpointStartFilter_coe (I := I) wall]
    exact hE
  have hFilter : ∀ᶠ x in 𝓝 wall, x ∈ I → H x := eventually_nhdsWithin_iff.mp hI
  have hX' : ∀ᶠ x in 𝓝 z, x.2.1 ∈ I → H x.2.1 := by
    exact (continuous_snd.fst.continuousAt (x := z)).tendsto.eventually
      (p := fun x : ℝ => x ∈ I → H x) (by simpa only [hxe] using hFilter)
  have hT := (continuous_fst.continuousAt (x := z)).tendsto.eventually
      (Icc_mem_nhds (show z.1/2 < z.1 by linarith) (lt_add_one z.1))
  have hZ := (continuous_snd.snd.continuousAt (x := z)).tendsto.eventually hChart
  filter_upwards [self_mem_nhdsWithin,hT.filter_mono nhdsWithin_le_nhds,
    hX'.filter_mono nhdsWithin_le_nhds,hZ.filter_mono nhdsWithin_le_nhds] with y hy hyt hyx hyz
  rw [dist_zero_right]
  by_cases hyi : y.2.1 ∈ I
  · have hq := hyx hyi hyi
    have hq' := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hq
    have hnorm := norm_nonneg (regularWallCDFSideIndicator W R' D' hc hkd ⟨y.2.1,hyi⟩)
    exact (hEstimate y.1 hyt ⟨y.2.1,hyi⟩ ⟨y.2.2,hy.2.2⟩ hyz).trans_lt (by nlinarith)
  · have hye : y.2.1 = wall := hy.2.1.resolve_right hyi
    simpa [hye,hWall] using hε

include G Y R' D' hd hbd hρ hNoise q₀ u v huv hN in
/-- The actual first two primal time derivatives extend jointly continuously
to the absorbing right wall, where both vanish. -/
theorem regularAbsorbingRightPrimalTime_jets_continuous_closedWall :
    (ContinuousOn (fun z : ℝ × ℝ × ℝ => actualPt z.1 z.2.1 z.2.2)
      (Ioi (0:ℝ) ×ˢ (insert wall I ×ˢ I))) ∧
    (ContinuousOn (fun z : ℝ × ℝ × ℝ => actualPtt z.1 z.2.1 z.2.2)
      (Ioi (0:ℝ) ×ˢ (insert wall I ×ˢ I))) := by
  constructor
  · refine primalTime_continuous_closedWall (W := W) R R' D' hc hk actualPt
      (fun z => actualLifetimeRegularDensityReal_time_deriv_continuousAt X R hNull hc hk (z := z))
      (fun t y => (primalTime_jets_eq_zero_of_notMem X R hNull hc hk D'.endpoint_outside t y).1) ?_
    intro n l r hl
    obtain ⟨C,hC,hB⟩ := primalTime_locally_bounded_by_dualStrip X Y G R R' D' hd hNull hc hk L hbd hρ
      hNoise q₀ u v huv hN n hl (r := r)
    exact ⟨C,hC,fun t ht x y hy => (hB t ht x y hy).1⟩
  · refine primalTime_continuous_closedWall (W := W) R R' D' hc hk actualPtt
      (fun z => actualLifetimeRegularDensityReal_second_time_deriv_continuousAt X R hNull hc hk (z := z))
      (fun t y => (primalTime_jets_eq_zero_of_notMem X R hNull hc hk D'.endpoint_outside t y).2) ?_
    intro n l r hl
    obtain ⟨C,hC,hB⟩ := primalTime_locally_bounded_by_dualStrip X Y G R R' D' hd hNull hc hk L hbd hρ
      hNoise q₀ u v huv hN n hl (r := r)
    exact ⟨C,hC,fun t ht x y hy => (hB t ht x y hy).2⟩
variable (D : ScalarRegularEndpointLimits a b I wall)

include W R hc hk D in
private theorem primal_speed_continuousOn_closedWall :
    ContinuousOn (scalarSpeedDensity a b c k) (insert wall I) := by
  intro x hx
  rcases hx with hx | hx
  · subst x
    obtain ⟨n,hn⟩ := W.covers c hc
    have hSide (y : ℝ) (hy : y ∈ I) : y < wall := W.strict_side_of_mem R.ordConnected D.endpoint_outside hy
    have hcJ : c ∈ Icc (W.lower n) (W.upper n) := ⟨(show W.cutoff n < c from hn).le,(hSide c hc).le⟩
    have hSpeed := (D.continuousOn_scale_speed_compact R (W.chart_subset n)
      (W.lower_lt_upper n).le hcJ hk).2.1
    apply (hSpeed wall ⟨(W.wall_gap n).le,le_rfl⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (W.wall_gap n))] with y hy h
    exact ⟨h.le,hy.elim (fun hy => le_of_eq hy) (fun hy => (hSide y hy).le)⟩
  · exact (((R.speedDensity_continuousOn hc hk) x hx).continuousAt
      (R.isOpen.mem_nhds hx)).continuousWithinAt

private theorem ordered_source_integral_hasDerivAt
    {J : Set ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (J ×ˢ Ioi (0 : ℝ)))
    (hg : ContinuousOn (uncurry g) (J ×ˢ Ioi (0 : ℝ)))
    (hDer : ∀ x ∈ J, ∀ t, 0 < t → HasDerivAt (f x) (g x t) t)
    {x u t : ℝ} (hx : uIcc x u ⊆ J) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ r in x..u, f r s) (∫ r in x..u, g r t) t := by
  rcases le_total x u with h | h
  · rw [uIcc_of_le h] at hx
    exact hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht
      (hf.mono (prod_mono hx Subset.rfl)) (hg.mono (prod_mono hx Subset.rfl))
      (fun y hy s hs => hDer y (hx hy) s hs)
  · rw [uIcc_comm,uIcc_of_le h] at hx
    have hh := (hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht
      (hf.mono (prod_mono hx Subset.rfl)) (hg.mono (prod_mono hx Subset.rfl))
      (fun y hy s hs => hDer y (hx hy) s hs)).neg
    rw [← intervalIntegral.integral_symm] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun r => intervalIntegral.integral_symm u x)

include D G Y R' D' hd hbd hρ hNoise q₀ u v huv hN in
/-- The actual scale derivative C entry continues jointly in positive time
and the terminal coordinate across the physical reflecting dual wall.
Its first inward derivative vanishes, and it solves the actual dual backward
equation up to that wall on every compact chart. -/
theorem exists_regularAbsorbingRight_CEntry_closed_backward_jets :
    let C (z : I) := scalarBlockCEntry a b c k (fun t x => actualP t x z.val)
    ∃ F : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (F z t) (C z t) I) ∧
      (∀ z t, 0 < t → ContinuousWithinAt (F z t) I wall) ∧
      ∀ n : ℕ, ∃ J : C12JointFamilyOn
        (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n))
        (fun z t x => F z t (oneWallRegularArgument false wall x)),
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + d x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → (J.jets z).space t wall 1 = 0) := by
  let S := Ioi (0 : ℝ)
  let K := insert wall I
  let x₀ := W.cutoff 0
  have hx₀ : x₀ ∈ I := W.cutoff_mem 0
  let C (z : I) := scalarBlockCEntry a b c k (fun t x => actualP t x z.val)
  let speed := scalarSpeedDensity a b c k
  let f (z : I) (t x : ℝ) := speed x * actualPt t x z.val
  let g (z : I) (t x : ℝ) := speed x * actualPtt t x z.val
  have hDiffInt : ∀ z t, 0 < t → ∀ x ∈ I, HasDerivAt (C z t) (-f z t x) x := by
    obtain ⟨J,hT,hP⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets X R hNull hc hk
    intro z t ht x hx
    have hh := R.hasDerivAt_space_scalarBlockCEntry isOpen_Ioi hc hk (J.jets z) ht hx (hP z t x ⟨ht,hx⟩)
    rw [hT z] at hh
    convert hh using 1
    simp only [f,speed,scalarSpeedDensity,regularAbsorbingPrimalTime,div_eq_mul_inv]
    ring
  obtain ⟨J₀,hJ₀⟩ := exists_actualLifetimeRegularDensityReal_CEntry_joint_jets X R hNull hc hk
  let F (z : I) (t x : ℝ) := C z t x₀ + ∫ y in x..x₀, f z t y
  let Ft (z : I) (t x : ℝ) := (J₀.jets z).time t x₀ + ∫ y in x..x₀, g z t y
  let Fx (z : I) (t x : ℝ) := -f z t x
  have hSpeed : ContinuousOn speed K := primal_speed_continuousOn_closedWall (W := W) R hc hk D
  obtain ⟨hPt,hPtt⟩ := regularAbsorbingRightPrimalTime_jets_continuous_closedWall
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN
  have hWrap {h : ℝ → ℝ → ℝ → ℝ}
      (hh : ContinuousOn (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2) (S ×ˢ (K ×ˢ I))) :
      ContinuousOn (fun q : ℝ × ℝ × ℝ => speed q.2.1 * h q.1 q.2.1 q.2.2)
        (S ×ˢ (K ×ˢ I)) :=
    (hSpeed.comp continuous_snd.fst.continuousOn (fun _ hq => hq.2.1)).mul hh
  have hf := hWrap hPt
  have hg := hWrap hPtt
  have hInt {x : ℝ} (hx : x ∈ K) : uIcc x x₀ ⊆ K := by
    rcases hx with (rfl | hx)
    · rw [uIcc_of_ge (W.wall_gap 0).le]
      exact W.chart_subset_state 0
    · exact (R.ordConnected.uIcc_subset hx hx₀).trans (subset_insert _ _)
  have hSection {h : ℝ → ℝ → ℝ → ℝ}
      (hh : ContinuousOn (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2) (S ×ˢ (K ×ˢ I)))
      (z : I) : ContinuousOn (fun q : ℝ × ℝ => h q.2 q.1 z.val) (K ×ˢ S) :=
    hh.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousOn
      (fun _ hq => ⟨hq.2,hq.1,z.property⟩)
  have hTimeIntegrand (z : I) (x : ℝ) (hx : x ∈ K) (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r => f z r x) (g z s x) s := by
    rcases hx with (rfl | hx)
    · have hzero (t : ℝ) := primalTime_jets_eq_zero_of_notMem X R hNull hc hk D.endpoint_outside t z.val
      have hz (t : ℝ) : f z t x = 0 := by simp [f,(hzero t).1]
      have hzg : g z s x = 0 := by simp [g,(hzero s).2]
      rw [hzg,show (fun r => f z r x) = fun _ => 0 from funext hz]
      exact hasDerivAt_const _ _
    · exact (primalTime_hasDerivAt X R hNull hc hk ⟨x,hx⟩ z hs).const_mul _
  have hfSection (z : I) : ContinuousOn (uncurry (fun x t => f z t x)) (K ×ˢ S) :=
    hSection (h := fun t x y => speed x * actualPt t x y) hf z
  have hgSection (z : I) : ContinuousOn (uncurry (fun x t => g z t x)) (K ×ˢ S) :=
    hSection (h := fun t x y => speed x * actualPtt t x y) hg z
  have hTime (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ K) :
      HasDerivAt (fun s => F z s x) (Ft z t x) t :=
    ((J₀.jets z).hasDerivAt_time t x₀ ⟨ht,hx₀⟩).add
      (ordered_source_integral_hasDerivAt (hfSection z) (hgSection z)
        (hTimeIntegrand z) (hInt hx) ht)
  have hEq (z : I) (t : ℝ) (ht : 0 < t) : EqOn (F z t) (C z t) I := by
    intro x hx
    have hX := R.ordConnected.uIcc_subset hx hx₀
    have hC : ContinuousOn (f z t) (uIcc x x₀) :=
      hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ hq => ⟨ht,Or.inr (hX hq),z.property⟩)
    have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hDiffInt z t ht y (hX hy)) (hC.neg.intervalIntegrable)
    rw [intervalIntegral.integral_neg] at hIntegral
    unfold F
    linarith only [hIntegral]
  have hWall (z : I) (t : ℝ) (_ht : 0 < t) : Fx z t wall = 0 := by
    simp [Fx,f,(primalTime_jets_eq_zero_of_notMem X R hNull hc hk D.endpoint_outside t z.val).1]
  have hSecond (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (Fx z t) ((J₀.jets z).hessian t x 1 1) x := by
    apply ((J₀.jets z).scalar_hasDerivAt_second (isOpen_Ioi.prod R.isOpen) ⟨ht,hx⟩).congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    exact (hDiffInt z t ht y hy).deriv.symm
  have hGen (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      a x * deriv (Fx z t) x + d x * Fx z t x = Ft z t x := by
    have hTime₀ := (J₀.jets z).hasDerivAt_time t x ⟨ht,hx⟩
    have hTime₁ := (hTime z t ht x (Or.inr hx)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hEq z s hs hx).symm :
        (fun s => C z s x) =ᶠ[𝓝 t] (fun s => F z s x))
    have hSp₀ := (J₀.jets z).scalar_hasDerivAt_space ⟨ht,hx⟩
    have hSpEq : (J₀.jets z).space t x 1 = Fx z t x := hSp₀.unique (hDiffInt z t ht x hx)
    have hTEq : (J₀.jets z).time t x = Ft z t x := hTime₀.unique hTime₁
    rw [(hSecond z t ht x hx).deriv,hd hx,← hSpEq,← hTEq]
    exact (hJ₀ z t x ⟨ht,hx⟩).symm
  have hChart (n : ℕ) :
      let J := Icc (W.lower n) (W.upper n)
      let Q := (S ×ˢ J) ×ˢ (univ : Set I)
      ContinuousOn (fun q : (ℝ × ℝ) × I => F q.2 q.1.1 q.1.2) Q ∧
      ContinuousOn (fun q : (ℝ × ℝ) × I => Ft q.2 q.1.1 q.1.2) Q ∧
      ContinuousOn (fun q : (ℝ × ℝ) × I => Fx q.2 q.1.1 q.1.2) Q ∧
      ∀ z t, 0 < t → ∀ x ∈ J, HasDerivWithinAt (F z t) (Fx z t x) J x := by
    let J := Icc (W.lower n) (W.upper n)
    let Q := (S ×ˢ J) ×ˢ (univ : Set I)
    have hxJ : x₀ ∈ J :=
      W.chart_mono (Nat.zero_le n) ⟨le_rfl,(W.wall_gap 0).le⟩
    let A (q : (ℝ × ℝ) × I) := ((q.1.1,x₀),q.2)
    have hA : Continuous A := (continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd
    have hAmap : MapsTo A Q ((S ×ˢ I) ×ˢ (univ : Set I)) :=
      fun _ hq => ⟨⟨hq.1.1,hx₀⟩,hq.2⟩
    let j (q : ((ℝ × ℝ) × I) × ℝ) : ℝ × ℝ × ℝ := (q.1.1.1,q.2,q.1.2.val)
    have hj : Continuous j := continuous_fst.fst.fst.prodMk
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst.snd))
    have hjmap : MapsTo j (Q ×ˢ J) (S ×ˢ (K ×ˢ I)) :=
      fun q hq => ⟨hq.1.1.1,W.chart_subset_state n hq.2,q.1.2.property⟩
    have hJWrap {h : ℝ → ℝ → ℝ → ℝ}
        (hh : ContinuousOn (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2) (S ×ˢ (K ×ˢ I))) :
        ContinuousOn (fun q : (ℝ × ℝ) × I => ∫ y in q.1.2..x₀, h q.1.1 y q.2.val) Q :=
      continuousOn_intervalIntegral_param (Q := Q) (W.lower_lt_upper n).le
        (g := fun q y => h q.1.1 y q.2.val) (hh.comp hj.continuousOn hjmap) continuous_fst.snd.continuousOn continuousOn_const
        (fun _ hq => hq.1.2) (fun _ _ => hxJ)
    have hF : ContinuousOn (fun q : (ℝ × ℝ) × I => F q.2 q.1.1 q.1.2) Q :=
      (J₀.value.comp hA.continuousOn hAmap).add
        (hJWrap (h := fun t x y => speed x * actualPt t x y) hf)
    have hFt : ContinuousOn (fun q : (ℝ × ℝ) × I => Ft q.2 q.1.1 q.1.2) Q :=
      (J₀.time.comp hA.continuousOn hAmap).add
        (hJWrap (h := fun t x y => speed x * actualPtt t x y) hg)
    have hFx : ContinuousOn (fun q : (ℝ × ℝ) × I => Fx q.2 q.1.1 q.1.2) Q :=
      (hf.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
        (fun q hq => ⟨hq.1.1,W.chart_subset_state n hq.1.2,q.2.property⟩)).neg
    refine ⟨hF,hFt,hFx,?_⟩
    intro z t ht x hx
    have hfJ : ContinuousOn (f z t) J :=
      hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ hy => ⟨ht,W.chart_subset_state n hy,z.property⟩)
    let π := projIcc (W.lower n) (W.upper n) (W.lower_lt_upper n).le
    let f' (y : ℝ) := f z t (π y).val
    have hfc : Continuous f' := (continuousOn_iff_continuous_domRestrict.mp hfJ).comp continuous_projIcc
    have hfe (y : ℝ) (hy : y ∈ J) : f' y = f z t y := by
      change f z t (π y).val = f z t y
      rw [show (π y).val = y from congrArg Subtype.val (projIcc_of_mem _ hy)]
    have hfd := intervalIntegral.integral_hasDerivAt_left
      (hfc.intervalIntegrable x x₀) (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
    rw [hfe x hx] at hfd
    apply (hfd.const_add (C z t x₀)).hasDerivWithinAt.congr
    · intro y hy
      unfold F
      congr 1
      apply intervalIntegral.integral_congr
      intro w hw
      exact (hfe w (ordConnected_Icc.uIcc_subset hy hxJ hw)).symm
    · unfold F
      congr 1
      apply intervalIntegral.integral_congr
      intro w hw
      exact (hfe w (ordConnected_Icc.uIcc_subset hx hxJ hw)).symm
  refine ⟨F,hEq,?_,?_⟩
  · intro z t ht
    have hBase := (hChart 0).1.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hx => ⟨⟨ht,hx⟩,mem_univ z⟩)
    apply (hBase wall ⟨(W.wall_gap 0).le,le_rfl⟩).mono_of_mem_nhdsWithin
    have hs (y : ℝ) (hy : y ∈ I) : y < wall := W.strict_side_of_mem R.ordConnected D.endpoint_outside hy
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (W.wall_gap 0))] with x hx hxl
    exact ⟨hxl.le,(hs x hx).le⟩
  · intro n
    obtain ⟨hF,hFt,hFx,hx⟩ := hChart n
    have ht : ∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        HasDerivAt (fun s => F z s x) (Ft z t x) t :=
      fun z t ht x hx => hTime z t ht x (W.chart_subset_state n hx)
    have hDiff (z : I) (t : ℝ) (ht : 0 < t) : DifferentiableOn ℝ (Fx z t) I :=
      fun x hx => (hSecond z t ht x hx).differentiableAt.differentiableWithinAt
    let J := oneWall_upperC12JointFamilyOfGenerator R' D' (W.lower_lt_upper n)
      (W.chart_subset n) F Ft Fx hF hFt hFx ht hx hDiff hGen hWall
    have hJets (z : I) (t x : ℝ) (hxI : x ∈ Icc (W.lower n) (W.upper n)) :
        (J.jets z).time t x = Ft z t x ∧ (J.jets z).space t x 1 = Fx z t x ∧
        (J.jets z).hessian t x 1 1 = oneWallSecondJet a d Ft Fx z t x := by
      change x ∈ Icc (W.cutoff n) wall at hxI
      simp [J,oneWall_upperC12JointFamilyOfGenerator,upperNeumannEvenJointFamily,
        C12JointFamilyOn.mono,C12JetsOn.mono,C12JointFamilyOn.comp_space_linear,C12JetsOn.comp_space_linear,
        lowerNeumannEvenJointFamily,lowerNeumannEvenJets,lowerNeumannEven,
        lowerNeumannOdd_of_le _ (neg_le_neg hxI.2),lowerNeumannArgument_of_le (neg_le_neg hxI.2)]
    refine ⟨J,?_,?_⟩
    · intro z t ht x hxI
      obtain ⟨h₀,h₁,h₂⟩ := hJets z t x hxI
      rw [h₀,h₁,h₂]
      exact (oneWallSecondJet_generator R' D' (W.chart_subset n) Ft Fx z t hxI).symm
    · intro z t ht
      exact (hJets z t wall ⟨(W.wall_gap n).le,le_rfl⟩).2.1.trans (hWall z t ht)



include D G Y R' D' hd hbd hρ hNoise q₀ u v huv hN in
/-- Full closed-wall jets of the C entry, with the actual C/D identity
against the same reflecting-dual density as the lower D row. -/
theorem exists_regularAbsorbingRight_CEntry_closed_jets_of_normalized_D :
    let mhat := scalarScaleDensity a b c k
    let phat := Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
    ∃ F : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (F z t)
        (fun y => diffusionTerminalC (actualLifetimeRegularDensity X R hNull hc hk t.toNNReal)
          mhat y z.val) I) ∧
      (∀ (z : I) t, 0 < t → ∀ y ∈ insert wall I,
        HasDerivAt (fun w => phat t.toNNReal u v y w / mhat w) (F z t y) z.val) ∧
      ∀ n : ℕ, ∃ J : C12JointFamilyOn
        (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n))
        (fun z t x => F z t (oneWallRegularArgument false wall x)),
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + d x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → (J.jets z).space t wall 1 = 0) := by
  dsimp only
  obtain ⟨F,hEq,hCont,hJets⟩ := exists_regularAbsorbingRight_CEntry_closed_backward_jets X Y G R R' D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hN D
  have hEqPhysical (z : I) (t : ℝ) (ht : 0 < t) :
      EqOn (F z t) (fun y => diffusionTerminalC
        (actualLifetimeRegularDensity X R hNull hc hk t.toNNReal) (scalarScaleDensity a b c k) y z.val) I := by
    intro y hy
    rw [hEq z t ht hy]
    unfold diffusionTerminalC scalarBlockCEntry actualLifetimeRegularDensityReal
    ring
  have hWall : wall ∈ closure I := by
    apply closure_mono (W.inside 0)
    change wall ∈ closure (Ico (W.cutoff 0) wall)
    rw [closure_Ico (W.wall_gap 0).ne]
    exact ⟨(W.wall_gap 0).le,le_rfl⟩
  refine ⟨F,hEqPhysical,?_,hJets⟩
  intro z t ht y hy
  rcases hy with (rfl | hy)
  · exact regularAbsorbingRight_hasDerivAt_wall_normalized_D_eq_C X Y G R R' D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN hWall (Real.toNNReal_pos.mpr ht) z (F z t)
      (hEqPhysical z t ht) (hCont z t ht)
  · rw [hEqPhysical z t ht hy]
    exact regularAbsorbingRight_hasDerivAt_normalized_D_eq_C X Y G R R' D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN (Real.toNNReal_pos.mpr ht) ⟨y,hy⟩ z

end TimeTraces
end InterlacingDiffusions.Stochastic.ScalarStartLaw
