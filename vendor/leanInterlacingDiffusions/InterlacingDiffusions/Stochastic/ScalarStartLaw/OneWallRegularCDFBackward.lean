module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerCDFBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAveragePoisson
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Backward jets for the actual full cumulative row of a continued
one-wall scalar law, on positive times and interior start coordinates. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {E' : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E' hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

open Function InterlacingDiffusions.Analysis

local notation "K" => F.realStartKernel hNull R D L hb hρ hnoise
local notation "U" => (fun (r : ℝ) x y => F.absorbedRealCDF (Real.toNNReal r) x y)
local notation "hkDual" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc hkDual

include G hNull R D L hb hρ hnoise hc hk hq hEnd in
theorem absorbedRealCDF_continuousOn_time_start (z : I) :
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 z.val) (Ioi 0 ×ˢ I) := by
  let e (p : ℝ × ℝ) := (p.1,p.2,z.val)
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact (F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd).comp
    he.continuousOn (fun _ hp => ⟨hp.1,hp.2,z.property⟩)

private theorem absorbedRealCDF_eq_regularWall_side_integral (z : I) (r x : ℝ)
    (hx : x ∈ I) :
    let g := (regularWallCDFSide isLower wall z.val).indicator (fun _ => (1 : ℝ))
    let u := ∫ y, g y ∂K (x,r.toNNReal)
    U r x z.val = if isLower then u else 1 - u := by
  let J := regularWallCDFSide isLower wall z.val
  let g := J.indicator (fun _ => (1 : ℝ))
  change F.absorbedRealCDF r.toNNReal x z.val =
    if isLower then (∫ y, g y ∂K (x,r.toNNReal)) else 1 - ∫ y, g y ∂K (x,r.toNNReal)
  rw [show F.absorbedRealCDF r.toNNReal x z.val =
      if isLower then (F.law ⟨x,mem_insert_of_mem wall hx⟩ r.toNNReal).real J
      else 1 - (F.law ⟨x,mem_insert_of_mem wall hx⟩ r.toNNReal).real J from
    F.absorbedRealCDF_eq_regularWall_side_law R D ⟨x,mem_insert_of_mem wall hx⟩ r.toNNReal z]
  rw [show (∫ y, g y ∂K (x,r.toNNReal)) = (K (x,r.toNNReal)).real J from
    integral_indicator_one (measurableSet_regularWallCDFSide isLower wall z.val)]
  rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise _ (mem_insert_of_mem wall hx)]

include G hNull R D L hb hρ hnoise hc hk hq hEnd in
private theorem timePrimitive_regularWall_side_poisson (z : I) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    let g := (regularWallCDFSide isLower wall z.val).indicator (fun _ => (1 : ℝ))
    let u (r : ℝ) (x : ℝ) := ∫ y, g y ∂K (x,r.toNNReal)
    let v (x : ℝ) := ∫ r in Ioc s t, u r x
    EqOn (scalarDiffusionGenerator a b v) (fun x => u t x - u s x) I := by
  let J := regularWallCDFSide isLower wall z.val
  let g := J.indicator (fun _ => (1 : ℝ))
  let u (r : ℝ) (x : ℝ) := ∫ y, g y ∂K (x,r.toNNReal)
  let v (x : ℝ) := ∫ r in Ioc s t, u r x
  have hJ := measurableSet_regularWallCDFSide isLower wall z.val
  have hg : Measurable g := measurable_const.indicator hJ
  have hG (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ J <;> simp [g,hx]
  have hMass (r x : ℝ) := F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,r.toNNReal)
  have hBound (r x) : ‖u r x‖ ≤ 1 := by
    let : IsFiniteMeasure (K (x,r.toNNReal)) := ⟨(hMass r x).trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le _ (hMass r x) zero_le_one hG
  have hEq (r x) (hx : x ∈ I) :
      U r x z.val = if isLower then u r x else 1 - u r x :=
    F.absorbedRealCDF_eq_regularWall_side_integral hNull R D L hb hρ hnoise z r x hx
  have hu (r : ℝ) (hr : 0 < r) : ContinuousOn (u r) I := by
    have hU : ContinuousOn (fun x => U r x z.val) I :=
      (F.absorbedRealCDF_continuousOn_time_start G hNull R D L hb hρ hnoise hc hk hq hEnd z).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hr,h⟩)
    by_cases h : isLower = true
    · exact hU.congr fun x hx => by simpa only [h,ite_true] using (hEq r x hx).symm
    · refine ((continuousOn_const (c := (1 : ℝ))).sub hU).congr fun x hx => ?_
      have he := hEq r x hx
      rw [ite_eq_right h] at he
      dsimp
      linarith only [he]
  have hv : ContinuousOn v I := by
    intro x hx
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · refine .of_forall fun x => ?_
      have hm : Measurable (fun q : ℝ × ℝ≥0 => ∫ y, g y ∂K q) :=
        (hg.stronglyMeasurable.integral_kernel (κ := K)).measurable
      exact (hm.comp (measurable_const.prodMk measurable_real_toNNReal)).aestronglyMeasurable
    · exact .of_forall fun x => ae_of_all _ fun r => hBound r x
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hu r (hs.trans hr.1) x hx
  refine (contDiffOn_of_weak_scalarGenerator R hc hk hv ((hu t (hs.trans_le hst)).sub (hu s hs))
    (fun f hf hF hFI => ?_)).2
  have hWeak := reversible_speed_weak_generator_timeAverage R hc hk K
    (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise)
    (F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc hk)
    f hf hF hFI g hg 1 zero_le_one hG (Real.toNNReal_mono hst)
    (fun r x => F.integral_realTimeKernel_dynkin hNull R D L hb hρ hnoise x f hf hF hFI r)
  simpa only [u,v,Real.coe_toNNReal _ hs.le,Real.coe_toNNReal _ (hs.le.trans hst),Pi.sub_apply,mul_comm] using hWeak

include G hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- The full actual cumulative satisfies its backward Poisson identity
across every compact positive-time integration interval. It includes
any mass absorbed at the opposite physical endpoint. -/
theorem absorbedRealCDF_timePrimitive_poisson (z : I) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    EqOn (scalarDiffusionGenerator a b (fun x => ∫ r in s..t, U r x z.val))
      (fun x => U t x z.val - U s x z.val) I := by
  let J := regularWallCDFSide isLower wall z.val
  let g := J.indicator (fun _ => (1 : ℝ))
  let u (r : ℝ) (x : ℝ) := ∫ y, g y ∂K (x,r.toNNReal)
  let v (x : ℝ) := ∫ r in s..t, u r x
  let vCDF (x : ℝ) := ∫ r in s..t, U r x z.val
  have hEq (r x) (hx : x ∈ I) :
      U r x z.val = if isLower then u r x else 1 - u r x :=
    F.absorbedRealCDF_eq_regularWall_side_integral hNull R D L hb hρ hnoise z r x hx
  have hV := F.timePrimitive_regularWall_side_poisson G hNull R D L hb hρ hnoise
    hc hk hq hEnd z hs hst
  change EqOn (scalarDiffusionGenerator a b (fun x => ∫ r in Ioc s t, u r x))
    (fun x => u t x - u s x) I at hV
  have hSide : EqOn (scalarDiffusionGenerator a b v) (fun x => u t x - u s x) I := by
    simpa only [v,intervalIntegral.integral_of_le hst] using hV
  have hCongr {p q : ℝ → ℝ} {x : ℝ} (hpq : p =ᶠ[𝓝 x] q) :
      scalarDiffusionGenerator a b p x = scalarDiffusionGenerator a b q x := by
    unfold scalarDiffusionGenerator
    rw [hpq.deriv_eq,hpq.deriv.deriv_eq]
  intro x hx
  by_cases h : isLower = true
  · have heq : vCDF =ᶠ[𝓝 x] v := by
      filter_upwards [R.isOpen.mem_nhds hx] with y hy
      exact intervalIntegral.integral_congr fun r _ => by simpa only [h,ite_true] using hEq r y hy
    have hs' := hEq s x hx
    have ht' := hEq t x hx
    simp only [h,ite_true] at hs' ht'
    change scalarDiffusionGenerator a b vCDF x = U t x z.val - U s x z.val
    exact (hCongr heq).trans ((hSide hx).trans (congrArg₂ (· - ·) ht'.symm hs'.symm))
  · have heq : vCDF =ᶠ[𝓝 x] (fun x => (t-s) - v x) := by
      filter_upwards [R.isOpen.mem_nhds hx] with y hy
      have hC : ContinuousOn (fun r => U r y z.val) (uIcc s t) := by
        rw [uIcc_of_le hst]
        exact (F.absorbedRealCDF_continuousOn_time_start G hNull R D L hb hρ hnoise
          hc hk hq hEnd z).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hr => ⟨hs.trans_le hr.1,hy⟩)
      have hU : ContinuousOn (fun r => u r y) (uIcc s t) := by
        refine ((continuousOn_const (c := (1 : ℝ))).sub hC).congr fun r _ => ?_
        have he := hEq r y hy
        rw [ite_eq_right h] at he
        dsimp
        linarith only [he]
      calc
        vCDF y = ∫ r in s..t, 1 - u r y := intervalIntegral.integral_congr
          (fun r _ => (hEq r y hy).trans (ite_eq_right h))
        _ = (t-s) - v y := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const hU.intervalIntegrable,
            intervalIntegral.integral_const,smul_eq_mul,mul_one]
    have hs' := (hEq s x hx).trans (ite_eq_right h)
    have ht' := (hEq t x hx).trans (ite_eq_right h)
    change scalarDiffusionGenerator a b vCDF x = U t x z.val - U s x z.val
    have hNeg : scalarDiffusionGenerator a b (fun x => (t-s) - v x) x =
        -scalarDiffusionGenerator a b v x := by
      unfold scalarDiffusionGenerator
      rw [deriv_const_sub']
      change a x * deriv (-deriv v) x + b x * (-deriv v x) = _
      rw [deriv.neg]
      ring
    rw [hCongr heq,hNeg,hSide hx,ht',hs']
    ring

include G hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- The continued primal B row has genuine backward jets on the physical
interior, preserving the exact one-wall law. -/
theorem exists_absorbedRealCDF_backward_jets_oneWall (z : I) :
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) (fun r x => U r x z.val),
      ∀ t > 0, ∀ x ∈ I,
        J.space t x 1 = -phat t z.val x ∧
        J.hessian t x 1 1 = -deriv (phat t z.val) x ∧
        J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  obtain ⟨hP,hDP,hD⟩ := actualLifetimeRegularDensityReal_terminal_deriv G R.dual hNull hc hkDual z
  exact exists_cumulative_backward_jets_of_spatial_derivatives R isOpen_Ioi (ordConnected_Ioi (a := 0))
    (F.absorbedRealCDF_continuousOn_time_start G hNull R D L hb hρ hnoise hc hk hq hEnd z)
    hP hDP (fun t ht x hx => F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hnoise
      hc hk hq hEnd (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ z) hD
    (fun s hs t _ hst => F.absorbedRealCDF_timePrimitive_poisson G hNull R D L hb hρ hnoise
      hc hk hq hEnd z hs hst)


include G hNull R D L hb hρ hnoise hc hk hq hEnd in
/-- All three backward jets of the actual continued B row vary
continuously with the interior terminal threshold. -/
theorem exists_absorbedRealCDF_joint_backward_jets_oneWall :
    let Dom := Ioi (0 : ℝ) ×ˢ I
    let CDF (z : I) (t x : ℝ) := U t x z.val
    ∃ J : C12JointFamilyOn Dom CDF, ∀ (z : I) t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1 := by
  let Dom := Ioi (0 : ℝ) ×ˢ I
  let CDF (z : I) (t x : ℝ) := U t x z.val
  let Q (z : I) := (F.exists_absorbedRealCDF_backward_jets_oneWall
    G hNull R D L hb hρ hnoise hc hk hq hEnd z).choose
  have hFormula (z : I) (t x : ℝ) (hp : (t,x) ∈ Dom) :
      (Q z).space t x 1 = -phat t z.val x ∧
      (Q z).hessian t x 1 1 = -deriv (phat t z.val) x ∧
      (Q z).time t x = a x * (Q z).hessian t x 1 1 + b x * (Q z).space t x 1 :=
    (F.exists_absorbedRealCDF_backward_jets_oneWall G hNull R D L hb hρ hnoise
      hc hk hq hEnd z).choose_spec t hp.1 x hp.2
  let e (p : (ℝ × ℝ) × I) : (ℝ × ℝ) × ℝ := ((p.1.1,p.2.val),p.1.2)
  have he : Continuous e :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hE : MapsTo e (Dom ×ˢ univ) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
    fun p hp => ⟨⟨hp.1.1,p.2.property⟩,hp.1.2⟩
  have hD := actualLifetimeRegularDensityReal_joint_terminal_deriv G R.dual hNull hc hkDual
  have hFirst : ContinuousOn (fun p : (ℝ × ℝ) × I => (Q p.2).space p.1.1 p.1.2 1) (Dom ×ˢ univ) :=
    (hD.1.neg.comp he.continuousOn hE).congr (fun p hp => (hFormula p.2 p.1.1 p.1.2 hp.1).1)
  have hSecond : ContinuousOn (fun p : (ℝ × ℝ) × I => (Q p.2).hessian p.1.1 p.1.2 1 1)
      (Dom ×ˢ univ) :=
    (hD.2.neg.comp he.continuousOn hE).congr (fun p hp => (hFormula p.2 p.1.1 p.1.2 hp.1).2.1)
  have hTime : ContinuousOn (fun p : (ℝ × ℝ) × I => (Q p.2).time p.1.1 p.1.2) (Dom ×ˢ univ) := by
    have hStart : Continuous (fun p : (ℝ × ℝ) × I => p.1.2) := continuous_fst.snd
    have hMem : MapsTo (fun p : (ℝ × ℝ) × I => p.1.2) (Dom ×ˢ univ) I := fun _ h => h.1.2
    have ha := R.diffusion.continuousOn.comp hStart.continuousOn hMem
    have hb := R.drift.comp hStart.continuousOn hMem
    exact ((ha.mul hSecond).add (hb.mul hFirst)).congr (fun p hp => (hFormula p.2 p.1.1 p.1.2 hp.1).2.2)
  have hValue : ContinuousOn (fun p : (ℝ × ℝ) × I => CDF p.2 p.1.1 p.1.2) (Dom ×ˢ univ) := by
    let f (p : (ℝ × ℝ) × I) := (p.1.1,p.1.2,p.2.val)
    have hf : Continuous f :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
    exact (F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd).comp
      hf.continuousOn (fun p hp => ⟨hp.1.1,hp.1.2,p.2.property⟩)
  exact ⟨C12JointFamilyOn.of_scalar_evaluations Q hValue hTime hFirst hSecond,
    fun z t x hp => (hFormula z t x hp).2.2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
