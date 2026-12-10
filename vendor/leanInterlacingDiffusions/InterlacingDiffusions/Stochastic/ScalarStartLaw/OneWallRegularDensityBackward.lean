module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRelativeDensityTimeJet
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFBackward
public import InterlacingDiffusions.Analysis.ScalarPoissonEnergy

/-! Positive-time interior backward equation for the actual continued
primal density. The time derivative uses the compact speed average. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 350000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

private def speedAverageIntegrand (x y z s : ℝ) : ℝ :=
  scalarSpeedDensity a b c k z * relativeDensity G hNull R hc hk s.toNNReal x z y

private def speedAverageTimeIntegrand (x y z s : ℝ) : ℝ :=
  scalarSpeedDensity a b c k z *
    deriv (fun r => relativeDensity G hNull R hc hk r.toNNReal x z y) s

private theorem speedAverageIntegral_hasDerivAt (u v x y : I) (huv : u.val ≤ v.val)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ z in u.val..v.val, speedAverageIntegrand G R hNull hc hk x y z r)
      (∫ z in u.val..v.val, speedAverageTimeIntegrand G R hNull hc hk x y z t) t := by
  let J := Icc u.val v.val
  let Pos := Ioi (0 : ℝ)
  have hJI : J ⊆ I := R.ordConnected.out u.property v.property
  let e (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.2,x.val,p.1,y.val)
  have he : Continuous e := continuous_snd.prodMk
    (continuous_const.prodMk (continuous_fst.prodMk continuous_const))
  have hMaps : MapsTo e (J ×ˢ Pos) (Pos ×ˢ (I ×ˢ (I ×ˢ I))) :=
    fun _ h => ⟨h.2,x.property,hJI h.1,y.property⟩
  have hm : ContinuousOn (fun s : ℝ × ℝ => scalarSpeedDensity a b c k s.1) (J ×ˢ Pos) :=
    (R.speedDensity_continuousOn hc hk).comp continuous_fst.continuousOn (fun _ h => hJI h.1)
  have h1 := (relativeDensity_joint_continuousOn G hNull R hc hk).comp he.continuousOn hMaps
  have h2 := (relativeDensity_timeDeriv_joint_continuousOn G R hNull hc hk).comp he.continuousOn hMaps
  refine hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi huv ht
    (f := speedAverageIntegrand G R hNull hc hk x y) (g := speedAverageTimeIntegrand G R hNull hc hk x y)
    (hm.mul h1) (hm.mul h2) ?_
  intro z hz r hr
  have h := relativeDensity_hasDerivAt_time G R hNull hc hk x ⟨z,hJI hz⟩ y hr
  exact h.differentiableAt.hasDerivAt.const_mul _

variable {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {q : ℝ} (hq : q ∈ I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q = ⊤ else scalarFellerLowerN a b I c k q = ⊤))

private def cumulativeDifference (u v : I) (y t : ℝ) : ℝ :=
  F.absorbedRealCDF t.toNNReal y v.val - F.absorbedRealCDF t.toNNReal y u.val

private def averagedDensityTimeJet (u v : I) (t x y : ℝ) : ℝ :=
  (scalarSpeedDensity a b c k y * deriv (cumulativeDifference F u v y) t +
    ∫ z in u.val..v.val, speedAverageTimeIntegrand G R hNull hc hk x y z t) /
    (scalarSpeedMeasure a b I c k).real (Ioc u.val v.val)

include hq hEnd in
private theorem averagedDensity_hasDerivAt_time (u v x y : I) (huv : u.val < v.val)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => F.averagedDensity G hNull R D L hb hρ hnoise hc hk
      r.toNNReal u v x.val y.val) (averagedDensityTimeJet G R hNull hc hk F u v t x y) t := by
  obtain ⟨Ju,_⟩ := F.exists_absorbedRealCDF_backward_jets_oneWall G hNull R D L hb hρ hnoise
    hc hk hq hEnd u
  obtain ⟨Jv,_⟩ := F.exists_absorbedRealCDF_backward_jets_oneWall G hNull R D L hb hρ hnoise
    hc hk hq hEnd v
  have hC : DifferentiableAt ℝ (cumulativeDifference F u v y.val) t :=
    ((Jv.hasDerivAt_time t y.val ⟨ht,y.property⟩).sub
      (Ju.hasDerivAt_time t y.val ⟨ht,y.property⟩)).differentiableAt
  have hS := speedAverageIntegral_hasDerivAt G R hNull hc hk u v x y huv.le ht
  have h := ((hC.hasDerivAt.const_mul (scalarSpeedDensity a b c k y.val)).add hS).div_const
    ((scalarSpeedMeasure a b I c k).real (Ioc u.val v.val))
  apply h.congr_of_eventuallyEq
  refine .of_forall fun r => ?_
  have e : (F.realTimeKernel hNull R D L hb hρ hnoise r.toNNReal y.val).real (Ioc u.val v.val) =
      F.absorbedRealCDF r.toNNReal y.val v.val - F.absorbedRealCDF r.toNNReal y.val u.val := by
    change (F.realStartKernel hNull R D L hb hρ hnoise (y.val,r.toNNReal)).real _ = _
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (y.val,r.toNNReal)
      (mem_insert_of_mem wall y.property)]
    exact (F.absorbedRealCDF_sub_eq_law_Ioc r.toNNReal (mem_insert_of_mem wall y.property)
      u.property v.property huv.le).symm
  simp only [averagedDensity,cumulativeDifference,speedAverageIntegrand,Pi.add_apply,
    intervalIntegral.integral_of_le huv.le,e]

include hq hEnd in
/-- All positive-time interior time derivatives of the actual continued
A density vary jointly continuously in the two spatial parameters. -/
theorem exists_averagedDensity_joint_timeDerivative (u v : I) (huv : u.val < v.val) :
    ∃ d : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => d w.1 w.2.1 w.2.2) (Ioi 0 ×ˢ (I ×ˢ I)) ∧
      ∀ (t : ℝ), 0 < t → ∀ x ∈ I, ∀ y ∈ I,
        HasDerivAt (fun r => F.averagedDensity G hNull R D L hb hρ hnoise hc hk
          r.toNNReal u v x y) (d t x y) t := by
  refine ⟨averagedDensityTimeJet G R hNull hc hk F u v,?_,?_⟩
  · obtain ⟨Ju,_⟩ := F.exists_absorbedRealCDF_backward_jets_oneWall G hNull R D L hb hρ hnoise
      hc hk hq hEnd u
    obtain ⟨Jv,_⟩ := F.exists_absorbedRealCDF_backward_jets_oneWall G hNull R D L hb hρ hnoise
      hc hk hq hEnd v
    have hC : ContinuousOn (fun w : ℝ × ℝ => deriv (cumulativeDifference F u v w.2) w.1)
        (Ioi 0 ×ˢ I) := by
      refine (Jv.continuous_time.sub Ju.continuous_time).congr fun w hw => ?_
      exact ((Jv.hasDerivAt_time w.1 w.2 hw).sub (Ju.hasDerivAt_time w.1 w.2 hw)).deriv
    let Q := Ioi (0 : ℝ) ×ˢ (I ×ˢ I)
    let J := Icc u.val v.val
    have hJI : J ⊆ I := R.ordConnected.out u.property v.property
    let e (w : ℝ × ℝ × ℝ) := (w.1,w.2.2)
    have he : Continuous e := continuous_fst.prodMk continuous_snd.snd
    have hM : ContinuousOn (fun w : ℝ × ℝ × ℝ => scalarSpeedDensity a b c k w.2.2) Q :=
      (R.speedDensity_continuousOn hc hk).comp continuous_snd.snd.continuousOn (fun _ h => h.2.2)
    have hPart₁ := hM.mul (hC.comp he.continuousOn (fun _ h => ⟨h.1,h.2.2⟩))
    let j (p : (ℝ × ℝ × ℝ) × ℝ) := (p.1.1,p.1.2.1,p.2,p.1.2.2)
    have hj : Continuous j := continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd))
    have hm : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × ℝ => scalarSpeedDensity a b c k p.2) (Q ×ˢ J) :=
      (R.speedDensity_continuousOn hc hk).comp continuous_snd.continuousOn (fun _ h => hJI h.2)
    have hf : ContinuousOn (uncurry fun w : ℝ × ℝ × ℝ => fun z =>
        speedAverageTimeIntegrand G R hNull hc hk w.2.1 w.2.2 z w.1) (Q ×ˢ J) :=
      hm.mul ((relativeDensity_timeDeriv_joint_continuousOn G R hNull hc hk).comp
        hj.continuousOn (fun _ h => ⟨h.1.1,h.1.2.1,hJI h.2,h.1.2.2⟩))
    have hPart₂ := continuousOn_intervalIntegral_param huv.le hf
      (s₀ := fun _ => u.val) (s₁ := fun _ => v.val) continuousOn_const continuousOn_const
      (fun _ _ => ⟨le_rfl,huv.le⟩) (fun _ _ => ⟨huv.le,le_rfl⟩)
    exact (hPart₁.add hPart₂).div_const _
  · intro t ht x hx y hy
    exact F.averagedDensity_hasDerivAt_time G R hNull hc hk D L hb hρ hnoise
      hq hEnd u v ⟨x,hx⟩ ⟨y,hy⟩ huv ht

open scoped ContDiff
local notation "avg" => F.averagedDensity G hNull R D L hb hρ hnoise hc hk

include hq hEnd in
set_option maxHeartbeats 1000000 in
/-- The actual continued A row solves the backward equation on the
interior, with its true positive-time derivative. -/
theorem exists_averagedDensity_backward (u v : I) (huv : u.val < v.val) :
    ∃ d : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => d w.1 w.2.1 w.2.2) (Ioi 0 ×ˢ (I ×ˢ I)) ∧
      (∀ (t : ℝ), 0 < t → ∀ x ∈ I, ∀ y ∈ I,
        HasDerivAt (fun r => avg r.toNNReal u v x y) (d t x y) t) ∧
      ∀ (t : ℝ), 0 < t → ∀ y ∈ I,
        ContDiffOn ℝ 2 (fun x => avg t.toNNReal u v x y) I ∧
        EqOn (scalarDiffusionGenerator a b (fun x => avg t.toNNReal u v x y))
          (fun x => d t x y) I := by
  classical
  let A (t x y : ℝ) := avg t.toNNReal u v x y
  let C (z : I) (t x : ℝ) := F.absorbedRealCDF t.toNNReal x z.val
  let Pos := Ioi (0 : ℝ)
  let Dom := Pos ×ˢ I
  obtain ⟨d,hd,hTime⟩ := F.exists_averagedDensity_joint_timeDerivative G R hNull hc hk D L hb hρ hnoise
    hq hEnd u v huv
  obtain ⟨B,hGen⟩ := F.exists_absorbedRealCDF_joint_backward_jets_oneWall G hNull R D L hb hρ hnoise
    hc hk hq hEnd
  have hA := F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd u v huv.le
  have hTerminal (t : ℝ) (ht : 0 < t) (x : I) (y : I) :
      HasDerivAt (F.absorbedRealCDF t.toNNReal x.val) (A t x.val y.val) y.val :=
    F.absorbedRealCDF_terminal_deriv G hNull R D L hb hρ hnoise hc hk hq hEnd
      (Real.toNNReal_pos.mpr ht) u v x y huv
  have hMixed (t : ℝ) (ht : 0 < t) (x : I) (y : I) :
      HasDerivAt (fun z => deriv (fun r => F.absorbedRealCDF r.toNNReal x.val z) t)
        (d t x.val y.val) y.val := by
    let f (z r : ℝ) := F.absorbedRealCDF r.toNNReal x.val z
    let e (p : ℝ × ℝ) := (p.2,x.val,p.1)
    have he : Continuous e := continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
    have heMap : MapsTo e (I ×ˢ Pos) (Pos ×ˢ (I ×ˢ I)) :=
      fun _ h => ⟨h.2,x.property,h.1⟩
    exact hasDerivAt_time_of_space_derivative R.isOpen R.ordConnected isOpen_Ioi
      (p := f) (pt := fun z r => A r x.val z)
      (px := fun z r => deriv (f z) r) (ptx := fun z r => d r x.val z)
      (fun z hz r hr => hTerminal r hr x ⟨z,hz⟩)
      (fun z hz r hr =>
        ((B.jets ⟨z,hz⟩).hasDerivAt_time r x.val ⟨hr,x.property⟩).differentiableAt.hasDerivAt)
      (fun z hz r hr => hTime r hr x.val x.property z hz)
      (hA.comp he.continuousOn heMap) (hd.comp he.continuousOn heMap) y.property ht
  have hMixed' (t : ℝ) (ht : 0 < t) (x : I) (y : I) :
      HasDerivAt (fun z : ℝ => if hz : z ∈ I then (B.jets ⟨z,hz⟩).time t x.val else 0)
        (d t x.val y.val) y.val := by
    apply (hMixed t ht x y).congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds y.property] with z hz
    rw [dite_eq_left hz]
    exact ((B.jets ⟨z,hz⟩).hasDerivAt_time t x.val ⟨ht,x.property⟩).deriv.symm
  refine ⟨d,hd,hTime,?_⟩
  intro t ht y hy
  let Cdot (z x : ℝ) := if hz : z ∈ I then (B.jets ⟨z,hz⟩).time t x else 0
  let e (p : ℝ × I) : (ℝ × ℝ) × I := ((t,p.1),p.2)
  have he : Continuous e := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hE : MapsTo e (I ×ˢ (univ : Set I)) (Dom ×ˢ (univ : Set I)) :=
    fun _ h => ⟨⟨ht,h.1⟩,h.2⟩
  have hDot : ContinuousOn (fun p : ℝ × I => (B.jets p.2).time t p.1) (I ×ˢ univ) :=
    B.time.comp he.continuousOn hE
  have hSlice {f : ℝ × ℝ × ℝ → ℝ}
      (hf : ContinuousOn f (Pos ×ˢ (I ×ˢ I))) :
      ContinuousOn (fun x => f (t,x,y)) I :=
    hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx => ⟨ht,hx,hy⟩)
  refine contDiffOn_of_weak_scalarGenerator R hc hk (hSlice hA) (hSlice hd) ?_
  intro f hf hF hFI
  obtain ⟨j,hj⟩ := E.eventually_contains_compact hF hFI
  let l := E.lower j
  let r := E.upper j
  have hlr : l < r := (E.lower_initial j).trans (E.upper_initial j)
  have hJ : Icc l r ⊆ I := E.inside j
  have hl : l ∈ I := hJ (left_mem_Icc.mpr hlr.le)
  have hr : r ∈ I := hJ (right_mem_Icc.mpr hlr.le)
  have hS : tsupport f ⊆ Ioo l r := hj j le_rfl
  have hzL : l ∉ tsupport f := fun h => (lt_irrefl l) (hS h).1
  have hzR : r ∉ tsupport f := fun h => (lt_irrefl r) (hS h).2
  let Lf := scalarDiffusionGenerator a b f
  let m := scalarSpeedDensity a b c k
  obtain ⟨hLf,_,hLfS⟩ := scalarGenerator_continuous_compactSupport R hf hF hFI
  have hBC (z : I) : ContDiffOn ℝ 2 (C z t) I := by
    let Q := B.jets z
    have h1 (x : ℝ) (hx : x ∈ I) :
        HasDerivAt (C z t) (Q.space t x 1) x := Q.scalar_hasDerivAt_space ⟨ht,hx⟩
    have h2 (x : ℝ) (hx : x ∈ I) :
        HasDerivAt (deriv (C z t)) (Q.hessian t x 1 1) x :=
      Q.scalar_hasDerivAt_second (isOpen_Ioi.prod R.isOpen) ⟨ht,hx⟩
    have hC2 : ContinuousOn (fun x => Q.hessian t x 1 1) I :=
      ((Q.continuous_hessian.clm_apply continuousOn_const).clm_apply continuousOn_const).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
    have hQ : ContDiffOn ℝ 1 (deriv (C z t)) I := by
      rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
      exact ⟨fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt, by norm_num,
        contDiffOn_zero.mpr (hC2.congr fun x hx => (h2 x hx).deriv)⟩
    rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
    exact ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by norm_num,
      hQ⟩
  have hWeak (z : ℝ) (hz : z ∈ I) :
      (∫ x in l..r, m x * (C ⟨z,hz⟩ t x * Lf x)) =
        ∫ x in l..r, m x * (Cdot z x * f x) := by
    let Q := B.jets ⟨z,hz⟩
    have hG (x : ℝ) (hx : x ∈ I) : scalarDiffusionGenerator a b (C ⟨z,hz⟩ t) x = Q.time t x := by
      rw [scalarDiffusionGenerator,(Q.scalar_hasDerivAt_space ⟨ht,hx⟩).deriv,
        (Q.scalar_hasDerivAt_second (isOpen_Ioi.prod R.isOpen) ⟨ht,hx⟩).deriv]
      exact (hGen ⟨z,hz⟩ t x ⟨ht,hx⟩).symm
    have hCt : ContinuousOn (Q.time t) (Icc l r) :=
      Q.continuous_time.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,hJ hx⟩)
    have hPair := R.integral_speed_poisson_symmetry (hBC ⟨z,hz⟩) hf.contDiffOn hc hk hl hr hlr.le
      (rate := 0) (f := fun x => -Q.time t x) (g := fun x => -Lf x)
      (fun x hx => by simpa using hG x (hJ hx))
      (fun _ _ => by simp [Lf])
      (by rw [image_eq_zero_of_notMem_tsupport hzL,scalarScaleFlux,deriv_of_notMem_tsupport hzL,
        zero_div,mul_zero,zero_mul])
      (by rw [image_eq_zero_of_notMem_tsupport hzR,scalarScaleFlux,deriv_of_notMem_tsupport hzR,
        zero_div,mul_zero,zero_mul])
      hCt.neg hLf.neg.continuousOn
    simp only [mul_neg,intervalIntegral.integral_neg,neg_inj] at hPair
    simp only [Cdot,dite_eq_left hz]
    convert hPair.symm using 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;> ring
  let f₁ (x z : ℝ) := m x * (F.absorbedRealCDF t.toNNReal x z * Lf x)
  let f₂ (x z : ℝ) := m x * (Cdot z x * f x)
  let d₁ (x z : ℝ) := m x * (A t x z * Lf x)
  let d₂ (x z : ℝ) := m x * (d t x z * f x)
  let Q := Icc l r ×ˢ I
  let φ (p : ℝ × ℝ) := (t,p.1,p.2)
  have hφ : Continuous φ := continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have hφMap : MapsTo φ Q (Pos ×ˢ (I ×ˢ I)) := fun _ h => ⟨ht,hJ h.1,h.2⟩
  have hm : ContinuousOn (fun p : ℝ × ℝ => m p.1) Q :=
    (R.speedDensity_continuousOn hc hk).comp continuous_fst.continuousOn (fun _ h => hJ h.1)
  have hC₁ : ContinuousOn (uncurry f₁) Q :=
    hm.mul (((F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hnoise hc hk hq hEnd).comp
      hφ.continuousOn hφMap).mul (hLf.comp continuous_fst).continuousOn)
  have hCdot : ContinuousOn (fun p : ℝ × ℝ => Cdot p.2 p.1) Q := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e (p : Q) : ℝ × I := (p.val.1,⟨p.val.2,p.property.2⟩)
    have he : Continuous e := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (hDot.comp_continuous he (fun p => ⟨hJ p.property.1,mem_univ _⟩)).congr
    intro p
    change (B.jets (e p).2).time t p.val.1 = Cdot p.val.2 p.val.1
    simp only [Cdot,dite_eq_left p.property.2,e]
  have hC₂ : ContinuousOn (uncurry f₂) Q :=
    hm.mul (hCdot.mul (hf.continuous.comp continuous_fst).continuousOn)
  have hD₁ : ContinuousOn (uncurry d₁) Q :=
    hm.mul ((hA.comp hφ.continuousOn hφMap).mul (hLf.comp continuous_fst).continuousOn)
  have hD₂ : ContinuousOn (uncurry d₂) Q :=
    hm.mul ((hd.comp hφ.continuousOn hφMap).mul (hf.continuous.comp continuous_fst).continuousOn)
  have hDer₁ := hasDerivAt_intervalIntegral_parameter_of_le R.isOpen hlr.le hy
    (f := f₁) (g := d₁) hC₁ hD₁
    (fun x hx z hz => ((hTerminal t ht ⟨x,hJ hx⟩ ⟨z,hz⟩).mul_const (Lf x)).const_mul (m x))
  have hDer₂ := hasDerivAt_intervalIntegral_parameter_of_le R.isOpen hlr.le hy
    (f := f₂) (g := d₂) hC₂ hD₂
    (fun x hx z hz => ((hMixed' t ht ⟨x,hJ hx⟩ ⟨z,hz⟩).mul_const (f x)).const_mul (m x))
  have he : (fun z => ∫ x in l..r, f₁ x z) =ᶠ[𝓝 y] fun z => ∫ x in l..r, f₂ x z := by
    filter_upwards [R.isOpen.mem_nhds hy] with z hz using hWeak z hz
  have hPair := hDer₁.unique (hDer₂.congr_of_eventuallyEq he)
  have hLsupport : Function.support (fun x => A t x y * Lf x) ⊆ Icc l r := by
    intro x hx
    apply Ioo_subset_Icc_self
    apply hS (hLfS (subset_tsupport _ _))
    intro he
    exact hx (mul_eq_zero_of_right _ he)
  have hRsupport : Function.support (fun x => d t x y * f x) ⊆ Icc l r := by
    intro x hx
    apply Ioo_subset_Icc_self
    apply hS (subset_tsupport _ _)
    intro he
    exact hx (mul_eq_zero_of_right _ he)
  rw [integral_scalarSpeedMeasure_eq_interval R hc hk hl hr hlr.le hLsupport,
    integral_scalarSpeedMeasure_eq_interval R hc hk hl hr hlr.le hRsupport]
  exact hPair

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
