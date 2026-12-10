module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangle
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedJets

/-! If the upper physical end is inaccessible, every killed mass contributes
to the lower absorbed CDF. Using the complement of the bounded killed upper
tail gives the actual absorbed CDF time primitive, with the left atom kept. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Interval NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Every mass in the full absorbed law above an interior threshold is
exactly the killed marginal there, provided there is no upper arrival. -/
theorem absorbedLaw_Iic_eq_one_sub_killedLaw_Ioi_of_no_upper_arrival
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNA : P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      (x : EReal) < F.endpoint ω} = 0)
    {z : ℝ} (hz : z ∈ I) (t : ℝ≥0) :
    (F.absorbedLaw t).real (Iic (z : EReal)) = 1 - (F.killedLaw t).real (Ioi z) := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hm : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hp := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have hEvent : ∀ᵐ ω ∂P, ¬ ∃ L : ℝ≥0,
      F.lifetime ω = (L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω :=
    ae_iff.mpr (by simpa only [not_not] using hNA)
  have hEq : F.absorbedLaw t (Ioi (z : EReal)) = F.killedLaw t (Ioi z) := by
    rw [absorbedLaw,Measure.map_apply hm measurableSet_Ioi,killedLaw,
      Measure.map_apply hp measurableSet_Ioi,Measure.restrict_apply (hp measurableSet_Ioi)]
    apply measure_congr
    filter_upwards [F.finite_lifetime_endpoint_boundary hnull R,hEvent] with ω hB hN
    apply propext
    change ((z : EReal) < F.absorbedPath t ω) ↔
      z < F.path t ω ∧ (t : WithTop ℝ≥0) < F.lifetime ω
    by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
    · rw [absorbedPath,ite_eq_left ht,EReal.coe_lt_coe_iff,and_iff_left ht]
    · obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
      have hcx : F.endpoint ω ≤ (x : EReal) := le_of_not_gt (fun hx => hN ⟨L,hL.symm,hx⟩)
      have hcz : ¬ (z : EReal) < F.endpoint ω := by
        intro hz'
        have hc := EReal.coe_toReal ((hcx.trans_lt (EReal.coe_lt_top x)).ne)
          (((EReal.bot_lt_coe z).trans hz').ne')
        have hleft : z ≤ (F.endpoint ω).toReal :=
          EReal.coe_le_coe_iff.mp (hc.symm ▸ hz'.le)
        have hright : (F.endpoint ω).toReal ≤ x :=
          EReal.coe_le_coe_iff.mp (hc.symm ▸ hcx)
        exact (hB L hL.symm).2 ⟨_,R.ordConnected.out hz hx ⟨hleft,hright⟩,hc⟩
      rw [absorbedPath,ite_eq_right ht]
      simp only [hcz,ht,and_false]
  let : IsProbabilityMeasure (F.absorbedLaw t) := F.absorbedLaw_probability t
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  congr 1
  exact congrArg ENNReal.toReal hEq

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hNull in
theorem absorbedRealCDF_eq_one_sub_integral_Ioi_of_no_upper_arrival
    (hNA : ∀ x : I, P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
      (x.val : EReal) < (F.interior x).endpoint ω} = 0)
    {z x : ℝ} (hz : z ∈ I) (hx : x ∈ I) (t : ℝ≥0) :
    F.absorbedRealCDF t x z =
      1 - ∫ y, (Ioi z).indicator (1 : ℝ → ℝ) y ∂F.realTimeKernel R t x := by
  rw [F.absorbedRealCDF_apply hx,integral_indicator_one measurableSet_Ioi]
  have hR : F.realTimeKernel R t x = F.kernel R (⟨x,hx⟩,t) :=
    F.realStartKernel_apply_of_mem R (x,t) hx
  rw [hR,F.kernel_apply R]
  exact (F.interior ⟨x,hx⟩).absorbedLaw_Iic_eq_one_sub_killedLaw_Ioi_of_no_upper_arrival R
    (fun N _ hN => hNull N hN) (hNA ⟨x,hx⟩) hz t

include R hNull in
/-- A full lower absorbed CDF under upper nonarrival is jointly continuous
and has the exact killed forward time integral as a Poisson primitive. -/
theorem absorbedRealCDF_continuousOn_and_timePrimitive_of_no_upper_arrival
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (hNA : ∀ x : I, P {ω | ∃ L : ℝ≥0, (F.interior x).lifetime ω = (L : WithTop ℝ≥0) ∧
      (x.val : EReal) < (F.interior x).endpoint ω} = 0)
    {z : ℝ} (hz : z ∈ I) :
    let U (r x : ℝ) := F.absorbedRealCDF r.toNNReal x z
    ContinuousOn (uncurry U) (Ioi 0 ×ˢ I) ∧
    ∀ s > 0, ∀ t > 0, s ≤ t →
      EqOn (scalarDiffusionGenerator a b (fun y => ∫ r in s..t, U r y))
        (fun y => U t y-U s y) I := by
  let U (r x : ℝ) := F.absorbedRealCDF r.toNNReal x z
  let g : ℝ → ℝ := (Ioi z).indicator 1
  let V (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hG (y : ℝ) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ Ioi z <;> simp [g,hy]
  have he (r : ℝ) {x : ℝ} (hx : x ∈ I) : U r x = 1-V r x :=
    F.absorbedRealCDF_eq_one_sub_integral_Ioi_of_no_upper_arrival R hNull hNA hz hx r.toNNReal
  have hV : ContinuousOn (uncurry V) (Ioi 0 ×ˢ I) :=
    F.continuousOn_realTimeKernel_bounded_posTime R hNull g hg 1 hG
  refine ⟨(continuousOn_const.sub hV).congr (fun p hp => he p.1 hp.2),?_⟩
  intro s hs t _ht hst x hx
  have hI : Icc s t ⊆ Ioi (0 : ℝ) := fun _ h => hs.trans_le h.1
  have hIV (y : ℝ) (hy : y ∈ I) : IntervalIntegrable (fun r => V r y) volume s t :=
    (hV.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hI hr,hy⟩)).intervalIntegrable_of_Icc hst
  let Uavg (y : ℝ) := ∫ r in s..t, U r y
  let Vavg (y : ℝ) := ∫ r in s..t, V r y
  have hEv : Uavg =ᶠ[𝓝 x] fun y => (t-s)-Vavg y := by
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    dsimp only [Uavg,Vavg]
    simp_rw [he _ hy]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hIV y hy),
      intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have hNeg : scalarDiffusionGenerator a b Uavg x = -scalarDiffusionGenerator a b Vavg x := by
    unfold scalarDiffusionGenerator
    rw [hEv.deriv_eq,hEv.deriv.deriv_eq,deriv_const_sub,deriv_const_sub',deriv.fun_neg]
    ring
  have hPois := (F.timeAverage_realTimeKernel_poisson R hNull hc hk g hg 1 zero_le_one hG
    (Real.toNNReal_pos.mpr hs) (Real.toNNReal_mono hst)).2
  have hPois' : scalarDiffusionGenerator a b Vavg x = V t x-V s x := by
    simpa only [Vavg,V,Real.coe_toNNReal s hs.le,Real.coe_toNNReal t (hs.le.trans hst),
      intervalIntegral.integral_of_le hst] using hPois hx
  change scalarDiffusionGenerator a b Uavg x = U t x-U s x
  rw [hNeg,hPois',he t hx,he s hx]
  ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
