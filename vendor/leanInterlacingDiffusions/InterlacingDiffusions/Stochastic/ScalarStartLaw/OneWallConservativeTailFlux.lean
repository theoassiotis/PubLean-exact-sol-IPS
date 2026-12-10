module

public import InterlacingDiffusions.Analysis.ConservativeTailFluxTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConservativeDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity
public import InterlacingDiffusions.Analysis.ScalarCDFDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarWeakTailFlux

/-! Interior forward flux of the actual conservative one-wall reflected
upper tail. Compact interior primitives eliminate the physical regulator. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 300000

open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} (E : ScalarInteriorExhaustion I c)
  (X : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b W (fun _ => x))
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

include R in
private theorem integral_generator_of_primitive_eq_flux
    (ν : Measure ℝ)
    (p dp : ℝ → ℝ) (hDens : ν = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (p x)))
    (hP : ContinuousOn p I) (hDP : ContinuousOn dp I)
    (hNonneg : ∀ x ∈ I, 0 ≤ p x) (hpD : ∀ x ∈ I, HasDerivAt p (dp x) x)
    {l u : ℝ} (hlu : l ≤ u) (hI : Icc l u ⊆ I)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hSup : tsupport ψ ⊆ Ioo l u)
    (g : ℝ → ℝ) (hg : ∀ x, g x = a x * deriv ψ x + b x * ψ x) :
    (∫ x, g x ∂ν) = ∫ x in l..u, ψ x * ((b x-deriv a x)*p x - a x*dp x) := by
  have hOut (x : ℝ) (hx : x ∉ Ioo l u) : ψ x = 0 ∧ deriv ψ x = 0 := by
    have h := fun hz => hx (hSup hz)
    exact ⟨image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h⟩
  have hZero : ∀ᵐ x ∂ν, x ∉ Icc l u → g x = 0 := by
    exact ae_of_all _ fun x hout => by
      have h₀ := hOut x (fun h => hout (Ioo_subset_Icc_self h))
      simpa only [h₀.1,h₀.2,mul_zero,add_zero] using hg x
  have hCut : (∫ x, g x ∂ν) = ∫ x in Icc l u, g x ∂ν := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hZero] with x h
    by_cases hx : x ∈ Icc l u
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,h hx]
  have hM : AEMeasurable (fun x => ENNReal.ofReal (p x)) (volume.restrict (Icc l u)) :=
    ((hP.mono hI).aemeasurable measurableSet_Icc).ennreal_ofReal
  rw [hCut,hDens,restrict_withDensity measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hI,
    integral_withDensity_eq_integral_toReal_smul₀ hM (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hEq : (∫ x in Icc l u, (ENNReal.ofReal (p x)).toReal • g x) =
      ∫ x in Icc l u, p x * (a x * deriv ψ x + b x * ψ x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc l u) measurableSet_Icc] with x hx
    rw [ENNReal.toReal_ofReal (hNonneg x (hI hx)),smul_eq_mul,hg x]
  rw [hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlu]
  exact integral_generator_primitive_eq_flux_test R p dp hP hDP hpD hlu hI ψ hψ hSup

include E R D in
/-- The exact upper tail of a conservative scalar law has the model's
interior time increment given by its forward probability flux. -/
theorem map_path_tail_eq_integral_flux_of_conservative
    (hAlive : ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    {p dp : ℝ → ℝ → ℝ}
    (hP : ContinuousOn (uncurry p) (Ioi (0:ℝ) ×ˢ I))
    (hDP : ContinuousOn (uncurry dp) (Ioi (0:ℝ) ×ˢ I))
    (hpD : ∀ r > 0, ∀ x ∈ I, HasDerivAt (p r) (dp r x) x)
    (hpPos : ∀ r > 0, ∀ x ∈ I, 0 ≤ p r x)
    (hDens : ∀ r > 0, P.map (X.path r.toNNReal) = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (p r x)))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    let U (r x : ℝ) := (P.map (X.path r.toNNReal)).real (Ici x)
    let W (r x : ℝ) := (b x-deriv a x)*p r x-a x*dp r x
    EqOn (fun x => U t x-U s x) (fun x => ∫ r in s..t, W r x) I := by
  intro U W
  let ν (r : ℝ) := P.map (X.path r.toNNReal)
  have hXm (r : ℝ) : Measurable (X.path r.toNNReal) := ((X.path_adapted _).mono (ℱ.le _)).measurable
  let _ (r : ℝ) : IsProbabilityMeasure (ν r) :=
    (Measure.isProbabilityMeasure_map_iff (hXm r).aemeasurable).2 inferInstance
  have hPtime (r : ℝ) (hr : 0 < r) : ContinuousOn (p r) I :=
    hP.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hr,hx⟩)
  have hDPtime (r : ℝ) (hr : 0 < r) : ContinuousOn (dp r) I :=
    hDP.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hr,hx⟩)
  have hUtime (r : ℝ) (hr : 0 < r) : ContinuousOn (U r) I := by
    intro x hx
    have hDen : (ν r).restrict I =
        (volume.restrict I).withDensity (fun x => ENNReal.ofReal (p r x)) := by
      rw [show ν r = (volume.restrict I).withDensity (fun x => ENNReal.ofReal (p r x)) from hDens r hr,
        restrict_withDensity R.isOpen.measurableSet,Measure.restrict_restrict R.isOpen.measurableSet,inter_self]
    exact (hasDerivAt_of_eqOn_full_tail (ν r) I R.isOpen (p r) (U r)
      hDen (hPtime r hr) (hpPos r hr) (fun _ _ => rfl) hx).continuousAt.continuousWithinAt
  have hDA : ContinuousOn (deriv a) I := by
    have h : ContDiffOn ℝ 0 (derivWithin a I) I :=
      R.diffusion.derivWithin R.isOpen.uniqueDiffOn (by norm_num)
    exact h.continuousOn.congr (fun x hx => (derivWithin_of_isOpen R.isOpen hx).symm)
  have hW : ContinuousOn (uncurry W) (Ioi (0:ℝ) ×ˢ I) := by
    have hMem : MapsTo Prod.snd ((Ioi (0:ℝ)) ×ˢ I) I := fun _ h => h.2
    have ha := R.diffusion.continuousOn.comp continuous_snd.continuousOn hMem
    have hb := R.drift.comp continuous_snd.continuousOn hMem
    have hd := hDA.comp continuous_snd.continuousOn hMem
    exact ((hb.sub hd).mul hP).sub (ha.mul hDP)
  apply eqOn_tail_sub_eq_intervalIntegral_of_weak_flux R.isOpen hs hst hUtime hW
  intro ψ hψ hK hKI
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
  let l := E.lower N
  let u := E.upper N
  have hSup : tsupport ψ ⊆ Ioo l u := hN N le_rfl
  have hlu : l ≤ u := ((E.lower_initial N).trans (E.upper_initial N)).le
  have hI : Icc l u ⊆ I := E.inside N
  have hOut (x : ℝ) (hx : x ∉ Ioo l u) : ψ x = 0 ∧ deriv ψ x = 0 := by
    have h := fun hz => hx (hSup hz)
    exact ⟨image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h⟩
  have hLeft (x : ℝ) (hx : x ≤ l) : ψ x = 0 :=
    (hOut x (fun h => (not_lt_of_ge hx) h.1)).1
  let f (y : ℝ) := ∫ x in Iic y, ψ x
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
  have hf : ContDiff ℝ 2 f := contDiff_integral_lowerPrimitive hψ₁ hLeft
  have hfD : deriv f = ψ := funext fun y => (hasDerivAt_integral_lowerPrimitive hψ.continuous hLeft y).deriv
  have d2f : iteratedDeriv 2 f = deriv ψ := by rw [iteratedDeriv_succ,iteratedDeriv_one,hfD]
  have hf₁ (x : ℝ) (hx : x ∉ Icc l u) : deriv f x = 0 :=
    hfD ▸ (hOut x (fun h => hx (Ioo_subset_Icc_self h))).1
  have hf₂ (x : ℝ) (hx : x ∉ Icc l u) : iteratedDeriv 2 f x = 0 :=
    d2f ▸ (hOut x (fun h => hx (Ioo_subset_Icc_self h))).2
  obtain ⟨_,_,_,_,_,g,_,hg,_,Cg,_,hgB,_,hGen⟩ :=
    R.exists_global_bounded_generator_test l u hlu hI f hf hf₁ hf₂
  have hψI : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hK
  have hDyn (r : ℝ) (hr : 0 ≤ r) :
      (∫ y, f y ∂ν r) - f x = ∫ u in Ioc 0 r, ∫ y, g y ∂ν u := by
    have h := X.map_path_dynkin_of_conservative R D hAlive hlu hI f hf hf₁ hf₂ r.toNNReal
    simp_rw [← hGen] at h
    simpa only [ν,Real.coe_toNNReal r hr] using h
  have hgInt : IntervalIntegrable (fun r => ∫ x, g x ∂ν r) volume 0 t := by
    let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.le.trans hst)).2
    refine Integrable.of_bound ?_ (Cg : ℝ) ?_
    · have hm := measurable_occupation_integrand X.path_joint_measurable
        X.lifetime_isStoppingTime.measurable' hg.measurable
      have hh : AEStronglyMeasurable (fun r : ℝ =>
          ∫ ω, scalarLifetimeCutoff X.lifetime X.path g r.toNNReal ω ∂P)
          (volume.restrict (Ioc 0 t)) := hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      apply hh.congr (ae_of_all _ fun r => ?_)
      rw [show (∫ y, g y ∂ν r) = ∫ ω, g (X.path r.toNNReal ω) ∂P from
        integral_map (hXm r).aemeasurable hg.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hAlive] with ω ha
      simp only [scalarLifetimeCutoff,ha,WithTop.coe_lt_top,ite_true]
    · exact ae_of_all _ fun r => by
        have hh := norm_integral_le_of_norm_le_const (μ := ν r) (C := (Cg : ℝ)) (ae_of_all _ hgB)
        simpa only [probReal_univ,mul_one] using hh
  have hDyn' : (∫ x, f x ∂ν t) - (∫ x, f x ∂ν s) = ∫ r in s..t, ∫ x, g x ∂ν r := by
    have hgIntS : IntervalIntegrable (fun r => ∫ x, g x ∂ν r) volume 0 s :=
      hgInt.mono_set (by rw [uIcc_of_le hs.le,uIcc_of_le (hs.le.trans hst)]; exact Icc_subset_Icc le_rfl hst)
    rw [← intervalIntegral.integral_interval_sub_left hgInt hgIntS,
      intervalIntegral.integral_of_le hs.le,intervalIntegral.integral_of_le (hs.le.trans hst)]
    linarith only [hDyn t (hs.le.trans hst),hDyn s hs.le]
  have hFlux (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ x, g x ∂ν r) = ∫ x in l..u, ψ x * W r x := by
    have hrp := hs.trans_le hr.1
    exact integral_generator_of_primitive_eq_flux R (ν r) (p r) (dp r) (hDens r hrp)
      (hPtime r hrp) (hDPtime r hrp) (hpPos r hrp) (hpD r hrp) hlu hI ψ hψ₁ hSup g
      (fun y => by rw [hGen y,scalarDiffusionGenerator,hfD])
  refine ⟨l,u,hlu,hI,hSup,?_⟩
  exact (integral_lowerPrimitive_eq_integral_upperTail (ν t) ψ hψI).symm.trans <| calc
    _ = (∫ x, f x ∂ν s) + ∫ r in s..t, ∫ x, g x ∂ν r := by linarith only [hDyn']
    _ = (∫ x, ψ x * U s x) + (∫ r in s..t, ∫ x in l..u, ψ x * W r x) := by
      rw [integral_lowerPrimitive_eq_integral_upperTail (ν s) ψ hψI]
      congr 1
      exact intervalIntegral.integral_congr fun r hr => hFlux r (by simpa only [uIcc_of_le hst] using hr)

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
