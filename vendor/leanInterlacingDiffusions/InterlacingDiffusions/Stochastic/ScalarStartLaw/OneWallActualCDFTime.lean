module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.LeftRight

/-! The actual continued/absorbed path is continuous through the physical
opposite-end lifetime. Its full CDF is jointly continuous in positive time
and interior terminal threshold, including for a start at the reflecting wall. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

namespace ScalarOneWallFamily

variable {ξ : Ω → ℝ}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b E ξ)

include R D in
theorem absorbedPath_continuous_ae : ∀ᵐ ω ∂P, Continuous (fun t => F.absorbedPath t ω) := by
  filter_upwards [F.path_push_continuousAt_before_lifetime,F.finite_lifetime_tendsto_oppositeEndpoint R D]
    with ω hPath hTrace
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · have hh : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < F.lifetime ω :=
      (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds ht
    exact (continuous_coe_real_ereal.continuousAt.comp (hPath t ht).1).congr
      (hh.mono fun s hs => (ite_eq_left hs).symm)
  · rcases lt_or_eq_of_le (le_of_not_gt ht) with ht' | ht'
    · have hh : ∀ᶠ s : ℝ≥0 in 𝓝 t, F.lifetime ω < (s : WithTop ℝ≥0) :=
        (isOpen_lt continuous_const WithTop.continuous_coe).mem_nhds ht'
      exact continuousAt_const.congr (hh.mono fun s hs => (ite_eq_right hs.not_gt).symm)
    · apply continuousAt_iff_continuous_left'_right'.2
      have hE : F.absorbedPath t ω = E.oppositeEndpoint := ite_eq_right ht
      constructor
      · change Tendsto _ (𝓝[<] t) (𝓝 (F.absorbedPath t ω))
        rw [hE]
        apply (hTrace t ht').congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hc : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr (show s < t from hs)
        exact (ite_eq_left (hc.trans_eq ht'.symm)).symm
      · change Tendsto _ (𝓝[>] t) (𝓝 (F.absorbedPath t ω))
        rw [hE]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hc : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr (show t < s from hs)
        exact (ite_eq_right (ht'.trans_lt hc).not_gt).symm

include R D in
theorem absorbedLaw_real_Iic_continuousAt {t : ℝ≥0} (ht : 0 < t) {y : ℝ}
    (hy : y ∈ insert wall I) :
    ContinuousAt (fun w : ℝ≥0 × ℝ => (F.absorbedLaw w.1).real (Iic (w.2 : EReal))) (t,y) := by
  let H (w : ℝ≥0 × ℝ) (ω : Ω) : ℝ := (Iic (w.2 : EReal)).indicator 1 (F.absorbedPath w.1 ω)
  have hPath (s : ℝ≥0) : Measurable (F.absorbedPath s) :=
    F.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := s))
  have hEq (w : ℝ≥0 × ℝ) : (F.absorbedLaw w.1).real (Iic (w.2 : EReal)) = ∫ ω, H w ω ∂P := by
    change (P.map (F.absorbedPath w.1)).real (Iic (w.2 : EReal)) = _
    rw [← integral_indicator_one measurableSet_Iic,integral_map (hPath w.1).aemeasurable]
    exact (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  simp_rw [hEq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun w =>
      ((measurable_const.indicator measurableSet_Iic).comp (hPath w.1)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => Eventually.of_forall fun ω => by
      by_cases h : F.absorbedPath w.1 ω ∈ Iic (w.2 : EReal) <;> simp [H,h]
  · exact integrable_const 1
  · have hNe : ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ (y : EReal) := by
      have hz := F.absorbedLaw_singleton_of_mem R D ht hy
      rw [absorbedLaw,Measure.map_apply (hPath t) (measurableSet_singleton _)] at hz
      apply ae_iff.mpr
      simpa only [not_ne_iff,preimage,mem_singleton_iff] using hz
    filter_upwards [F.absorbedPath_continuous_ae R D,hNe] with ω hCont hNe
    have hP : Continuous (fun w : ℝ≥0 × ℝ => F.absorbedPath w.1 ω) := hCont.comp continuous_fst
    have hY : Continuous (fun w : ℝ≥0 × ℝ => (w.2 : EReal)) :=
      continuous_coe_real_ereal.comp continuous_snd
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hnear : ∀ᶠ w : ℝ≥0 × ℝ in 𝓝 (t,y), F.absorbedPath w.1 ω < (w.2 : EReal) :=
        (isOpen_lt hP hY).mem_nhds (show (t,y) ∈ _ from hlt)
      have hm : F.absorbedPath t ω ∈ Iic (y : EReal) := hlt.le
      have hh : H (t,y) ω = 1 := by simp only [H,indicator_of_mem hm,Pi.one_apply]
      rw [hh]
      apply tendsto_const_nhds.congr'
      filter_upwards [hnear] with w hw
      have hm : F.absorbedPath w.1 ω ∈ Iic (w.2 : EReal) := hw.le
      simp only [H,indicator_of_mem hm,Pi.one_apply]
    · have hnear : ∀ᶠ w : ℝ≥0 × ℝ in 𝓝 (t,y), (w.2 : EReal) < F.absorbedPath w.1 ω :=
        (isOpen_lt hY hP).mem_nhds (show (t,y) ∈ _ from hgt)
      have hm : F.absorbedPath t ω ∉ Iic (y : EReal) := hgt.not_ge
      have hh : H (t,y) ω = 0 := by simp only [H,indicator_of_notMem hm]
      rw [hh]
      apply tendsto_const_nhds.congr'
      filter_upwards [hnear] with w hw
      have hm : F.absorbedPath w.1 ω ∉ Iic (w.2 : EReal) := hw.not_ge
      simp only [H,indicator_of_notMem hm]

end ScalarOneWallFamily

namespace ScalarStartLaw.OneWallLifetimeKernelFamily

variable (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

include R D in
theorem absorbedRealCDF_continuousAt_time_terminal (x : ↑(insert wall I : Set ℝ))
    {t : ℝ≥0} (ht : 0 < t) (y : I) :
    ContinuousAt (fun w : ℝ≥0 × ℝ => F.absorbedRealCDF w.1 x.val w.2) (t,y.val) := by
  simp_rw [F.absorbedRealCDF_apply x.property]
  exact (F.actual x).absorbedLaw_real_Iic_continuousAt R D ht (Or.inr y.property)

end ScalarStartLaw.OneWallLifetimeKernelFamily
end InterlacingDiffusions.Stochastic
