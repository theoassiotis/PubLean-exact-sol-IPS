module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerAnchorMass
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerEntranceLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
import Mathlib.Tactic

/-! Pointwise killed scalar density traces at the physical endpoints
whose Feller N test diverges, from a local interior off-diagonal envelope. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem density_point_le_of_local_mass_le
    (μ : Measure ℝ) (p : ℝ → ℝ)
    (hDensity : μ = volume.withDensity (fun z => ENNReal.ofReal (p z)))
    {U : Set ℝ} (hU : IsOpen U) {y C : ℝ} (hy : y ∈ U) (hC : 0 ≤ C)
    (hp : ContinuousAt p y)
    (hBnd : ∀ A ⊆ U, MeasurableSet A → μ A ≤ ENNReal.ofReal C * volume A) :
    p y ≤ C := by
  by_contra! hgt
  let d := (C+p y)/2
  have hd : C < d := by dsimp [d]; linarith
  have hdy : d < p y := by dsimp [d]; linarith
  have hw : U ∩ {z | d < p z} ∈ 𝓝 y :=
    inter_mem (hU.mem_nhds hy) (hp.tendsto (Ioi_mem_nhds hdy))
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hw
  let W := Metric.ball y r
  have hWm : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hW : W ⊆ U := hrW.trans inter_subset_left
  have hPos : 0 < volume W := by rw [show W = _ from rfl, Real.volume_ball]; positivity
  have hFin : volume W ≠ ⊤ := by rw [show W = _ from rfl, Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have hLower : ENNReal.ofReal d * volume W ≤ μ W := by
    have hLower' : ∀ᵐ z ∂volume.restrict W, ENNReal.ofReal d ≤ ENNReal.ofReal (p z) := by
      filter_upwards [ae_restrict_mem hWm] with z hz
      exact ENNReal.ofReal_le_ofReal (hrW hz).2.le
    rw [hDensity, withDensity_apply _ hWm]
    have h := lintegral_mono_ae hLower'
    rwa [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  have hStrict : ENNReal.ofReal C * volume W < ENNReal.ofReal d * volume W := by
    simpa only [mul_comm] using
      ENNReal.mul_lt_mul_right hPos.ne' hFin ((ENNReal.ofReal_lt_ofReal_iff (hC.trans_lt hd)).mpr hd)
  exact (not_le_of_gt hStrict) (hLower.trans (hBnd W hW hWm))

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

private theorem anchor_kernel_le_of_local_density_envelope
    (q : I) {U : Set ℝ} (hqU : q.val ∉ U) (T M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ))
    {A : Set ℝ} (hA : MeasurableSet A) (hAU : A ⊆ U) (s : ℝ≥0) (hsT : s ≤ T) :
    F.kernel R (q,s) A ≤ (M : ℝ≥0∞) * volume A := by
  rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
  · rw [F.kernel_zero R q, Measure.dirac_apply' _ hA, indicator_of_notMem (fun h => hqU (hAU h))]
    exact bot_le
  · have h := (actualLifetimeRegularDensity_properties F R hNull hc hk hs).1 q
    rw [h.2, withDensity_apply _ hA]
    have h' : ∀ᵐ z ∂volume.restrict A,
        ENNReal.ofReal (actualLifetimeRegularDensity F R hNull hc hk s q.val z) ≤ (M : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem hA] with z hz
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hEnv s hs hsT z (hAU hz))
    exact (lintegral_mono_ae h').trans_eq (by rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter])

private theorem density_le_hitAnchor_of_local_mass
    (x q : I) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (y : I) (hy : y.val ∈ U) (M : ℝ≥0)
    (hMass : ∀ A ⊆ U, MeasurableSet A →
      F.kernel R (x,t) A ≤ ((M : ℝ≥0∞) * volume A) * P ((F.interior x).hitsInteriorLevelBy q.val t)) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val ≤
      (M : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T) := by
  let p := actualLifetimeRegularDensity F R hNull hc hk t x.val
  let H := (F.interior x).hitsInteriorLevelBy q.val T
  have hp : ContinuousOn p I := by
    let z : I × {s : ℝ≥0 // 0 < s} := (x,⟨t,ht⟩)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (actualLifetimeRegularDensity_continuous F R hNull hc hk).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : I => (z,y)))
  have hMono : P ((F.interior x).hitsInteriorLevelBy q.val t) ≤ P H := by
    apply measure_mono
    intro ω hω
    obtain ⟨s,hs,hsL,hsq⟩ := hω
    exact ⟨s,hs.trans htT,hsL,hsq⟩
  apply density_point_le_of_local_mass_le (F.kernel R (x,t)) p
    ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 x).2 hU hy
    (mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg) (hp.continuousAt (R.isOpen.mem_nhds y.property))
  intro A hAU hA
  calc
    _ ≤ ((M : ℝ≥0∞) * volume A) * P ((F.interior x).hitsInteriorLevelBy q.val t) := hMass A hAU hA
    _ ≤ ((M : ℝ≥0∞) * volume A) * P H := mul_le_mul_of_nonneg_left hMono bot_le
    _ = ENNReal.ofReal ((M : ℝ) * P.real H) * volume A := by
      rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P H)]
      ac_rfl

/-- For a local off-diagonal envelope at an interior anchor, the actual
density to its right is bounded by that envelope times the actual hit
probability from any lower start. -/
theorem actualDensity_le_hitAnchor_of_upperEnvelope
    (x q : I) (hxq : x.val < q.val) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Ioi q.val)
    (y : I) (hy : y.val ∈ U) (M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ)) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val ≤
      (M : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T) := by
  apply F.density_le_hitAnchor_of_local_mass R hNull hc hk x q ht htT hU y hy M
  intro A hAU hA
  apply F.kernel_upperSet_le_hitAnchor_mul R hNull hc hk x q hxq t hA
    (hAU.trans (hUq.trans Ioi_subset_Ici_self)) ((M : ℝ≥0∞) * volume A)
  intro s hs
  exact F.anchor_kernel_le_of_local_density_envelope R hNull hc hk q
    (fun h => (lt_irrefl q.val) (hUq h)) T M hEnv hA hAU s (hs.trans htT)

/-- The corresponding bound for a right start and a terminal density
below the separating interior anchor. -/
theorem actualDensity_le_hitAnchor_of_lowerEnvelope
    (x q : I) (hqx : q.val < x.val) {t T : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Iio q.val)
    (y : I) (hy : y.val ∈ U) (M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ)) :
    actualLifetimeRegularDensity F R hNull hc hk t x.val y.val ≤
      (M : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T) := by
  apply F.density_le_hitAnchor_of_local_mass R hNull hc hk x q ht htT hU y hy M
  intro A hAU hA
  apply F.kernel_lowerSet_le_hitAnchor_mul R hNull hc hk x q hqx t hA
    (hAU.trans (hUq.trans Iio_subset_Iic_self)) ((M : ℝ≥0∞) * volume A)
  intro s hs
  exact F.anchor_kernel_le_of_local_density_envelope R hNull hc hk q
    (fun h => (lt_irrefl q.val) (hUq h)) T M hEnv hA hAU s (hs.trans htT)

/-- A diverging lower N test and a local off-diagonal interior envelope
give the actual density trace at the lower end, uniformly up to T. -/
theorem eventually_actualDensity_lt_of_lowerN
    (q : I) (hN : scalarFellerLowerN a b I c k q.val = ⊤)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Ioi q.val)
    (T M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingLower I), ∀ t : ℝ≥0, 0 < t → t ≤ T →
      ∀ y : I, y.val ∈ U → actualLifetimeRegularDensity F R hNull hc hk t x.val y.val < ε := by
  have hh := F.tendsto_upperHitBy_of_lowerN R (fun N _ hN => hNull N hN) hc hk q.property hN T
  have hLim : Tendsto (fun x : I => (M : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, mul_zero] using h.const_mul (M : ℝ)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen q.property)), hLim.eventually (gt_mem_nhds hε)]
    with x hx hh t ht htT y hy
  exact (F.actualDensity_le_hitAnchor_of_upperEnvelope R hNull hc hk x q (EReal.coe_lt_coe_iff.mp hx)
    ht htT hU hUq y hy M hEnv).trans_lt hh

/-- The actual upper density trace under divergence of the upper N test. -/
theorem eventually_actualDensity_lt_of_upperN
    (q : I) (hN : scalarFellerUpperN a b I c k q.val = ⊤)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Iio q.val)
    (T M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I), ∀ t : ℝ≥0, 0 < t → t ≤ T →
      ∀ y : I, y.val ∈ U → actualLifetimeRegularDensity F R hNull hc hk t x.val y.val < ε := by
  have hh := F.tendsto_lowerHitBy_of_upperN R (fun N _ hN => hNull N hN) hc hk q.property hN T
  have hLim : Tendsto (fun x : I => (M : ℝ) * P.real ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, mul_zero] using h.const_mul (M : ℝ)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen q.property)), hLim.eventually (gt_mem_nhds hε)]
    with x hx hh t ht htT y hy
  exact (F.actualDensity_le_hitAnchor_of_lowerEnvelope R hNull hc hk x q (EReal.coe_lt_coe_iff.mp hx)
    ht htT hU hUq y hy M hEnv).trans_lt hh

/-- The fixed-positive-time actual lower endpoint trace. -/
theorem actualDensity_tendsto_zero_of_lowerN
    (q y : I) (hN : scalarFellerLowerN a b I c k q.val = ⊤)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Ioi q.val) (hy : y.val ∈ U)
    (T M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ))
    {t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    Tendsto (fun x : I => actualLifetimeRegularDensity F R hNull hc hk t x.val y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [F.eventually_actualDensity_lt_of_lowerN R hNull hc hk q hN hU hUq T M hEnv ε hε]
    with x h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x y.val)]
  exact h t ht htT y hy

/-- The fixed-positive-time actual upper endpoint trace. -/
theorem actualDensity_tendsto_zero_of_upperN
    (q y : I) (hN : scalarFellerUpperN a b I c k q.val = ⊤)
    {U : Set ℝ} (hU : IsOpen U) (hUq : U ⊆ Iio q.val) (hy : y.val ∈ U)
    (T M : ℝ≥0)
    (hEnv : ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ z ∈ U,
      actualLifetimeRegularDensity F R hNull hc hk s q.val z ≤ (M : ℝ))
    {t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T) :
    Tendsto (fun x : I => actualLifetimeRegularDensity F R hNull hc hk t x.val y.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [F.eventually_actualDensity_lt_of_upperN R hNull hc hk q hN hU hUq T M hEnv ε hε]
    with x h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).2.1 x y.val)]
  exact h t ht htT y hy

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
