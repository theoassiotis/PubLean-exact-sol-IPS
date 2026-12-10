module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerEntranceLimit
public import InterlacingDiffusions.Stochastic.FellerUpperFiniteBounds
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitLocation
import Mathlib.Tactic

/-! Near a finite-scale absorbing endpoint, every actual surviving hit of a
fixed interior anchor is bounded by a scale ratio. This includes regular
absorption, where the Feller N test may be finite. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.ScalarDiffusionRegularOn
open Stochastic

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem scalePrimitive_tendsto_physicalLower_of_bddBelow {c k : ℝ}
    (hc : c ∈ I) (hk : 0 < k)
    (hB : BddBelow (scalarScalePrimitive a b c k '' I)) :
    Tendsto (fun x : I => scalarScalePrimitive a b c k x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingLower I))
      (𝓝 (sInf (scalarScalePrimitive a b c k '' I))) := by
  let s := scalarScalePrimitive a b c k
  let L := sInf (s '' I)
  have hNonempty : (s '' I).Nonempty := ⟨s c,c,hc,rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨q,hq,rfl⟩,hqL⟩ := (csInf_lt_iff hB hNonempty).mp (lt_add_of_pos_right L hε)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen hq))] with x hx
  have hLo : L ≤ s x.val := csInf_le hB ⟨x.val,x.property,rfl⟩
  have hHi := (R.scalePrimitive_strictMonoOn hc hk).monotoneOn x.property hq
    (EReal.coe_lt_coe_iff.mp hx).le
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hLo)]
  exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hHi.trans_lt hqL)

theorem scalePrimitive_tendsto_physicalUpper_of_bddAbove {c k : ℝ}
    (hc : c ∈ I) (hk : 0 < k)
    (hB : BddAbove (scalarScalePrimitive a b c k '' I)) :
    Tendsto (fun x : I => scalarScalePrimitive a b c k x.val)
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I))
      (𝓝 (sSup (scalarScalePrimitive a b c k '' I))) := by
  let s := scalarScalePrimitive a b c k
  let U := sSup (s '' I)
  have hNonempty : (s '' I).Nonempty := ⟨s c,c,hc,rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨q,hq,rfl⟩,hqU⟩ := (lt_csSup_iff hB hNonempty).mp (sub_lt_self U hε)
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen hq))] with x hx
  have hHi : s x.val ≤ U := le_csSup hB ⟨x.val,x.property,rfl⟩
  have hLo := (R.scalePrimitive_strictMonoOn hc hk).monotoneOn hq x.property
    (EReal.coe_lt_coe_iff.mp hx).le
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hHi)]
  exact sub_lt_comm.mp (hqU.trans_le hLo)

end InterlacingDiffusions.ScalarDiffusionRegularOn

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem upperHitBy_le_of_scaleBound
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hxq : x < q) (T : ℝ≥0)
    (L : ℝ) (hBound : ∀ z ∈ I, L ≤ scalarScalePrimitive a b c k z) :
    P (F.hitsInteriorLevelBy q T) ≤
      ENNReal.ofReal ((scalarScalePrimitive a b c k x-L)/(scalarScalePrimitive a b c k q-L)) := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hL (n : ℕ) : E.lower n ∈ I :=
    E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R E.lower (fun _ => q) x E.lower_initial (fun _ => hxq) hL (fun _ => hq)
  let s := scalarScalePrimitive a b c k
  let A (n : ℕ) : Set Ω := {ω | (Q n).exitLocation ω = q}
  have hA (n : ℕ) : 1 * P (A n) ≤ ENNReal.ofReal ((s x-L)/(s q-L)) := by
    rw [one_mul, ← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
    apply ENNReal.ofReal_le_ofReal
    change P.real (A n) ≤ _
    rw [show P.real (A n) = (s x-s (E.lower n))/(s q-s (E.lower n)) from
      ((Q n).exit_endpoint_probabilities R (E.lower_initial n) hxq hc hk (hL n) hq).1]
    have hLeft : s (E.lower n) < s q :=
      R.scalePrimitive_strictMonoOn hc hk (hL n) hq ((E.lower_initial n).trans hxq)
    have hMid : s x < s q := R.scalePrimitive_strictMonoOn hc hk hx hq hxq
    have hB : L ≤ s (E.lower n) := hBound _ (hL n)
    apply (div_le_div_iff₀ (sub_pos.mpr hLeft) (sub_pos.mpr (hB.trans_lt hLeft))).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hMid.le) (sub_nonneg.mpr hB)]
  rw [← one_mul (P (F.hitsInteriorLevelBy q T))]
  refine mul_measure_le_of_ae_eventually ?_ hA
  have hTrace := ae_all_iff.mpr (fun n =>
    compact_exit_trace_before_interior_lifetime R (E.lower_initial n) hxq
      (R.ordConnected.out (hL n) hq) F (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R (E.lower_initial n) hxq hc hk (hL n) hq)
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).path_mem_Ioo_of_lt_exitNNReal R (E.lower_initial n) hxq hc hk (hL n) hq)
  filter_upwards [F.path_prefix,hTrace,hEnd,hBefore] with ω hp hTr hEn hB hω
  obtain ⟨t,_,hLife,hqω⟩ := hω
  obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hAbove (s : ℝ≥0) (hst : s ≤ t) : E.lower n < F.path s ω := by
    apply (E.lower_antitone hn).trans_lt
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before
      (scalarInteriorSensor (F.prefix_data j).path (E.lower j) (E.upper j))
      (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).1
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).2
    rw [(hTr n).2 t hlt.le, hqω] at h
    exact (lt_irrefl q) h
  have hloc : (Q n).exitLocation ω = q := by
    rcases hEn n with hleft | hright
    · have h := hAbove ((Q n).exitNNReal ω) he
      rw [← (hTr n).2 _ le_rfl] at h
      change E.lower n < (Q n).exitLocation ω at h
      rw [hleft] at h
      exact ((lt_irrefl _) h).elim
    · exact hright
  exact hloc


theorem lowerHitBy_le_of_scaleBound
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) (hqx : q < x) (T : ℝ≥0)
    (U : ℝ) (hBound : ∀ z ∈ I, scalarScalePrimitive a b c k z ≤ U) :
    P (F.hitsInteriorLevelBy q T) ≤
      ENNReal.ofReal ((U-scalarScalePrimitive a b c k x)/(U-scalarScalePrimitive a b c k q)) := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hU (n : ℕ) : E.upper n ∈ I :=
    E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le, le_rfl⟩
  obtain ⟨Q⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull
    R (fun _ => q) E.upper x (fun _ => hqx) E.upper_initial (fun _ => hq) hU
  let s := scalarScalePrimitive a b c k
  let A (n : ℕ) : Set Ω := {ω | (Q n).exitLocation ω = q}
  have hA (n : ℕ) : 1 * P (A n) ≤ ENNReal.ofReal ((U-s x)/(U-s q)) := by
    rw [one_mul, ← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
    apply ENNReal.ofReal_le_ofReal
    change P.real (A n) ≤ _
    rw [show P.real (A n) = (s (E.upper n)-s x)/(s (E.upper n)-s q) from
      ((Q n).exit_endpoint_probabilities R hqx (E.upper_initial n) hc hk hq (hU n)).2]
    have hRight : s q < s (E.upper n) :=
      R.scalePrimitive_strictMonoOn hc hk hq (hU n) (hqx.trans (E.upper_initial n))
    have hMid : s q < s x := R.scalePrimitive_strictMonoOn hc hk hq hx hqx
    have hB : s (E.upper n) ≤ U := hBound _ (hU n)
    apply (div_le_div_iff₀ (sub_pos.mpr hRight) (sub_pos.mpr (hRight.trans_le hB))).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hMid.le) (sub_nonneg.mpr hB)]
  rw [← one_mul (P (F.hitsInteriorLevelBy q T))]
  refine mul_measure_le_of_ae_eventually ?_ hA
  have hTrace := ae_all_iff.mpr (fun n =>
    compact_exit_trace_before_interior_lifetime R hqx (E.upper_initial n)
      (R.ordConnected.out hq (hU n)) F (Q n))
  have hEnd := ae_all_iff.mpr (fun n => (Q n).exitLocation_endpoints R hqx (E.upper_initial n) hc hk hq (hU n))
  have hBefore := ae_all_iff.mpr (fun n =>
    (Q n).path_mem_Ioo_of_lt_exitNNReal R hqx (E.upper_initial n) hc hk hq (hU n))
  filter_upwards [F.path_prefix,hTrace,hEnd,hBefore] with ω hp hTr hEn hB hω
  obtain ⟨t,_,hLife,hqω⟩ := hω
  obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLife
  filter_upwards [eventually_ge_atTop j] with n hn
  have hBelow (s : ℝ≥0) (hst : s ≤ t) : F.path s ω < E.upper n := by
    apply lt_of_lt_of_le ?_ (E.upper_monotone hn)
    rw [hp j s (hst.trans hj.le)]
    have h := boundedClosedExitTime_before
      (scalarInteriorSensor (F.prefix_data j).path (E.lower j) (E.upper j))
      (scalarInteriorHorizon j) ω s (hst.trans_lt hj)
    exact sub_pos.mp (lt_min_iff.mp h).2
  have he : (Q n).exitNNReal ω ≤ t := by
    by_contra! hlt
    have h := (hB n t hlt).1
    rw [(hTr n).2 t hlt.le, hqω] at h
    exact (lt_irrefl q) h
  have hloc : (Q n).exitLocation ω = q := by
    rcases hEn n with hleft | hright
    · exact hleft
    · have h := hBelow ((Q n).exitNNReal ω) he
      rw [← (hTr n).2 _ le_rfl] at h
      change (Q n).exitLocation ω < E.upper n at h
      rw [hright] at h
      exact ((lt_irrefl _) h).elim
  exact hloc

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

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

include R hNull hc hk in
theorem tendsto_upperHitBy_of_lowerSigma_lt_top
    (q₀ q : I) (hSigma : scalarFellerLowerSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) :
    Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
  let s := scalarScalePrimitive a b c k
  let L := sInf (s '' I)
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top hc hk q₀.property hSigma
  have hb : BddBelow (s '' I) := ⟨B,by rintro _ ⟨z,hz,rfl⟩; exact hB z hz⟩
  have hLB (z : ℝ) (hz : z ∈ I) : L ≤ s z := csInf_le hb ⟨z,hz,rfl⟩
  have hS : Tendsto (fun x : I => (s x.val-L)/(s q.val-L))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
    simpa only [L,s,sub_self,zero_div] using ((R.scalePrimitive_tendsto_physicalLower_of_bddBelow
      hc hk hb).sub_const L).div_const (s q.val-L)
  have hLim : Tendsto (fun x : I => ENNReal.ofReal ((s x.val-L)/(s q.val-L)))
      (scalarEndpointStartFilter I (scalarAbsorbingLower I)) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingLower I)).eventually
    (gt_mem_nhds (scalarAbsorbingLower_lt_coe R.isOpen q.property))] with x hx
  exact (F.interior x).upperHitBy_le_of_scaleBound R (fun N _ hN => hNull N hN)
    hc hk q.property (EReal.coe_lt_coe_iff.mp hx) T L hLB

include R hNull hc hk in
theorem tendsto_lowerHitBy_of_upperSigma_lt_top
    (q₀ q : I) (hSigma : scalarFellerUpperSigma a b I c k q₀.val < ⊤) (T : ℝ≥0) :
    Tendsto (fun x : I => P ((F.interior x).hitsInteriorLevelBy q.val T))
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
  let s := scalarScalePrimitive a b c k
  let U := sSup (s '' I)
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_upperBound_of_upperSigma_lt_top hc hk q₀.property hSigma
  have hb : BddAbove (s '' I) := ⟨B,by rintro _ ⟨z,hz,rfl⟩; exact hB z hz⟩
  have hUB (z : ℝ) (hz : z ∈ I) : s z ≤ U := le_csSup hb ⟨z,hz,rfl⟩
  have hS : Tendsto (fun x : I => (U-s x.val)/(U-s q.val))
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
    simpa only [U,s,sub_self,zero_div] using ((R.scalePrimitive_tendsto_physicalUpper_of_bddAbove
      hc hk hb).const_sub U).div_const (U-s q.val)
  have hLim : Tendsto (fun x : I => ENNReal.ofReal ((U-s x.val)/(U-s q.val)))
      (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_scalarEndpointStartFilter I (scalarAbsorbingUpper I)).eventually
    (lt_mem_nhds (coe_lt_scalarAbsorbingUpper R.isOpen q.property))] with x hx
  exact (F.interior x).lowerHitBy_le_of_scaleBound R (fun N _ hN => hNull N hN)
    hc hk q.property (EReal.coe_lt_coe_iff.mp hx) T U hUB

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
