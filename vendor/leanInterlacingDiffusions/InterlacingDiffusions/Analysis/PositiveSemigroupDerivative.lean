module

public import InterlacingDiffusions.Analysis.PositiveSemigroupFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Positive-time derivative of the spectral-power semigroup. -/

@[expose] public section
namespace InterlacingDiffusions.Analysis

open Set Filter
open scoped NNReal Topology

/-- An actual candidate scalar spectral derivative remains jointly
continuous as the spectral value approaches zero. -/
theorem continuous_log_mul_rpow_pos_nnreal :
    Continuous (fun q : Ioi (0 : ℝ) × ℝ≥0 => Real.log (q.2 : ℝ) * (q.2 : ℝ) ^ q.1.val) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have hX : Continuous (fun q : Ioi (0 : ℝ) × ℝ≥0 => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hT : Continuous (fun q : Ioi (0 : ℝ) × ℝ≥0 => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  by_cases hx : x = 0
  · subst x
    let r := t.val / 2
    have hr : 0 < r := div_pos t.property (by norm_num)
    have hrt : r < t.val := half_lt_self t.property
    have hNearT : ∀ᶠ q : Ioi (0 : ℝ) × ℝ≥0 in 𝓝 (t,0), r < q.1.val :=
      (hT.tendsto (t,0)).eventually (lt_mem_nhds hrt)
    have hNearX : ∀ᶠ q : Ioi (0 : ℝ) × ℝ≥0 in 𝓝 (t,0), (q.2 : ℝ) < 1 :=
      (hX.tendsto (t,0)).eventually (gt_mem_nhds (by norm_num : ((0 : ℝ≥0) : ℝ) < 1))
    have hrcont : ContinuousWithinAt (fun z : ℝ => Real.log z * z ^ r) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt,Real.log_zero,zero_mul] using
        tendsto_log_mul_rpow_nhdsGT_zero hr
    have hrcont' : ContinuousWithinAt (fun z : ℝ => Real.log z * z ^ r) (Ici 0) 0 := by
      rw [← Ioi_insert]
      exact hrcont.insert
    have hNonneg : Tendsto (fun q : Ioi (0 : ℝ) × ℝ≥0 => (q.2 : ℝ)) (𝓝 (t,0)) (𝓝[≥] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [NNReal.coe_zero] using hX.tendsto (t,0),
        Eventually.of_forall fun q => q.2.coe_nonneg⟩
    have hrLim : Tendsto (fun q : Ioi (0 : ℝ) × ℝ≥0 => Real.log (q.2 : ℝ) * (q.2 : ℝ) ^ r)
        (𝓝 (t,0)) (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_zero,zero_mul] using hrcont'.tendsto.comp hNonneg
    change Tendsto (fun q : Ioi (0 : ℝ) × ℝ≥0 => Real.log (q.2 : ℝ) * (q.2 : ℝ) ^ q.1.val)
      (𝓝 (t,0)) (𝓝 (Real.log ((0 : ℝ≥0) : ℝ) * ((0 : ℝ≥0) : ℝ) ^ t.val))
    rw [NNReal.coe_zero,Real.log_zero,zero_mul]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun q => ‖Real.log (q.2 : ℝ) * (q.2 : ℝ) ^ r‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hNearT,hNearX] with q hqt hqx
      by_cases hq : q.2 = 0
      · simp [hq]
      have hQpos : (0 : ℝ) < (q.2 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq)
      have he := Real.rpow_le_rpow_of_exponent_ge hQpos hqx.le hqt.le
      simp only [norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg q.2.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
    · simpa only [norm_zero] using hrLim.norm
  · have hx' : ((x : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hx
    have hLog : ContinuousAt (fun q : Ioi (0 : ℝ) × ℝ≥0 => Real.log (q.2 : ℝ)) (t,x) :=
      ContinuousAt.comp_of_eq (f := fun q : Ioi (0 : ℝ) × ℝ≥0 => (q.2 : ℝ)) (x := (t,x))
        (Real.continuousAt_log hx') hX.continuousAt rfl
    have hPair := hX.prodMk hT
    have hPow : ContinuousAt (fun q : Ioi (0 : ℝ) × ℝ≥0 => (q.2 : ℝ) ^ q.1.val) (t,x) :=
      ContinuousAt.comp_of_eq (f := fun q : Ioi (0 : ℝ) × ℝ≥0 => ((q.2 : ℝ),q.1.val)) (x := (t,x))
        (Real.continuousAt_rpow_of_pos (x,t.val) t.property) hPair.continuousAt rfl
    exact hLog.mul hPow



open MeasureTheory
open scoped Interval

/-- Positive-time differentiation in operator norm, including zero spectrum. -/
theorem positiveOperator_rpow_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : H →L[ℂ] H) (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (CFC.rpow a) (cfc (fun z : ℝ => Real.log z * z ^ t) a) t := by
  let X := spectrum ℝ a
  have hSa := IsSelfAdjoint.of_nonneg ha
  let v (x : X) : ℝ≥0 := ⟨x.val,spectrum_nonneg_of_nonneg ha x.property⟩
  have hv : Continuous v := continuous_subtype_val.subtype_mk _
  let D₀ (s : Ioi (0 : ℝ)) : C(X,ℝ) := ⟨fun x => Real.log x.val * x.val ^ s.val,
    continuous_log_mul_rpow_pos_nnreal.comp (continuous_const.prodMk hv)⟩
  have hD₀ : Continuous D₀ :=
    ContinuousMap.continuous_of_continuous_uncurry D₀
      (continuous_log_mul_rpow_pos_nnreal.comp (continuous_fst.prodMk (hv.comp continuous_snd)))
  let D (s : ℝ) : C(X,ℝ) := if hs : 0 < s then D₀ ⟨s,hs⟩ else 0
  have hD : ContinuousOn D (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Ioi (0 : ℝ) => D s.val)
    have hEq (s : Ioi (0 : ℝ)) : D s.val = D₀ s := by
      have hs : 0 < s.val := s.property
      rw [show D s.val = _ from dite_eq_left hs]
    simpa only [hEq] using hD₀
  let E (s : ℝ) (hs : 0 < s) : C(X,ℝ) :=
    ⟨fun x => x.val ^ s,continuous_iff_continuousAt.mpr fun x => ContinuousAt.comp_of_eq
      (f := fun x : X => x.val) (x := x) (Real.continuousAt_rpow_const x.val s (Or.inr hs.le))
      continuous_subtype_val.continuousAt rfl⟩
  let K := cfcL (R := ℝ) hSa
  let G := K ∘ D
  have hG : ContinuousOn G (Ioi 0) := K.continuous.comp_continuousOn hD
  have hE (s : ℝ) (hs : 0 < s) : CFC.rpow a s = K (E s hs) := by
    change a ^ s = cfcHom hSa (E s hs)
    rw [CFC.rpow_eq_cfc_real ha,cfc_apply _ _ hSa
      (fun x _ => (Real.continuousAt_rpow_const x s (Or.inr hs.le)).continuousWithinAt)]
    congr 1
  have hD_apply (s : ℝ) (hs : 0 < s) (x : X) : D s x = Real.log x.val * x.val ^ s := by
    rw [show D s = D₀ ⟨s,hs⟩ from dite_eq_left hs]
    rfl
  have hG_t : G t = cfc (fun z : ℝ => Real.log z * z ^ t) a := by
    have hC : ContinuousOn (fun z : ℝ => Real.log z * z ^ t) X := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (D₀ ⟨t,ht⟩).continuous
    rw [cfc_apply _ _ hSa hC]
    change cfcHom hSa (D t) = _
    simp only [D,dite_eq_left ht]
    rfl
  have hInt (s : ℝ) (hs : 0 < s) : (∫ r in t..s, G r) = CFC.rpow a s - CFC.rpow a t := by
    have hu : uIcc t s ⊆ Ioi (0 : ℝ) := fun r hr => (lt_min ht hs).trans_le hr.1
    have hDc := hD.mono hu
    have hint : IntervalIntegrable D volume t s := hDc.intervalIntegrable
    have hDE : (∫ r in t..s, D r) = E s hs - E t ht := by
      ext x
      let L : C(X,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
      change L (∫ r in t..s, D r) = x.val ^ s - x.val ^ t
      rw [← L.intervalIntegral_comp_comm hint]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro r hru
        change HasDerivAt (fun z : ℝ => x.val ^ z) (D r x) r
        rw [hD_apply r (hu hru)]
        by_cases hzero : x.val = 0
        · rw [hzero,Real.log_zero,zero_mul]
          apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds (hu hru)] with z hz
          exact Real.zero_rpow (ne_of_gt hz)
        · have hx : 0 < x.val := lt_of_le_of_ne (v x).coe_nonneg (Ne.symm hzero)
          simpa only [id_eq,one_mul,mul_comm] using HasDerivAt.const_rpow hx (hasDerivAt_id r)
      · exact (L.continuous.comp_continuousOn hDc).intervalIntegrable
    calc
      (∫ r in t..s, G r) = K (∫ r in t..s, D r) := K.intervalIntegral_comp_comm hint
      _ = CFC.rpow a s - CFC.rpow a t := by rw [hDE,map_sub,← hE s hs,← hE t ht]
  have hCalc := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := G) (a := t))
    (hG.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hG.continuousAt (isOpen_Ioi.mem_nhds ht))
  rw [← hG_t]
  apply (hCalc.const_add (CFC.rpow a t)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [hInt s hs]
  abel



/-- The same exact operator derivative for a positive strongly continuous
semigroup, viewed through the real extension of its time parameter. -/
theorem positiveSemigroup_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (h0 : S 0 = 1)
    (hS : ∀ s t, S (s + t) = S s * S t) (hP : ∀ t, 0 ≤ S t)
    (hStrong : ∀ v, Continuous (fun t => S t v)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => S s.toNNReal) (cfc (fun z : ℝ => Real.log z * z ^ t) (S 1)) t := by
  apply (positiveOperator_rpow_hasDerivAt (S 1) (hP 1) ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [positiveSemigroup_eq_fixedTime_rpow S h0 hS hP hStrong (Real.toNNReal_pos.mpr hs),
    Real.coe_toNNReal _ hs.le]


end InterlacingDiffusions.Analysis
