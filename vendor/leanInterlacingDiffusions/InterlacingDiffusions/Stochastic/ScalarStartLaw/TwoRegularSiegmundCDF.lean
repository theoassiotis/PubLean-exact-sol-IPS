module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedKernel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Indicator

/-! At strictly positive times the actual primal CDF is continuous at both
regular reflecting starts. The dual upper-tail traces omit the lower absorbing
atom and include the upper absorbing atom. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u)

omit hlu in
/-- The actual physical reflected CDF, including a reflecting initial endpoint. -/
def reflectedRealCDF (t : ℝ≥0) (x : Icc l u) (y : ℝ) : ℝ :=
  (P.map ((F.reflected x).path t)).real (Iic y)

omit hlu in
/-- The actual absorbed dual law, with both endpoint atoms retained. -/
def absorbedPhysicalLaw (t : ℝ≥0) (y : Ioo l u) : Measure ℝ :=
  P.map ((F.absorbed y).path t)

theorem reflectedRealCDF_eq_timeLaw (t : ℝ≥0) (x : Icc l u) (y : ℝ) :
    F.reflectedRealCDF t x y = ((F.reflectedTimeLaw hlu t x).map Subtype.val).real (Iic y) := by
  rw [F.map_reflectedTimeLaw_coe hlu]
  rfl

include hlu in
private theorem reflected_atom_zero {t : ℝ≥0} (ht : 0 < t) (x : Icc l u) (y : ℝ) :
    (P.map ((F.reflected x).path t)) {y} = 0 :=
  (F.reflected x).fixedTime_singleton_zero E.regular (mem_univ _)
    (by linarith) hlu (by linarith)
    (subset_univ _) ht y

variable (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))

include hlu hNull hb in
/-- The primal CDF is continuous in the start on the closed physical interval. -/
theorem continuous_reflectedRealCDF {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    Continuous (fun x : Icc l u => F.reflectedRealCDF t x y) := by
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  have hPath := F.reflectedPath_tendstoInMeasure_of_start hlu hNull Lb hb xs x hx t
  have hLaw := hPath.tendstoInDistribution fun j =>
    ((((F.reflected (xs j)).path_adapted t).mono (ℱ.le t)).measurable).aemeasurable
  have hFrontier := measure_mono_null (frontier_Iic_subset y) (F.reflected_atom_zero hlu ht x y)
  have hCDF := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hLaw.tendsto hFrontier
  exact (ENNReal.tendsto_toReal (measure_ne_top (P.map ((F.reflected x).path t)) (Iic y))).comp hCDF

include hlu hNull hb in
/-- The actual primal cumulative is jointly continuous in positive time,
closed-interval start, and terminal threshold. -/
theorem continuous_reflectedRealCDF_joint :
    Continuous (fun q : Ioi (0 : ℝ≥0) × Icc l u × ℝ =>
      F.reflectedRealCDF q.1.val q.2.1 q.2.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro qs q hq
  let t := q.1.val
  let x := q.2.1
  let y := q.2.2
  let ts (n : ℕ) := (qs n).1.val
  let xs (n : ℕ) := (qs n).2.1
  let ys (n : ℕ) := (qs n).2.2
  have ht : Tendsto ts atTop (𝓝 t) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto q).comp hq
  have hx : Tendsto xs atTop (𝓝 x) := (continuous_snd.fst.tendsto q).comp hq
  have hy : Tendsto ys atTop (𝓝 y) := (continuous_snd.snd.tendsto q).comp hq
  let T := t+1
  have htT : t < T := lt_add_of_pos_right _ (by norm_num)
  have hGap := F.reflectedPath_gap_tendstoInMeasure_of_start hlu hNull Lb hb xs x hx ts T
  let Z := (F.reflected x).path
  have hZc : ∀ᵐ ω ∂P, Continuous (fun s => Z s ω) :=
    ((F.reflected x).path_regular E.regular (mem_univ _) (by linarith) hlu (by linarith)
      (subset_univ _)).mono fun _ h => h.1
  have hZm : Measurable (Z t) := (((F.reflected x).path_adapted t).mono (ℱ.le t)).measurable
  have hNo : ∀ᵐ ω ∂P, Z t ω ≠ y := by
    have h0 := F.reflected_atom_zero hlu q.1.property x y
    rw [Measure.map_apply hZm (measurableSet_singleton _)] at h0
    have he : {ω | ¬ Z t ω ≠ y} = Z t ⁻¹' {y} := by
      ext ω
      simp
    rw [ae_iff,he]
    exact h0
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,hAe⟩ := (hGap.comp hns).exists_seq_tendsto_ae'
  refine ⟨ms,?_⟩
  let j (n : ℕ) := ns (ms n)
  have hj : Tendsto j atTop atTop := hns.comp hms
  let C (n : ℕ) := (F.reflected (xs (j n))).path (ts (j n)) ⁻¹' Iic (ys (j n))
  let C₀ := Z t ⁻¹' Iic y
  have hCm' (n : ℕ) : Measurable ((F.reflected (xs (j n))).path (ts (j n))) :=
    (((F.reflected (xs (j n))).path_adapted (ts (j n))).mono (ℱ.le (ts (j n)))).measurable
  have hCm (n : ℕ) : MeasurableSet (C n) := hCm' n measurableSet_Iic
  have hIndicators : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ C i ↔ ω ∈ C₀ := by
    filter_upwards [hAe,hZc,hNo] with ω hG hCont hω
    have hGap' : Tendsto (fun n => (F.reflected (xs (j n))).path (ts (j n)) ω -
        Z (ts (j n)) ω) atTop (𝓝 0) := by
      apply hG.congr'
      filter_upwards [(ht.comp hj).eventually (Iio_mem_nhds htT)] with n hn
      change (F.reflected (xs (j n))).path (min (ts (j n)) T) ω -
          Z (min (ts (j n)) T) ω = _
      change ts (j n) < T at hn
      rw [min_eq_left hn.le]
    have hY := (hCont.tendsto t).comp (ht.comp hj)
    have hXi : Tendsto (fun n => (F.reflected (xs (j n))).path (ts (j n)) ω)
        atTop (𝓝 (Z t ω)) := by
      simpa only [sub_add_cancel,zero_add,Function.comp_def] using hGap'.add hY
    have hDiff := hXi.sub (hy.comp hj)
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · filter_upwards [hDiff.eventually (gt_mem_nhds (sub_neg.mpr hlt))] with i hi
      exact iff_of_true (sub_nonpos.mp hi.le) hlt.le
    · filter_upwards [hDiff.eventually (lt_mem_nhds (sub_pos.mpr hgt))] with i hi
      exact iff_of_false (not_le.mpr (sub_pos.mp hi)) (not_le.mpr hgt)
  have hLim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (hZm measurableSet_Iic : MeasurableSet C₀) hCm hIndicators
  have hLimReal := (ENNReal.tendsto_toReal (measure_ne_top P C₀)).comp hLim
  change Tendsto (fun i => F.reflectedRealCDF (ts (j i)) (xs (j i)) (ys (j i))) atTop
    (𝓝 (F.reflectedRealCDF t x y))
  have hEnd : F.reflectedRealCDF t x y = P.real C₀ := by
    exact congrArg ENNReal.toReal (Measure.map_apply hZm measurableSet_Iic)
  rw [hEnd]
  simpa only [Function.comp_def,reflectedRealCDF,Measure.real_def,
    Measure.map_apply (hCm' _) measurableSet_Iic,C]
    using hLimReal

omit hlu in
private theorem absorbed_path_measurable (t : ℝ≥0) (y : Ioo l u) :
    Measurable ((F.absorbed y).path t) :=
  (((F.absorbed y).path_adapted t).mono (ℱ.le t)).measurable

include hlu in
private theorem lower_approach :
    ∃ xs : ℕ → Ioo l u,
      Tendsto (fun n => (xs n : ℝ)) atTop (𝓝 l) := by
  let s (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs₀ (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs₁ (n : ℕ) : s n ≤ 1 := by
    dsimp [s]
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)+1), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlen : 0 < (u-l)/2 := by linarith
  refine ⟨fun n => ⟨l + (u-l)/2*s n, ?_, ?_⟩, ?_⟩
  · linarith [mul_pos hlen (hs₀ n)]
  · linarith [mul_le_mul_of_nonneg_left (hs₁ n) hlen.le]
  simpa only [mul_zero,add_zero] using (hs.const_mul ((u-l)/2)).const_add l

include hlu in
private theorem upper_approach :
    ∃ xs : ℕ → Ioo l u,
      Tendsto (fun n => (xs n : ℝ)) atTop (𝓝 u) := by
  obtain ⟨xs,hxs⟩ := lower_approach hlu
  refine ⟨fun n => ⟨u + (l-xs n), ?_, ?_⟩, ?_⟩
  · linarith [(xs n).property.2]
  · linarith [(xs n).property.1]
  simpa only [sub_self,add_zero] using (hxs.const_sub l).const_add u

omit hlu in
private theorem absorbed_tails_lower_limit {xs : ℕ → Ioo l u}
    (hxs : Tendsto (fun n => (xs n : ℝ)) atTop (𝓝 l))
    (t : ℝ≥0) (y : Ioo l u) :
    Tendsto (fun n => (F.absorbedPhysicalLaw t y).real (Ici (xs n : ℝ))) atTop
      (𝓝 ((F.absorbedPhysicalLaw t y).real (Ioi l))) := by
  let Z := (F.absorbed y).path t
  have hZ := F.absorbed_path_measurable t y
  have hM (n : ℕ) : MeasurableSet (Z ⁻¹' Ici (xs n : ℝ)) := hZ measurableSet_Ici
  have hLim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P hM
    (A := Z ⁻¹' Ioi l) (fun ω => by
      by_cases hω : l < Z ω
      · filter_upwards [hxs.eventually (gt_mem_nhds hω)] with n hn
        exact iff_of_true hn.le hω
      · exact Eventually.of_forall fun n => iff_of_false
          (fun hn => hω ((xs n).property.1.trans_le hn)) hω)
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top P (Z ⁻¹' Ioi l))).comp hLim
  simpa only [absorbedPhysicalLaw,Measure.real_def,Function.comp_def,Z,
    Measure.map_apply hZ measurableSet_Ici,Measure.map_apply hZ measurableSet_Ioi] using hReal

omit hlu in
private theorem absorbed_tails_upper_limit {xs : ℕ → Ioo l u}
    (hxs : Tendsto (fun n => (xs n : ℝ)) atTop (𝓝 u))
    (t : ℝ≥0) (y : Ioo l u) :
    Tendsto (fun n => (F.absorbedPhysicalLaw t y).real (Ici (xs n : ℝ))) atTop
      (𝓝 ((F.absorbedPhysicalLaw t y).real (Ici u))) := by
  let Z := (F.absorbed y).path t
  have hZ := F.absorbed_path_measurable t y
  have hM (n : ℕ) : MeasurableSet (Z ⁻¹' Ici (xs n : ℝ)) := hZ measurableSet_Ici
  have hLim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P hM
    (A := Z ⁻¹' Ici u) (fun ω => by
      by_cases hω : u ≤ Z ω
      · exact Eventually.of_forall fun n => iff_of_true ((xs n).property.2.le.trans hω) hω
      · filter_upwards [hxs.eventually (lt_mem_nhds (lt_of_not_ge hω))] with n hn
        exact iff_of_false (not_le.mpr hn) hω)
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top P (Z ⁻¹' Ici u))).comp hLim
  simpa only [absorbedPhysicalLaw,Measure.real_def,Function.comp_def,Z,Measure.map_apply hZ measurableSet_Ici] using hReal

include hlu hNull hb in
/-- The left regular reflecting start corresponds to the strict dual upper tail.
In particular, the dual atom at the lower endpoint is omitted. -/
theorem reflectedRealCDF_lower {t : ℝ≥0} (ht : 0 < t) (y : Ioo l u) :
    F.reflectedRealCDF t ⟨l,le_rfl,hlu.le⟩ y.val =
      (F.absorbedPhysicalLaw t y).real (Ioi l) := by
  obtain ⟨xs,hxs⟩ := lower_approach hlu
  let zs (n : ℕ) : Icc l u := ⟨(xs n).val,Ioo_subset_Icc_self (xs n).property⟩
  have hz : Tendsto zs atTop (𝓝 (⟨l,le_rfl,hlu.le⟩ : Icc l u)) :=
    tendsto_subtype_rng.mpr hxs
  have hF := ((F.continuous_reflectedRealCDF hlu hNull Lb hb ht y.val).tendsto _).comp hz
  have hD := F.absorbed_tails_lower_limit hxs t y
  apply tendsto_nhds_unique hF
  exact hD.congr (fun n => (F.cdf (xs n) y t).symm)

include hlu hNull hb in
/-- The right regular reflecting start corresponds to the closed dual upper tail.
In particular, the dual atom at the upper endpoint is retained. -/
theorem reflectedRealCDF_upper {t : ℝ≥0} (ht : 0 < t) (y : Ioo l u) :
    F.reflectedRealCDF t ⟨u,hlu.le,le_rfl⟩ y.val =
      (F.absorbedPhysicalLaw t y).real {u} := by
  obtain ⟨xs,hxs⟩ := upper_approach hlu
  let zs (n : ℕ) : Icc l u := ⟨(xs n).val,Ioo_subset_Icc_self (xs n).property⟩
  have hz : Tendsto zs atTop (𝓝 (⟨u,hlu.le,le_rfl⟩ : Icc l u)) :=
    tendsto_subtype_rng.mpr hxs
  have hF := ((F.continuous_reflectedRealCDF hlu hNull Lb hb ht y.val).tendsto _).comp hz
  have hD := F.absorbed_tails_upper_limit hxs t y
  have he : (F.absorbedPhysicalLaw t y) (Ici u) = (F.absorbedPhysicalLaw t y) {u} := by
    rw [absorbedPhysicalLaw, Measure.map_apply (F.absorbed_path_measurable t y) measurableSet_Ici,
      Measure.map_apply (F.absorbed_path_measurable t y) (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [(F.absorbed y).path_mem_compact E.regular.dual y.property.1 y.property.2
      (subset_univ _)] with ω hω
    change (u ≤ (F.absorbed y).path t ω) = ((F.absorbed y).path t ω = u)
    exact propext ⟨fun h => le_antisymm (hω t).2 h, fun h => h.ge⟩
  have heR : (F.absorbedPhysicalLaw t y).real (Ici u) =
      (F.absorbedPhysicalLaw t y).real {u} := congrArg ENNReal.toReal he
  rw [heR] at hD
  apply tendsto_nhds_unique hF
  exact hD.congr (fun n => (F.cdf (xs n) y t).symm)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
