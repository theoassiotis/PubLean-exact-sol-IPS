module

public import InterlacingDiffusions.Stochastic.PositiveTimeChartSurvivalTransfer

/-! Joint measurability of a chart restricted to an actual continuous
positive-time path, for integrating its killed observables in time. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

private theorem measurableSet_elapsed_chartSurvival
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {V : Set E} (hV : IsOpen V) :
    MeasurableSet {q : ℝ≥0 × C(ℝ≥0,E) | ∀ t ≤ q.1, q.2 t ∈ V} := by
  let W (q : ℝ≥0 × C(ℝ≥0,E)) : C(ℝ≥0,E) :=
    q.2.comp ⟨fun t => min t q.1,continuous_id.min continuous_const⟩
  have hW : Measurable W := ContinuousMap.measurable_iff_eval.mpr fun t => by
    change Measurable (fun q : ℝ≥0 × C(ℝ≥0,E) => q.2 (min t q.1))
    exact (continuous_eval.comp (continuous_snd.prodMk (continuous_const.min continuous_fst))).measurable
  let A : ℕ → Set C(ℝ≥0,E) := fun n => openPathSurvival V (fun t p => p t) (n : ℝ≥0)
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_openPathSurvival hV _ _ (fun t _ => ContinuousMap.measurable_eval t)
      (fun p => p.continuous)
  have he : {q : ℝ≥0 × C(ℝ≥0,E) | ∀ t ≤ q.1, q.2 t ∈ V} = W ⁻¹' (⋂ n, A n) := by
    ext q
    change (∀ t ≤ q.1, q.2 t ∈ V) ↔ W q ∈ ⋂ n, A n
    rw [mem_iInter]
    constructor
    · intro h n t _
      exact h (min t q.1) (min_le_right _ _)
    · intro h t ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      have hv := h n t hn
      change q.2 (min t q.1) ∈ V at hv
      rwa [min_eq_left ht] at hv
  rw [he]
  exact (MeasurableSet.iInter hA).preimage hW

/-- The continuous positive-time evaluation is jointly Borel. -/
theorem measurable_positiveTime_eval {E : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun q : PositiveTime × C(PositiveTime,E) => q.2 q.1) :=
  (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).measurable

/-- Survival of an open chart over the full punctured prefix is jointly
measurable in the positive observation time and continuous path. -/
theorem measurableSet_puncturedChartSurvival
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (read : C(H,E)) {V : Set E} (hV : IsOpen V) :
    MeasurableSet {q : PositiveTime × C(PositiveTime,H) | q.2 ∈ puncturedChartSurvival read V q.1} := by
  let a (n : ℕ) : PositiveTime := ⟨((n : ℝ≥0)+1)⁻¹,inv_pos.mpr (by positivity)⟩
  have hSmall (t : PositiveTime) : ∃ n, (a n).val ≤ t.val := by
    obtain ⟨n,hn⟩ := exists_nat_gt t.val⁻¹
    refine ⟨n,?_⟩
    have hp : 0 < (n : ℝ≥0)+1 := by positivity
    have ht : t.val⁻¹ < (n : ℝ≥0)+1 := hn.trans_le le_self_add
    exact (by simpa only [inv_inv] using (inv_lt_inv₀ hp (inv_pos.mpr t.property)).2 ht :
      (a n).val < t.val).le
  let F (n : ℕ) (q : PositiveTime × C(PositiveTime,H)) : ℝ≥0 × C(ℝ≥0,E) :=
    (q.1.val-(a n).val,read.comp (restrict (a n) q.2))
  have hF (n : ℕ) : Measurable (F n) :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).measurable).prodMk
      ((read.continuous_postcomp (X := ℝ≥0)).measurable.comp ((measurable_restrict _).comp measurable_snd))
  let B (n : ℕ) : Set (PositiveTime × C(PositiveTime,H)) := {q | q.1.val < (a n).val}
  let D : Set (ℝ≥0 × C(ℝ≥0,E)) := {q | ∀ t ≤ q.1, q.2 t ∈ V}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (continuous_subtype_val.comp continuous_fst).measurable measurableSet_Iio
  have hD : MeasurableSet D := measurableSet_elapsed_chartSurvival hV
  have he : {q : PositiveTime × C(PositiveTime,H) | q.2 ∈ puncturedChartSurvival read V q.1} =
      ⋂ n, B n ∪ F n ⁻¹' D := by
    ext q
    change q.2 ∈ puncturedChartSurvival read V q.1 ↔ q ∈ ⋂ n, B n ∪ F n ⁻¹' D
    rw [mem_iInter]
    constructor
    · intro h n
      by_cases hn : q.1.val < (a n).val
      · exact Or.inl hn
      · right
        intro t ht
        have ht' : (a n).val+t ≤ q.1.val := by
          have ht₁ : t ≤ q.1.val - (a n).val := ht
          simpa only [add_comm] using (le_tsub_iff_right (le_of_not_gt hn)).mp ht₁
        exact h ⟨(a n).val+t,(a n).property.trans_le (show (a n).val ≤ (a n).val+t from le_self_add)⟩ ht'
    · intro h t ht
      obtain ⟨n,hn⟩ := hSmall t
      have hD₀ : F n q ∈ D := (h n).resolve_left (not_lt_of_ge (hn.trans ht))
      have ht' : t.val-(a n).val ≤ (F n q).1 := tsub_le_tsub_right ht _
      have hArg : (⟨(a n).val+(t.val-(a n).val),(a n).property.trans_le
          (show (a n).val ≤ (a n).val+(t.val-(a n).val) from le_self_add)⟩ :
          PositiveTime) = t := Subtype.ext (add_tsub_cancel_of_le hn)
      have hV₀ := hD₀ (t.val-(a n).val) ht'
      change read (q.2 ⟨(a n).val+(t.val-(a n).val),_⟩) ∈ V at hV₀
      rwa [hArg] at hV₀
  rw [he]
  exact MeasurableSet.iInter fun n => (hB n).union (hD.preimage (hF n))

/-- Read positive real time on the path. At time zero and negative times
the arbitrary reference value is one, outside the survival mask. -/
def positiveTimeOfReal (t : ℝ) : PositiveTime :=
  if h : 0 < t then ⟨t.toNNReal,Real.toNNReal_pos.mpr h⟩ else ⟨1,zero_lt_one⟩

@[simp] theorem positiveTimeOfReal_of_pos {t : ℝ} (ht : 0 < t) :
    positiveTimeOfReal t = ⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩ := by
  simp only [positiveTimeOfReal,dite_eq_left ht]

theorem measurable_positiveTimeOfReal : Measurable positiveTimeOfReal := by
  have he : (Subtype.val ∘ positiveTimeOfReal) =
      (Ioi (0 : ℝ)).piecewise Real.toNNReal (fun _ => 1) := by
    funext t
    by_cases ht : 0 < t
    · simp only [positiveTimeOfReal_of_pos ht,Function.comp_apply,Set.piecewise,mem_Ioi,ite_eq_left ht]
    · simp only [positiveTimeOfReal,dite_eq_right ht,Function.comp_apply,Set.piecewise,mem_Ioi,ite_eq_right ht]
  have hM : Measurable (Subtype.val ∘ positiveTimeOfReal) := by
    rw [he]
    exact continuous_real_toNNReal.measurable.piecewise measurableSet_Ioi measurable_const
  exact hM.subtype_mk

/-- The real-time survival event is empty outside positive times. -/
def puncturedChartSurvivalReal {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    (read : C(H,E)) (V : Set E) (t : ℝ) : Set C(PositiveTime,H) :=
  {p | 0 < t ∧ p ∈ puncturedChartSurvival read V (positiveTimeOfReal t)}

theorem measurableSet_puncturedChartSurvivalReal
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (read : C(H,E)) {V : Set E} (hV : IsOpen V) :
    MeasurableSet {q : ℝ × C(PositiveTime,H) | q.2 ∈ puncturedChartSurvivalReal read V q.1} := by
  exact (measurableSet_Ioi.preimage measurable_fst).inter
    ((measurableSet_puncturedChartSurvival read hV).preimage
      ((measurable_positiveTimeOfReal.comp measurable_fst).prodMk measurable_snd))

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
