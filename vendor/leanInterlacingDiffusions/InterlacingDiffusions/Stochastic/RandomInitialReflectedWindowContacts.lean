module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingHorizon
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Support

/-! Individual reflected regulator support is a measurable path-window
property. This transports the same contact condition with the canonical
continuous observations and measures. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- A continuous regulator is constant on any closed subinterval with no
contact. This condition is measurable in the continuous observed paths. -/
def RegulatorWindowContact {E : Type*} [TopologicalSpace E] {T : ℝ≥0}
    (push gap : C(E,ℝ)) (z : C(Iic T,E)) : Prop :=
  ∀ s t : Iic T, s ≤ t → MapsTo z (Icc s t) {x | gap x ≠ 0} → push (z s) = push (z t)

theorem isClosed_setOf_regulatorWindowContact {E : Type*} [TopologicalSpace E] (T : ℝ≥0)
    (push gap : C(E,ℝ)) :
    IsClosed {z : C(Iic T,E) | RegulatorWindowContact push gap z} := by
  haveI : CompactSpace (Iic T) := by
    rw [← isCompact_iff_compactSpace]
    simpa only [Icc_bot] using (isCompact_Icc : IsCompact (Icc (⊥ : ℝ≥0) T))
  let noContact (s t : Iic T) := {z : C(Iic T,E) | MapsTo z (Icc s t) {x | gap x ≠ 0}}
  let constant (s t : Iic T) := {z : C(Iic T,E) | push (z s) = push (z t)}
  have hOpen (s t : Iic T) : IsOpen (noContact s t) :=
    ContinuousMap.isOpen_setOfPred_mapsTo isClosed_Icc.isCompact
      ((isClosed_singleton.preimage gap.continuous).isOpen_compl)
  have hClosed (s t : Iic T) : IsClosed (constant s t) :=
    isClosed_eq (push.continuous.comp (continuous_eval_const s))
      (push.continuous.comp (continuous_eval_const t))
  have he : {z : C(Iic T,E) | RegulatorWindowContact push gap z} =
      ⋂ s : Iic T, ⋂ t : Iic T, ⋂ (_ : s ≤ t), (noContact s t)ᶜ ∪ constant s t := by
    classical
    ext z
    simp only [RegulatorWindowContact,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,
      noContact,constant,or_iff_not_imp_left,not_not]
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_iInter fun _ : s ≤ t => (hOpen s t).isClosed_compl.union (hClosed s t)

theorem isClosed_setOf_monotone_window_regulator {E : Type*} [TopologicalSpace E] (T : ℝ≥0)
    (push : C(E,ℝ)) :
    IsClosed {z : C(Iic T,E) | Monotone (fun t : Iic T => push (z t))} := by
  have he : {z : C(Iic T,E) | Monotone (fun t : Iic T => push (z t))} =
      ⋂ s : Iic T, ⋂ t : Iic T, ⋂ (_ : s ≤ t),
        {z : C(Iic T,E) | push (z s) ≤ push (z t)} := by
    ext z
    simp only [Monotone, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_iInter fun _ : s ≤ t => isClosed_le (push.continuous.comp (continuous_eval_const s))
      (push.continuous.comp (continuous_eval_const t))

/-- The Stieltjes support condition implies constancy on any subinterval
without contact. -/
theorem stieltjes_eq_on_interval_of_ae_contact (push : StieltjesFunction ℝ≥0)
    {gap : ℝ≥0 → ℝ} {T s t : ℝ≥0}
    (hContact : ∀ᵐ r ∂push.measure.restrict (Iic T), gap r = 0)
    (hst : s ≤ t) (htT : t ≤ T) (hNoContact : ∀ r ∈ Icc s t, gap r ≠ 0) :
    push s = push t := by
  have hSub : Ioc s t ⊆ Iic T := fun _ hr => hr.2.trans htT
  have he := ae_restrict_of_ae_restrict_of_subset hSub hContact
  have hf : ∀ᵐ r ∂push.measure.restrict (Ioc s t), False := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with r hr hm
    exact hNoContact r ⟨hm.1.le,hm.2⟩ hr
  have hz : (push.measure.restrict (Ioc s t)) univ = 0 := by
    simpa only [not_false_eq_true,Set.ofPred_true] using ae_iff.mp hf
  rw [Measure.restrict_apply_univ,push.measure_Ioc] at hz
  exact le_antisymm (push.mono hst) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz))

/-- For an everywhere continuous increasing push, the interval contact
condition implies actual Stieltjes support on the zero set of the gap. -/
theorem ae_contact_of_stieltjes_eq_on_intervals (push : StieltjesFunction ℝ≥0)
    (hpush : Continuous push) {gap : ℝ≥0 → ℝ} (hgap : Continuous gap)
    (hConst : ∀ s t : ℝ≥0, s ≤ t → (∀ r ∈ Icc s t, gap r ≠ 0) → push s = push t) :
    ∀ᵐ r ∂push.measure, gap r = 0 := by
  have hS : push.measure.support ⊆ {r | gap r = 0} := by
    intro r hr
    by_contra hn
    have hU : {u : ℝ≥0 | gap u ≠ 0} ∈ 𝓝 r :=
      (isClosed_eq hgap continuous_const).isOpen_compl.mem_nhds hn
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    let d : ℝ≥0 := (ε/2).toNNReal
    have hd : (d : ℝ) = ε/2 := Real.coe_toNNReal _ (by positivity)
    let s : ℝ≥0 := r-d
    let t : ℝ≥0 := r+d
    have hs : s ≤ r := tsub_le_self
    have ht : r ≤ t := le_add_of_nonneg_right bot_le
    have hI : Icc s t ⊆ Metric.ball r ε := by
      intro u hu
      rw [Metric.mem_ball,NNReal.dist_eq,abs_lt]
      have hl : r ≤ u+d := tsub_le_iff_right.mp hu.1
      have hu' : (u : ℝ) ≤ (r : ℝ) + d := by exact_mod_cast hu.2
      have hl' : (r : ℝ) ≤ (u : ℝ) + d := by exact_mod_cast hl
      rw [hd] at hl' hu'
      exact ⟨by linarith,by linarith⟩
    have hN : Icc s t ∈ 𝓝 r := by
      apply Filter.mem_of_superset (Metric.ball_mem_nhds r (half_pos hε))
      intro u hu
      rw [Metric.mem_ball,NNReal.dist_eq,abs_lt] at hu
      change r-d ≤ u ∧ u ≤ r+d
      refine ⟨tsub_le_iff_right.mpr ?_,?_⟩
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_add,hd]
        linarith [hu.1]
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_add,hd]
        linarith [hu.2]
    have he := hConst s t (hs.trans ht) (fun u hu => hball (hI hu))
    have hleft := push.mono.continuousWithinAt_Iio_iff_leftLim_eq.mp
      (hpush.continuousAt (x := s)).continuousWithinAt
    have hz : push.measure (Icc s t) = 0 := by
      rw [push.measure_Icc,hleft,he,sub_self,ENNReal.ofReal_zero]
    exact (Measure.notMem_support_iff_exists.mpr ⟨Icc s t,hN,hz⟩) hr
  have hz : push.measure {r | ¬ gap r = 0} = 0 :=
    measure_mono_null (compl_subset_compl.mpr hS) push.measure.measure_compl_support
  exact ae_iff.mpr hz

namespace InterlacingWallIndices

variable {ι κ : Type*} [LT κ] (w : InterlacingWallIndices ι κ) (i : ι)

/-- A missing wall has no contact times. A genuine wall uses the indicated
scalar difference. -/
def lowerContactGap (z : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  match w.lower i with
  | none => 1
  | some k => z.1 i - z.2 k

def upperContactGap (z : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  match w.upper i with
  | none => 1
  | some k => z.2 k - z.1 i

theorem continuous_lowerContactGap : Continuous (w.lowerContactGap i) := by
  unfold lowerContactGap
  cases w.lower i with
  | none => exact continuous_const
  | some k =>
      exact ((continuous_apply i).comp continuous_fst).sub ((continuous_apply k).comp continuous_snd)

theorem continuous_upperContactGap : Continuous (w.upperContactGap i) := by
  unfold upperContactGap
  cases w.upper i with
  | none => exact continuous_const
  | some k =>
      exact ((continuous_apply k).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)

end InterlacingWallIndices

namespace ReflectedCouplingHorizon

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Fintype κ] [LT κ] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ)} {T : ℝ≥0}
  (H : ReflectedCouplingHorizon P hB ℱ hBa hind a b w Z T)

/-- Both literal finite-horizon regulator paths start at zero, increase,
and are constant on every interval disjoint from their contact sets. -/
theorem ae_regulator_geometry (i : ι) :
    ∀ᵐ ω ∂P,
      H.lowerPush 0 ω i = 0 ∧ H.upperPush 0 ω i = 0 ∧
      MonotoneOn (fun t => H.lowerPush t ω i) (Iic T) ∧
      MonotoneOn (fun t => H.upperPush t ω i) (Iic T) ∧
      (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Icc s t, w.lowerContactGap i (Z r ω) ≠ 0) →
        H.lowerPush s ω i = H.lowerPush t ω i) ∧
      (∀ s t, s ≤ t → t ≤ T → (∀ r ∈ Icc s t, w.upperContactGap i (Z r ω) ≠ 0) →
        H.upperPush s ω i = H.upperPush t ω i) := by
  filter_upwards [H.covers,H.genuine_contacts i,
    ae_all_iff.mpr fun j => (H.equation j i).lower_zero,
    ae_all_iff.mpr fun j => (H.equation j i).upper_zero] with ω hCover hContact hL₀ hU₀
  obtain ⟨j,hj,hPath⟩ := hCover
  let l := (H.equation j i).lowerPush ω
  let u := (H.equation j i).upperPush ω
  have hl (t : ℝ≥0) (ht : t ≤ T) : l t = H.lowerPush t ω i := (hPath t ht i).2.1
  have hu (t : ℝ≥0) (ht : t ≤ T) : u t = H.upperPush t ω i := (hPath t ht i).2.2
  refine ⟨(hl 0 bot_le).symm.trans (hL₀ j),(hu 0 bot_le).symm.trans (hU₀ j),?_,?_,?_,?_⟩
  · intro s hs t ht hst
    exact (hl s hs).symm.le.trans ((l.mono hst).trans (hl t ht).le)
  · intro s hs t ht hst
    exact (hu s hs).symm.le.trans ((u.mono hst).trans (hu t ht).le)
  · intro s t hst ht hNo
    have hSupp : ∀ᵐ r ∂l.measure.restrict (Iic (H.cutoff j ω)), w.lowerContactGap i (Z r ω) = 0 :=
      (hContact j).1.mono fun _ ⟨k,hk,hEq⟩ => by simp [InterlacingWallIndices.lowerContactGap,hk,hEq]
    exact (hl s (hst.trans ht)).symm.trans
      ((stieltjes_eq_on_interval_of_ae_contact l hSupp hst (hj t ht) hNo).trans (hl t ht))
  · intro s t hst ht hNo
    have hSupp : ∀ᵐ r ∂u.measure.restrict (Iic (H.cutoff j ω)), w.upperContactGap i (Z r ω) = 0 :=
      (hContact j).2.mono fun _ ⟨k,hk,hEq⟩ => by simp [InterlacingWallIndices.upperContactGap,hk,hEq]
    exact (hu s (hst.trans ht)).symm.trans
      ((stieltjes_eq_on_interval_of_ae_contact u hSupp hst (hj t ht) hNo).trans (hu t ht))

end ReflectedCouplingHorizon
end InterlacingDiffusions.Stochastic
