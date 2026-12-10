module

public import InterlacingDiffusions.Stochastic.OneWallEndpointTrace

/-! The actual physical EReal law of the one-wall path, frozen at the
opposite lifetime. Its compact laws converge and its positive-time atoms
are confined to the physical opposite endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {ξ : Ω → ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)

/-- Reflect at the fixed physical wall and stay at the opposite physical
end after its actual finite lifetime. -/
def absorbedPath (t : ℝ≥0) (ω : Ω) : EReal :=
  if (t : WithTop ℝ≥0) < F.lifetime ω then (F.path t ω : EReal) else E.oppositeEndpoint

theorem absorbedPath_jointlyMeasurable : Measurable (fun p : ℝ≥0 × Ω => F.absorbedPath p.1 p.2) := by
  unfold absorbedPath
  apply Measurable.ite
  · exact measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst)
      (F.lifetime_isStoppingTime.measurable'.comp measurable_snd)
  · exact continuous_coe_real_ereal.measurable.comp F.path_joint_measurable
  · exact measurable_const

theorem absorbedPath_zero (ω : Ω) : F.absorbedPath 0 ω = (ξ ω : EReal) := by
  have h0 : ((0 : ℝ≥0) : WithTop ℝ≥0) < F.lifetime ω := by
    simpa only [WithTop.coe_zero] using F.lifetime_pos ω
  rw [absorbedPath,ite_eq_left h0,F.path_initial]

def absorbedLaw (t : ℝ≥0) : Measure EReal := Measure.map (F.absorbedPath t) P

theorem absorbedLaw_singleton_of_mem (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {t : ℝ≥0} (ht : 0 < t)
    {y : ℝ} (hy : y ∈ insert wall I) : F.absorbedLaw t {(y : EReal)} = 0 := by
  have hPath : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  have hU : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have hB := F.fixedTime_singleton_zero_before_lifetime_of_bcPlus R D ht y
  rw [Measure.map_apply hU (measurableSet_singleton _),
    Measure.restrict_apply (hU (measurableSet_singleton _))] at hB
  have hSets : (F.absorbedPath t) ⁻¹' {(y : EReal)} = (F.path t) ⁻¹' {y} ∩
      {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
    ext ω
    change (F.absorbedPath t ω = (y : EReal)) ↔
      F.path t ω = y ∧ (t : WithTop ℝ≥0) < F.lifetime ω
    by_cases h : (t : WithTop ℝ≥0) < F.lifetime ω
    · rw [absorbedPath,ite_eq_left h,EReal.coe_eq_coe_iff,and_iff_left h]
    · rw [absorbedPath,ite_eq_right h]
      simp only [h,and_false,iff_false]
      exact (E.coe_ne_oppositeEndpoint_of_mem hy).symm
  rw [absorbedLaw,Measure.map_apply hPath (measurableSet_singleton _),hSets,hB]

/-- The actual closed compact observation stays at its artificial cutoff
after that chart's capped clock. -/
def compactAbsorbedObservation (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (F.compact n).path ω (min t (F.clock n ω))

theorem compactAbsorbedObservation_measurable (n : ℕ) (t : ℝ≥0) :
    Measurable (F.compactAbsorbedObservation n t) := by
  have hκ : Measurable (F.clock n) := by
    simpa only [WithTop.untopD_coe] using (F.clock_isStoppingTime n).measurable'.untopD (0 : ℝ≥0)
  have hPair : Measurable (fun ω => (min t (F.clock n ω),ω)) :=
    (measurable_const.min hκ).prodMk measurable_id
  have hC : StronglyMeasurable (fun p : ℝ≥0 × Ω => (F.compact n).path p.2 p.1) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => ((F.compact n).path ω).continuous)
      (fun t => (((F.compact n).adapted t).mono (ℱ.le t)))
  exact hC.measurable.comp hPair

/-- The actual one-wall compact law converges at every deterministic time
to the physical absorbed path, retaining an atom at the opposite end
whenever the true lifetime has already elapsed. -/
theorem compactAbsorbedObservation_tendsto (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (F.compactAbsorbedObservation n t ω : EReal)) atTop
      (𝓝 (F.absorbedPath t ω)) := by
  filter_upwards [F.finite_lifetime_tendsto_oppositeEndpoint R D,F.clock_tendsto_finite_lifetime,
    F.clock_strict_lt_lifetime,F.path_push_prefix,F.consistency_event]
    with ω hTrace hClock hStrict hPrefix hCons
  by_cases hLive : (t : WithTop ℝ≥0) < F.lifetime ω
  · obtain ⟨j,hj⟩ := (F.clock_lt_lifetime_coverage ω t).mp hLive
    rw [absorbedPath,ite_eq_left hLive]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    have ht : t ≤ F.clock n ω := hj.le.trans (hCons j n hn).1
    rw [compactAbsorbedObservation,min_eq_left ht,(hPrefix n t ht).1]
  · have hle := le_of_not_gt hLive
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hle)
    have hLt : L ≤ t := WithTop.coe_le_coe.mp (hL ▸ hle)
    rw [absorbedPath,ite_eq_right hLive]
    apply ((hTrace L hL.symm).comp (hClock L hL.symm)).congr
    intro n
    have ht : F.clock n ω ≤ t := (WithTop.coe_lt_coe.mp (hL ▸ hStrict n)).le.trans hLt
    dsimp only [Function.comp_apply]
    rw [compactAbsorbedObservation,min_eq_right ht,(hPrefix n _ le_rfl).1]

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
