module

public import InterlacingDiffusions.Kernel.EntranceHistoryPosterior
public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability

/-! Survival of a chart through the restart can be used as an event in
the literal positive joint history, even when latent observations use a
fallback value off the physical carrier. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- At a fixed positive restart, punctured chart survival is measurable
with respect to the raw continuous path's evaluations in `(0,s]`. -/
theorem measurableSet_puncturedChartSurvival_history
    {E H : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (read : C(H,E)) {V : Set E} (hV : IsOpen V) (s : PositiveTime) :
    MeasurableSet[MeasurableSpace.comap
      (fun (p : C(PositiveTime,H)) (r : Ioc (0 : ℝ≥0) s.val) => p ⟨r.val,r.property.1⟩)
      inferInstance] (puncturedChartSurvival read V s) := by
  let hist (p : C(PositiveTime,H)) (r : Ioc (0 : ℝ≥0) s.val) := p ⟨r.val,r.property.1⟩
  let stop : C(PositiveTime,PositiveTime) :=
    ⟨fun t => ⟨min t.val s.val,lt_min t.property s.property⟩,
      (continuous_subtype_val.min continuous_const).subtype_mk _⟩
  let clamp (p : C(PositiveTime,H)) := p.comp stop
  have hClamp : Measurable[MeasurableSpace.comap hist inferInstance] clamp := by
    apply (@ContinuousMap.measurable_iff_eval PositiveTime H _ _ _ _ _ _ _ _ _
      (MeasurableSpace.comap hist inferInstance) clamp).mpr
    intro t
    let r : Ioc (0 : ℝ≥0) s.val := ⟨(stop t).val,(stop t).property,min_le_right _ _⟩
    exact (measurable_pi_apply r).comp (@comap_measurable _ _ inferInstance hist)
  have hSurv : MeasurableSet (puncturedChartSurvival read V s) :=
    measurableSet_puncturedChartSurvival read hV |>.preimage (measurable_const.prodMk measurable_id)
  have hEq : clamp ⁻¹' puncturedChartSurvival read V s = puncturedChartSurvival read V s := by
    ext p
    change (∀ t : PositiveTime, t.val ≤ s.val → read (p (stop t)) ∈ V) ↔
      (∀ t : PositiveTime, t.val ≤ s.val → read (p t) ∈ V)
    have hStop (t : PositiveTime) (ht : t.val ≤ s.val) : stop t = t :=
      Subtype.ext (min_eq_left ht)
    exact ⟨fun h t ht => by simpa only [hStop t ht] using h t ht,
      fun h t ht => by simpa only [hStop t ht] using h t ht⟩
  change MeasurableSet[MeasurableSpace.comap hist inferInstance] (puncturedChartSurvival read V s)
  rw [← hEq]
  exact hSurv.preimage hClamp

/-- An actual chart-survival event has a representative in the typed
positive joint history as soon as the physical positions are recovered
simultaneously on the positive prefix. -/
theorem exists_entranceHistory_event_ae_eq_puncturedChartSurvival
    {Ω A E H : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure Ω) (Z : ℝ≥0 → Ω → A) (F : Ω → C(PositiveTime,H))
    (decode : A → H) (hDecode : Measurable decode)
    (read : C(H,E)) {V : Set E} (hV : IsOpen V) (s : PositiveTime)
    (hRead : ∀ᵐ ω ∂μ, ∀ r : PositiveTime, r.val ≤ s.val → decode (Z r.val ω) = F ω r) :
    ∃ C : Set Ω, MeasurableSet[entranceHistorySpace Z s.val] C ∧
      C =ᵐ[μ] F ⁻¹' puncturedChartSurvival read V s := by
  let raw (p : C(PositiveTime,H)) (r : Ioc (0 : ℝ≥0) s.val) := p ⟨r.val,r.property.1⟩
  let typed (ω : Ω) (r : Ioc (0 : ℝ≥0) s.val) := Z r.val ω
  let decodeAll (p : Ioc (0 : ℝ≥0) s.val → A) (r : Ioc (0 : ℝ≥0) s.val) := decode (p r)
  have hDecodeAll : Measurable decodeAll := Measurable.of_eval fun r => hDecode.comp (measurable_pi_apply r)
  obtain ⟨D,hD,hDEq⟩ := measurableSet_puncturedChartSurvival_history read hV s
  change raw ⁻¹' D = puncturedChartSurvival read V s at hDEq
  let C := typed ⁻¹' (decodeAll ⁻¹' D)
  refine ⟨C,?_,?_⟩
  · rw [entranceHistorySpace_eq_comap]
    exact ⟨decodeAll ⁻¹' D,hD.preimage hDecodeAll,rfl⟩
  · filter_upwards [hRead] with ω hω
    have hEq : decodeAll (typed ω) = raw (F ω) :=
      funext fun r => hω ⟨r.val,r.property.1⟩ r.property.2
    change (decodeAll (typed ω) ∈ D) = (F ω ∈ puncturedChartSurvival read V s)
    rw [hEq,← hDEq]
    rfl

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
