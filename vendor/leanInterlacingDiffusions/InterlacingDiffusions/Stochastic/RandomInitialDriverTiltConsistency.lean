module

public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob

/-! Consistency and earlier-event transition laws under the literal
finite-horizon random-start Doob measures. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
  (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
  (ℱ : Filtration ℝ≥0 mΩ)
  (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
  (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
  (K : ℝ≥0 → Kernel S S)
  (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
  (η : ℝ≥0 → ℝ≥0∞)
  (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
  (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
  (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))

include hτ hAdapt hh hPosFin hTransition in
/-- Reweighting by the random inverse initial eigenfunction preserves the
killed earlier-event transition and changes only the denominator convention. -/
private theorem randomInitialDoob_earlier_weight_data :
    let P₀ := P.withDensity (fun ω => h z₀ / h (liveCarrierPath z₀ Z 0 ω))
    (∀ u, nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η u =
        nnrealKilledDoobMeasure P₀ z₀ Z τ h η u) ∧
    ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P₀.restrict A) z₀ Z τ s).bind (K (t-s)) := by
  intro P₀
  have hZ (u : ℝ≥0) : Measurable (liveCarrierPath z₀ Z u) :=
    (hAdapt u).mono (ℱ.le u) le_rfl
  refine ⟨fun u => nnrealKilledRandomInitialDoobMeasure_eq_earlier_weight P z₀ Z τ
    h hh hPosFin η u (hτ u) (hZ 0) (hZ u), ?_⟩
  intro s t hst A hA
  have hg : Measurable[ℱ s] (fun ω => h z₀ / h (liveCarrierPath z₀ Z 0 ω)) :=
    measurable_const.div <| hh.comp ((hAdapt 0).mono (ℱ.mono (show (0 : ℝ≥0) ≤ s from bot_le)) le_rfl)
  exact nnrealKilledCarrierMeasure_eq_bind_under_earlier_weight P z₀ Z τ s t ℱ hτ hZ
    (K (t-s)) (hTransition s t hst) _ hg A hA

include hτ hAdapt hh hPosFin hη hηAdd heigen hTransition in
/-- Increasing the horizon preserves the random-start Doob probabilities
of all events in the original earlier filtration. -/
theorem nnrealKilledRandomInitialDoobMeasure_consistent
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η t A =
      nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η s A := by
  obtain ⟨hWeight, hStep⟩ := randomInitialDoob_earlier_weight_data P z₀ Z τ ℱ
    hτ hAdapt K h hh hPosFin η hTransition
  rw [hWeight t, hWeight s]
  exact nnrealKilledDoobMeasure_consistent _ z₀ Z τ ℱ hτ
    (fun u => (hAdapt u).mono (ℱ.le u) le_rfl) K h hh η hη hηAdd heigen hStep s t hst A hA

include hτ hAdapt hh hPosFin hη hηAdd heigen hTransition in
/-- The random initial law is retained at every finite Doob horizon. -/
theorem nnrealKilledRandomInitialDoobMeasure_initial_map
    (hη₀ : η 0 = 1) (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) (T : ℝ≥0) :
    (nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T).map (liveCarrierPath z₀ Z 0) =
      P.map (liveCarrierPath z₀ Z 0) := by
  have hZ₀' : Measurable[ℱ 0] (liveCarrierPath z₀ Z 0) := by
    simpa only [NNReal.coe_zero] using hAdapt 0
  have hZ₀ := hZ₀'.mono (ℱ.le 0) le_rfl
  ext A hA
  rw [Measure.map_apply hZ₀ hA, Measure.map_apply hZ₀ hA]
  rw [nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hτ hAdapt K h hh
    hPosFin η hη hηAdd heigen hTransition 0 T bot_le _ (hZ₀' hA)]
  rw [nnrealKilledRandomInitialDoobMeasure_zero P z₀ Z τ h hPosFin η hη₀ hAlive]

include hτ hAdapt hh hPosFin hη hηAdd heigen hTransition in
/-- The transformed kernel transports joint observations between arbitrary
times up to the chosen finite horizon, against all original earlier events. -/
theorem nnrealKilledRandomInitialDoobMeasure_conditional_transition
    [∀ d, IsSFiniteKernel (K d)] (hK₀ : K 0 = Kernel.id) (hη₀ : η 0 = 1)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Q := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T
    (Q.restrict A).map (liveCarrierPath z₀ Z t) =
      hTransform (K (t-s)) (η (t-s)) h ∘ₘ (Q.restrict A).map (liveCarrierPath z₀ Z s) := by
  obtain ⟨hWeight, hStep⟩ := randomInitialDoob_earlier_weight_data P z₀ Z τ ℱ
    hτ hAdapt K h hh hPosFin η hTransition
  simp only
  rw [hWeight T]
  exact nnrealKilledDoobMeasure_conditional_transition _ z₀ Z τ ℱ hτ hAdapt K hK₀
    h hh hPosFin η hη₀ hη hηAdd heigen hStep hst htT A hA

include hτ hAdapt hh hPosFin hη hηAdd heigen hTransition in
/-- The finite-horizon process stopped at the horizon has the corresponding
stopped transition, even when the earlier event is later than the horizon. -/
theorem nnrealKilledRandomInitialDoobMeasure_stopped_transition
    [∀ d, IsSFiniteKernel (K d)] (hK₀ : K 0 = Kernel.id) (hη₀ : η 0 = 1)
    {s t T : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Q := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T
    let d := min t T - min s T
    (Q.restrict A).map (liveCarrierPath z₀ Z (min t T : ℝ≥0)) =
      hTransform (K d) (η d) h ∘ₘ (Q.restrict A).map (liveCarrierPath z₀ Z (min s T : ℝ≥0)) := by
  intro Q d
  by_cases hsT : s ≤ T
  · have hs : s ≤ min t T := le_min hst hsT
    simpa only [Q, d, min_eq_left hsT] using
      nnrealKilledRandomInitialDoobMeasure_conditional_transition P z₀ Z τ ℱ hτ hAdapt K h hh
        hPosFin η hη hηAdd heigen hTransition hK₀ hη₀ hs (min_le_right t T) A hA
  · have hTs := le_of_not_ge hsT
    simp only [min_eq_right hTs, min_eq_right (hTs.trans hst), d, tsub_self,
      hK₀, hη₀, hTransform_id hh hPosFin, Measure.id_comp]

end InterlacingDiffusions
