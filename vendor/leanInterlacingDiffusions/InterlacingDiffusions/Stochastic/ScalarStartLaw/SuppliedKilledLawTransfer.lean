module

public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob

/-! Transfer the exact killed observations and random-start Doob density
between same-basis solutions agreeing strictly before the common death. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

private theorem liveCarrierPath_eq_of_value_eq {Ω E : Type*} {S : Set E} (z₀ : S)
    {Z Z' : ℝ≥0 → Ω → E} {t : ℝ} {ω : Ω} (h : Z t.toNNReal ω = Z' t.toNNReal ω) :
    liveCarrierPath z₀ Z t ω = liveCarrierPath z₀ Z' t ω := by
  by_cases hz : Z t.toNNReal ω ∈ S
  · have hz' := h ▸ hz
    apply Subtype.ext
    rw [liveCarrierPath_coe_of_mem z₀ Z t ω hz,liveCarrierPath_coe_of_mem z₀ Z' t ω hz']
    exact h
  · have hz' : Z' t.toNNReal ω ∉ S := h ▸ hz
    simp only [liveCarrierPath,dite_eq_right hz,dite_eq_right hz']

/-- Agreement on the surviving event transports the killed subprobability
also after restriction to any earlier event on the original basis. -/
theorem nnrealKilledCarrierMeasure_congr_live
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} {P : Measure Ω} (z₀ : S)
    {Z Z' : ℝ≥0 → Ω → E} {τ τ' : Ω → WithTop ℝ≥0}
    (hlife : τ =ᵐ[P] τ')
    (hpath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → Z t ω = Z' t ω)
    (A : Set Ω) (t : ℝ)
    (hAlive : MeasurableSet {ω | (t.toNNReal : WithTop ℝ≥0) < τ' ω}) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z' τ' t := by
  let D := {ω | (t.toNNReal : WithTop ℝ≥0) < τ' ω}
  have hset : {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω} =ᵐ[P.restrict A] D :=
    (ae_restrict_of_ae hlife).mono fun ω h => by
      change ((t.toNNReal : WithTop ℝ≥0) < τ ω) = ((t.toNNReal : WithTop ℝ≥0) < τ' ω)
      rw [h]
  unfold nnrealKilledCarrierMeasure
  rw [Measure.restrict_congr_set hset]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae (ae_restrict_of_ae hpath),
    ae_restrict_mem hAlive] with ω hp hD
  exact liveCarrierPath_eq_of_value_eq z₀ (hp _ hD)

/-- Pointwise live agreement suffices for the random-start likelihood at
every finite horizon. It uses time zero only on the surviving event. -/
theorem nnrealKilledRandomInitialDoobMeasure_congr_live
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} {P : Measure Ω} (z₀ : S)
    {Z Z' : ℝ≥0 → Ω → E} {τ τ' : Ω → WithTop ℝ≥0}
    (hlife : τ =ᵐ[P] τ')
    (hpath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ' ω → Z t ω = Z' t ω)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η t =
      nnrealKilledRandomInitialDoobMeasure P z₀ Z' τ' h η t := by
  unfold nnrealKilledRandomInitialDoobMeasure
  apply withDensity_congr_ae
  filter_upwards [hlife,hpath] with ω hl hp
  by_cases ht : (t : WithTop ℝ≥0) < τ' ω
  · have ht' : (t : WithTop ℝ≥0) < τ ω := hl.symm ▸ ht
    have h0 := hp 0 ((show (0 : WithTop ℝ≥0) ≤ t from bot_le).trans_lt ht)
    have h1 := hp t ht
    rw [indicator_of_mem (show ω ∈ {v | (t : WithTop ℝ≥0) < τ v} from ht'),
      indicator_of_mem (show ω ∈ {v | (t : WithTop ℝ≥0) < τ' v} from ht)]
    have hz0 : liveCarrierPath z₀ Z 0 ω = liveCarrierPath z₀ Z' 0 ω :=
      liveCarrierPath_eq_of_value_eq z₀ (by simpa only [Real.toNNReal_zero] using h0)
    have hzt : liveCarrierPath z₀ Z t ω = liveCarrierPath z₀ Z' t ω :=
      liveCarrierPath_eq_of_value_eq z₀ (by simpa only [Real.toNNReal_coe] using h1)
    rw [hz0,hzt]
  · have ht' : ¬ (t : WithTop ℝ≥0) < τ ω := hl.symm ▸ ht
    rw [indicator_of_notMem (show ω ∉ {v | (t : WithTop ℝ≥0) < τ v} from ht'),
      indicator_of_notMem (show ω ∉ {v | (t : WithTop ℝ≥0) < τ' v} from ht)]

end InterlacingDiffusions
