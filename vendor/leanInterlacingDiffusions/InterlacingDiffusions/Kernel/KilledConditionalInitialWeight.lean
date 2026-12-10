module

public import InterlacingDiffusions.Kernel.KilledConditionalTransition
public import Mathlib.MeasureTheory.Measure.Trim

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- A nonnegative weight measurable in the earlier filtration preserves
the exact killed conditional transition on that filtration. This
allows the inverse initial h-weight for random live starts. -/
theorem nnrealKilledCarrierMeasure_eq_bind_under_earlier_weight
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (s t : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u : ℝ≥0, Measurable (liveCarrierPath z₀ Z u))
    (K : Kernel S S)
    (hOriginal : ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind K)
    (g : Ω → ℝ≥0∞) (hg : Measurable[ℱ s] g) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure ((P.withDensity g).restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure ((P.withDensity g).restrict A) z₀ Z τ s).bind K := by
  let V (u : ℝ≥0) := {ω | (u : WithTop ℝ≥0) < τ ω}
  let ψ (u : ℝ≥0) (f : S → ℝ≥0∞) := (V u).indicator (f ∘ liveCarrierPath z₀ Z u)
  have hψ (u : ℝ≥0) (f : S → ℝ≥0∞) (hf : Measurable f) : Measurable (ψ u f) :=
    (hf.comp (hZ u)).indicator (hτ u)
  have hGate (μ : Measure Ω) (u : ℝ≥0) (f : S → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂nnrealKilledCarrierMeasure μ z₀ Z τ u = ∫⁻ ω, ψ u f ω ∂μ := by
    rw [nnrealKilledCarrierMeasure,Real.toNNReal_coe,lintegral_map hf (hZ u)]
    exact (lintegral_indicator (hτ u) (f ∘ liveCarrierPath z₀ Z u)).symm
  ext B hB
  let f : S → ℝ≥0∞ := B.indicator 1
  let k (z : S) := K z B
  have hf : Measurable f := measurable_const.indicator hB
  have hk : Measurable k := K.measurable_coe hB
  have hEval (μ : Measure Ω) :
      nnrealKilledCarrierMeasure μ z₀ Z τ t B = ∫⁻ ω, ψ t f ω ∂μ := by
    rw [← hGate μ t f hf]
    exact (lintegral_indicator_one hB).symm
  have hEvalK (μ : Measure Ω) :
      ((nnrealKilledCarrierMeasure μ z₀ Z τ s).bind K) B = ∫⁻ ω, ψ s k ω ∂μ := by
    rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    exact hGate μ s k hk
  have hEq :
      (P.withDensity (ψ t f)).trim (ℱ.le s) = (P.withDensity (ψ s k)).trim (ℱ.le s) := by
    apply @Measure.ext Ω (ℱ s)
    intro D hD
    simp only [trim_measurableSet_eq (ℱ.le s) hD]
    rw [withDensity_apply _ (ℱ.le s _ hD),withDensity_apply _ (ℱ.le s _ hD),
      ← hEval,← hEvalK,hOriginal D hD]
  let G := A.indicator g
  have hG : Measurable[ℱ s] G := hg.indicator hA
  have hLift : ∫⁻ ω, G ω ∂P.withDensity (ψ t f) = ∫⁻ ω, G ω ∂P.withDensity (ψ s k) := by
    rw [← lintegral_trim (ℱ.le s) hG,← lintegral_trim (ℱ.le s) hG]
    exact congrArg (fun μ => ∫⁻ ω, G ω ∂μ) hEq
  have he (u : ℝ≥0) (F : S → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ ω, ψ u F ω ∂(P.withDensity g).restrict A =
        ∫⁻ ω, G ω ∂P.withDensity (ψ u F) := by
    rw [restrict_withDensity (ℱ.le s _ hA),
      lintegral_withDensity_eq_lintegral_mul _ (hg.mono (ℱ.le s) le_rfl) (hψ u F hF),
      lintegral_withDensity_eq_lintegral_mul _ (hψ u F hF) (hG.mono (ℱ.le s) le_rfl),
      ← lintegral_indicator (ℱ.le s _ hA)]
    apply lintegral_congr
    intro ω
    by_cases hω : ω ∈ A <;> simp [G,hω,mul_comm]
  rw [hEval,hEvalK,he t f hf,he s k hk]
  exact hLift

end InterlacingDiffusions
