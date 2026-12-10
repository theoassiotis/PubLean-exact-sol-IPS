module

public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Conditional tests on an earlier event determine the exact finite
killed transition measure on the live carrier. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology CompactlySupported

namespace InterlacingDiffusions

theorem integral_nnrealKilledCarrierMeasure_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {S : Set E} (P : Measure Ω) (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (t : ℝ)
    (hτ : MeasurableSet {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω})
    (hZ : Measurable (liveCarrierPath z₀ Z t)) (f : S → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂nnrealKilledCarrierMeasure P z₀ Z τ t) =
      ∫ ω, nnrealKilledCarrierTest z₀ Z τ f t ω ∂P := by
  rw [nnrealKilledCarrierMeasure,integral_map hZ.aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator hτ]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    by_cases h : (t.toNNReal : WithTop ℝ≥0) < τ ω
    · simp only [nnrealKilledCarrierTest,ite_eq_left h,Set.indicator_of_mem (show ω ∈ {u | (t.toNNReal : WithTop ℝ≥0) < τ u} from h)]
    · simp only [nnrealKilledCarrierTest,ite_eq_right h,Set.indicator_of_notMem (show ω ∉ {u | (t.toNNReal : WithTop ℝ≥0) < τ u} from h)]

/-- Once the conditional compact-test identity has been proved, it gives
equality of the two finite measures on the full live carrier. -/
theorem nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) {I : Set ℝ} (hI : IsOpen I)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    (z₀ : interlacingLiveSet weak I I)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u, Measurable (Z u))
    (K : Kernel (interlacingLiveSet weak I I) (interlacingLiveSet weak I I)) [IsFiniteKernel K]
    (s t : ℝ) (A : Set Ω)
    (hTest : ∀ f : C_c((Fin m → ℝ), ℝ), tsupport f ⊆ scalarInteriorProduct I m →
      let g := rankedLiveCompactFunction (S := interlacingLiveSet weak I I) r f
      (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P) =
        ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (fun x => ∫ y, g y ∂K x) s ω ∂P) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind K := by
  let S := interlacingLiveSet weak I I
  let μ (u : ℝ) := nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ u
  let hm := interlacingLiveSet_measurableSet hw hI.isLocallyClosed hI.isLocallyClosed
  let hPath (u : ℝ) := liveCarrierPath_measurable hm z₀ Z hZ u
  have (u : ℝ) : IsFiniteMeasure (μ u) := by dsimp [μ,nnrealKilledCarrierMeasure]; infer_instance
  let κ : Kernel Unit S := Kernel.const Unit (μ s)
  let ν := (K ∘ₖ κ) ()
  have he : ν = (μ s).bind K := by simp only [ν,Kernel.comp_apply,κ,Kernel.const_apply]
  rw [←he]
  apply measure_eq_of_rankedLiveCompactTests r hI hw (μ t) ν
  intro f hf
  let g := rankedLiveCompactFunction (S := S) r f
  let Kg (x : S) := ∫ y, g y ∂K x
  have hKg : Measurable Kg := g.continuous.stronglyMeasurable.integral_kernel.measurable
  calc
    (∫ z, g z ∂μ t) = ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P :=
      integral_nnrealKilledCarrierMeasure_eq (P.restrict A) z₀ Z τ t (hτ _) (hPath _) g g.continuous.measurable
    _ = ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ Kg s ω ∂P := hTest f hf
    _ = ∫ z, Kg z ∂μ s :=
      (integral_nnrealKilledCarrierMeasure_eq (P.restrict A) z₀ Z τ s (hτ _) (hPath _) Kg hKg).symm
    _ = ∫ z, g z ∂ν := by
      have h := Kernel.integral_comp (κ := κ) (η := K) (a := ()) (g.integrable (μ := ν))
      simpa only [κ,Kernel.const_apply,ν,Kg] using h.symm

end InterlacingDiffusions
