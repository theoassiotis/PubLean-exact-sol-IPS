module

public import InterlacingDiffusions.Kernel.KilledConditionalTransition

/-! Conditional compact tests on the physical interior determine the
transition law on a carrier that also admits reflecting-wall starts. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology CompactlySupported

namespace InterlacingDiffusions

/-- Finite ranked measures supported in the physical interior are determined
by ambient compact tests there, even on a larger half-closed carrier. -/
theorem measure_eq_of_rankedCompactTests_supported_interior {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {I : Set ℝ} (hI : IsOpen I)
    {S : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hS : MeasurableSet S)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m)
    (hν : ∀ᵐ z ∂ν, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m)
    (hTest : ∀ f : C_c((Fin m → ℝ), ℝ), tsupport f ⊆ scalarInteriorProduct I m →
      (∫ z, rankedLiveCompactFunction r f z ∂μ) = ∫ z, rankedLiveCompactFunction r f z ∂ν) :
    μ = ν := by
  let e := rankedTerminalPairEquiv r
  let q (z : S) := e.symm z.val
  have hEmb : MeasurableEmbedding q :=
    e.symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hS)
  have hq (z : S) : q z = Sum.elim z.val.1 z.val.2 ∘ r := by
    simpa only [q,e,MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm z.val)).symm
  apply hEmb.map_injective
  apply measure_eq_of_integral_eq_on_compactlySupported_inside_open
    (μ.map q) (ν.map q) (isOpen_scalarInteriorProduct hI m)
    (hEmb.ae_map_iff.mpr (hμ.mono (fun z hz => hq z ▸ hz)))
    (hEmb.ae_map_iff.mpr (hν.mono (fun z hz => hq z ▸ hz)))
  intro f hf
  rw [hEmb.integral_map,hEmb.integral_map]
  simpa only [hq,rankedLiveCompactFunction_apply] using hTest f hf

/-- Conditional compact-test equality gives kernel composition on the
half-closed live carrier. The observed time and kernel outputs are supported
in the physical interior, while the earlier state may lie on its wall. -/
theorem nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests_supported_interior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) {I : Set ℝ} (hI : IsOpen I)
    {S : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hS : MeasurableSet S) (z₀ : S)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u, Measurable (Z u))
    (K : Kernel S S) [IsFiniteKernel K] (s t : ℝ) (A : Set Ω)
    (hLive : ∀ᵐ ω ∂P, (t.toNNReal : WithTop ℝ≥0) < τ ω →
      Z t.toNNReal ω ∈ S ∧
      Sum.elim (Z t.toNNReal ω).1 (Z t.toNNReal ω).2 ∘ r ∈ scalarInteriorProduct I m)
    (hSupport : ∀ x : S, ∀ᵐ z ∂K x, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m)
    (hTest : ∀ f : C_c((Fin m → ℝ), ℝ), tsupport f ⊆ scalarInteriorProduct I m →
      let g := rankedLiveCompactFunction (S := S) r f
      (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P) =
        ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (fun x => ∫ y, g y ∂K x) s ω ∂P) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind K := by
  let μ (u : ℝ) := nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ u
  let hPath (u : ℝ) := liveCarrierPath_measurable hS z₀ Z hZ u
  have (u : ℝ) : IsFiniteMeasure (μ u) := by dsimp [μ,nnrealKilledCarrierMeasure]; infer_instance
  let κ : Kernel Unit S := Kernel.const Unit (μ s)
  let ν := (K ∘ₖ κ) ()
  have he : ν = (μ s).bind K := by simp only [ν,Kernel.comp_apply,κ,Kernel.const_apply]
  have hU : MeasurableSet {z : S | Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m} := by
    apply ((isOpen_scalarInteriorProduct hI m).measurableSet.preimage ?_)
    rw [show (fun z : S => Sum.elim z.val.1 z.val.2 ∘ r) =
      fun z => (rankedTerminalPairEquiv r).symm z.val from by
      funext z
      simpa only [MeasurableEquiv.apply_symm_apply] using
        rankedTerminalPairEquiv_regroup r ((rankedTerminalPairEquiv r).symm z.val)]
    exact (rankedTerminalPairEquiv r).symm.measurable.comp measurable_subtype_coe
  have hμ : ∀ᵐ z ∂μ t, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m := by
    unfold μ nnrealKilledCarrierMeasure
    apply (ae_map_iff (hPath t).aemeasurable hU).2
    filter_upwards [ae_mono (Measure.restrict_le_self.trans Measure.restrict_le_self) hLive,
      ae_restrict_mem (hτ t.toNNReal)] with ω hw ht
    rw [liveCarrierPath_coe_of_mem z₀ Z t ω (hw ht).1]
    exact (hw ht).2
  have hν : ∀ᵐ z ∂ν, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m :=
    Kernel.ae_comp_of_ae_ae hU (ae_of_all _ hSupport)
  rw [← he]
  apply measure_eq_of_rankedCompactTests_supported_interior r hI hS (μ t) ν hμ hν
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
