module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairDisintegrationSDER
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw

/-! Preserve the physical fixed-wall and moving-wall SDER supports
simultaneously under initial disintegration. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

set_option maxHeartbeats 1100000 in
/-- Disintegrating by the initial upper row preserves the original Itô
equation and individual contact supports at the regular wall. -/
theorem HasCanonicalOneWallReflectedSDER.ae_initial_disintegration
    {ι κ A : Type*} [Fintype ι] [Fintype κ] [LT κ]
    [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure μ]
    {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι κ}
    {isLower : Bool} {wall : ℝ}
    (h : HasCanonicalOneWallReflectedSDER μ a b I w isLower wall)
    (read : ReflectedPathValues ι κ → A) (hRead : Measurable read)
    (C : Kernel A C(ℝ≥0,ReflectedPathValues ι κ)) [IsMarkovKernel C]
    (hC : HasCondDistrib id (fun f => read (f 0)) C μ)
    (hIndependent : ∀ i, IndepFun (fun f => (canonicalReflectedDriver i).comp f)
      (fun f => read (f 0)) μ) :
    ∀ᵐ x ∂μ.map (fun f => read (f 0)), HasCanonicalOneWallReflectedSDER (C x) a b I w isLower wall := by
  let Path := C(ℝ≥0,ReflectedPathValues ι κ)
  let ν := μ.map (fun f : Path => read (f 0))
  have hLabel : Measurable (fun f : Path => read (f 0)) := hRead.comp (ContinuousMap.measurable_eval 0)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  have hMix : μ = C ∘ₘ ν := measure_eq_comp_of_condDistrib_id μ _ C hC
  have lift {p : Path → Prop} (hp : ∀ᵐ f ∂μ, p f) : ∀ᵐ x ∂ν, ∀ᵐ f ∂C x, p f :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  apply ae_all_iff.mpr
  intro i
  obtain ⟨hD,hInd,hKa,hKc,hXI,hEq,hL,hU⟩ := h i
  let p : C(ReflectedPathValues ι κ,ℝ) := canonicalReflectedDriver i
  let X (t : ℝ≥0) (f : Path) := (f t).1.1 i
  let K (t : ℝ≥0) (f : Path) := interiorCoefficient (insert wall I) (fun r => Real.sqrt (2*a r)) (X t f)
  let D (t : ℝ≥0) (f : Path) := p (f t)
  let eqn (t : ℝ≥0) (f : Path) := X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
    ((f t).2.1 i - (f t).2.2.1 i)
  have hDrv := canonical_driver_of_initial_disintegration μ read hRead C hC p hD hInd
    (hIndependent i)
  have hI := continuousLocalIto_eq_ae_of_initialMixture ν C hMix hD canonicalFiltration
    (canonicalFiltration_adapted p) hInd K hKa hKc eqn hEq
  filter_upwards [hDrv,hI,lift hKc,lift hXI,lift hL,lift hU] with x hB hI hK hXi hLeft hRight
  exact ⟨hB.1,hB.2,hKa,hK,hXi,hI hB.1 hB.2 hK,hLeft,hRight⟩

set_option maxHeartbeats 1100000 in
/-- Disintegrating by the initial upper row preserves the original Itô
equation and individual contact supports at both regular walls. -/
theorem HasCanonicalTwoRegularReflectedSDER.ae_initial_disintegration
    {ι κ A : Type*} [Fintype ι] [Fintype κ] [LT κ]
    [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure μ]
    {a b : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι κ}
    (h : HasCanonicalTwoRegularReflectedSDER μ a b l u w)
    (read : ReflectedPathValues ι κ → A) (hRead : Measurable read)
    (C : Kernel A C(ℝ≥0,ReflectedPathValues ι κ)) [IsMarkovKernel C]
    (hC : HasCondDistrib id (fun f => read (f 0)) C μ)
    (hIndependent : ∀ i, IndepFun (fun f => (canonicalReflectedDriver i).comp f)
      (fun f => read (f 0)) μ) :
    ∀ᵐ x ∂μ.map (fun f => read (f 0)), HasCanonicalTwoRegularReflectedSDER (C x) a b l u w := by
  let Path := C(ℝ≥0,ReflectedPathValues ι κ)
  let ν := μ.map (fun f : Path => read (f 0))
  have hLabel : Measurable (fun f : Path => read (f 0)) := hRead.comp (ContinuousMap.measurable_eval 0)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  have hMix : μ = C ∘ₘ ν := measure_eq_comp_of_condDistrib_id μ _ C hC
  have lift {p : Path → Prop} (hp : ∀ᵐ f ∂μ, p f) : ∀ᵐ x ∂ν, ∀ᵐ f ∂C x, p f :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  apply ae_all_iff.mpr
  intro i
  obtain ⟨hD,hInd,hKa,hKc,hXI,hEq,hL,hU⟩ := h i
  let p : C(ReflectedPathValues ι κ,ℝ) := canonicalReflectedDriver i
  let X (t : ℝ≥0) (f : Path) := (f t).1.1 i
  let K (t : ℝ≥0) (f : Path) := interiorCoefficient (Icc l u) (fun r => Real.sqrt (2*a r)) (X t f)
  let D (t : ℝ≥0) (f : Path) := p (f t)
  let eqn (t : ℝ≥0) (f : Path) := X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
    ((f t).2.1 i - (f t).2.2.1 i)
  have hDrv := canonical_driver_of_initial_disintegration μ read hRead C hC p hD hInd
    (hIndependent i)
  have hI := continuousLocalIto_eq_ae_of_initialMixture ν C hMix hD canonicalFiltration
    (canonicalFiltration_adapted p) hInd K hKa hKc eqn hEq
  filter_upwards [hDrv,hI,lift hKc,lift hXI,lift hL,lift hU] with x hB hI hK hXi hLeft hRight
  exact ⟨hB.1,hB.2,hKa,hK,hXi,hI hB.1 hB.2 hK,hLeft,hRight⟩

end InterlacingDiffusions.Stochastic
