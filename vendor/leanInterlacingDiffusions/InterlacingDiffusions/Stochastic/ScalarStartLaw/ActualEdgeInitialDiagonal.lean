module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.StrictInitialLifetimeDiagonal

/-! The diagonal product in the edge determinant has the actual initial
approximate identity for arbitrary scalar rank coefficients. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}

set_option maxHeartbeats 1000000 in
/-- Jointly varying interior starts and elapsed times tend to the true
initial test value for the diagonal product of the actual scalar
determinant entries. The limit is on any terminal neighborhood of the
starting chamber point. -/
theorem tendsto_actualEdgeRankDensity_diagonal_of_tendsto {n : ℕ}
    (b : Fin (n+1) → ℝ → ℝ)
    (families : ∀ i, LifetimeScalarKernelFamily a (b i) E hB ℱ hBa hind)
    (regular : ∀ i, ScalarDiffusionRegularOn a (b i) I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
    {T : Type*} {L : Filter T} {τ : T → ℝ≥0} (hτ : Tendsto τ L (𝓝 0))
    (hp : ∀ᶠ t in L, 0 < τ t) (x : Fin (n+1) → I) (ξ : T → Fin (n+1) → I)
    (hξ : ∀ i, Tendsto (fun t => ξ t i) L (𝓝 (x i)))
    (W : Set (Fin (n+1) → ℝ)) (hW : MeasurableSet W)
    (hWx : W ∈ 𝓝 (fun i => (x i).val))
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f)
    (hfx : ContinuousAt f (fun i => (x i).val)) {C : ℝ} (hC : 0 ≤ C)
    (hfB : ∀ z, |f z| ≤ C) :
    Tendsto (fun t => ∫ z in W, f z * ∏ i, actualLifetimeRegularDensity (families i)
      (regular i) hNull hanchor hscale (τ t) (ξ t i).val (z i)
      ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) L
      (𝓝 (f (fun i => (x i).val))) := by
  let μ (t : T) (i : Fin (n+1)) : Measure ℝ := (families i).kernel (regular i) (ξ t i,τ t)
  let d (t : T) (i : Fin (n+1)) : ℝ → ℝ :=
    actualLifetimeRegularDensity (families i) (regular i) hNull hanchor hscale (τ t) (ξ t i).val
  have hMass (t : T) (i : Fin (n+1)) : μ t i univ ≤ 1 :=
    (families i).kernel_mass_le_one (regular i) (ξ t i,τ t)
  have hBall (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun t => (μ t i).real (Metric.ball (x i).val δ)) L (𝓝 1) :=
    lifetime_kernel_real_ball_tendsto_one_of_tendsto (families i) (regular i) (hξ i) hτ hδ
  have hDensity : ∀ᶠ t in L, ∀ i, μ t i = volume.withDensity (fun z => ENNReal.ofReal (d t i z)) := by
    filter_upwards [hp] with t ht
    intro i
    simpa only [μ,d] using ((actualLifetimeRegularDensity_properties (families i) (regular i)
      hNull hanchor hscale ht).1 (ξ t i)).2
  have hM : ∀ᶠ t in L, ∀ i, Measurable (d t i) := by
    filter_upwards [hp] with t ht
    intro i
    simpa only [d,Function.comp_def] using (actualLifetimeRegularDensity_measurable
      (families i) (regular i) hNull hanchor hscale).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ => ((ξ t i,⟨τ t,ht⟩),z)))
  have hN : ∀ᶠ t in L, ∀ i z, 0 ≤ d t i z := by
    filter_upwards [hp] with t ht
    intro i z
    simpa only [d] using (actualLifetimeRegularDensity_properties (families i)
      (regular i) hNull hanchor hscale ht).2.1 (ξ t i) z
  exact tendsto_diagonal_density_integral_of_subprobability μ d (fun i => (x i).val)
      hMass hBall hDensity hM hN W hW hWx f hf hfx hC hfB

end InterlacingDiffusions.Stochastic.ScalarStartLaw
