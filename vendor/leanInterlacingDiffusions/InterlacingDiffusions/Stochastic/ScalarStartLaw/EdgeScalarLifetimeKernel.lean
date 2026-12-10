module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarCompactKernel

/-! The interior lifetime version of the §4 scalar conjugacy. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (F : LifetimeScalarKernelFamily a (fun z => deriv a z + b z) E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The actual lifetime law of the Siegmund dual, integrated against
a continuous weighted test, equals the shifted law with its generator
conjugacy factor. A compact test in the open interval always admits a
bounded weighted test. -/
theorem realStartKernel_integral_edge_conjugacy
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hanchor : anchor ∈ I) (hb : ContDiffOn ℝ 1 b I) {scale c : ℝ}
    (hscale : 0 < scale) (hc : ∀ z ∈ I, deriv b z = c)
    (x : I) {t : ℝ} (ht : 0 < t) (f g : ℝ →ᵇ ℝ)
    (hg : EqOn g (edgeInverseScale a b anchor scale * f) I) :
    (∫ z, g z ∂G.realStartKernel R.dual (x,t.toNNReal)) =
      Real.exp (c * t) * edgeInverseScale a b anchor scale x *
        ∫ z, f z ∂F.realStartKernel R.edgeShift (x,t.toNNReal) := by
  obtain ⟨U⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hnull R.edgeShift hanchor E
  obtain ⟨V⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hnull R.dual hanchor E
  have hStage (n : ℕ) :
      (∫ z, g z ∂V.kernel R.dual n (x,t.toNNReal)) =
        Real.exp (c * t) * edgeInverseScale a b anchor scale x *
          ∫ z, f z ∂U.kernel R.edgeShift n (x,t.toNNReal) := by
    by_cases hx : (x : ℝ) ∈ Ioo (E.lower n) (E.upper n)
    · obtain ⟨A,C,hAl,hCu,hseg⟩ := E.outer_margin R.isOpen R.ordConnected n
      rw [UncappedSpatialStages.kernel, extendStartKernel_apply_of_mem measurableSet_Ioo _ _ hx,
        UncappedSpatialStages.kernel, extendStartKernel_apply_of_mem measurableSet_Ioo _ _ hx]
      exact (U n).kernel_integral_edge_conjugacy (V n) R (E.inside n) hb hAl hCu hseg hanchor hscale
        (fun z hz => hc z (E.inside n hz)) ⟨x,hx⟩ ht f g (hg.mono (E.inside n))
    · rw [V.kernel_eq_zero_of_notMem R.dual n _ hx,
        U.kernel_eq_zero_of_notMem R.edgeShift n _ hx, integral_zero_measure,
        integral_zero_measure, mul_zero]
  exact tendsto_nhds_unique
    ((G.integral_uncappedKernel_tendsto R.dual V (x,t.toNNReal) g).congr hStage)
    ((F.integral_uncappedKernel_tendsto R.edgeShift U (x,t.toNNReal) f).const_mul _)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
