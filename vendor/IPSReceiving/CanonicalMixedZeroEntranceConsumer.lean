import CanonicalMixedEntranceConsumer
import ExactSolIPS.MixedEntranceMoments

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal Topology ProbabilityTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace CanonicalMixedEntrance

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The actual Vandermonde continuation has a weakly continuous
entrance at every weak interior row, together with the exact real finite-grid
correlation kernel (89). This says nothing about a path-space SDE realization. -/
theorem canonical_noncollidingGridCorrelations_zeroEntrance {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    (hN : 0 < N) :
    ∃ Q : NoncollidingSemigroup I (C.atLevel L (i.val + 1)) N p,
      (∀ (t : ℝ≥0), 0 < t → ∀ x, ExactSolIPS.strictChamber I x →
        Q.transition t x = canonicalStrictAmbientKernel h i H hNull hc hk t x) ∧
      (∀ x (hx : Direction.up.chamber I x),
        Tendsto (fun t : ℝ≥0 => Q.transitionProbability t x hx)
          (𝓝 0) (𝓝 (diracProba x))) ∧
      ∀ x, Direction.up.chamber I x → ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0),
        StrictMono times → (∀ a, 0 < times a) →
        ∃ F, HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F ∧
          HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) x (m+1))
            (fun u v => (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ)) := by
  obtain ⟨Q,hQ,hGrid⟩ := canonical_noncollidingGridCorrelations h i H hNull hc hk p hLaw hN
  refine ⟨Q,hQ,?_,hGrid⟩
  intro x hx
  have hInput := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  have hL1 := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull hc hk hLaw
  exact Q.tendsto_zero_probability hL1 hInput.2.1 hN hInput.1 x hx

#print axioms canonical_noncollidingGridCorrelations_zeroEntrance

end CanonicalMixedEntrance
