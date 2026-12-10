import CanonicalMixedEntranceConsumer
import ExactSolIPS.CharacteristicMomentSpan

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped BigOperators NNReal Topology ProbabilityTheory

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

/-- The actual strict Vandermonde semigroup has an invertible
finite characteristic-product moment family at all sufficiently small fixed
times. This is the finite transition-law input to zero-time attachment. -/
theorem canonical_eventually_invertible_characteristicMoment_family {N : ℕ}
    (h : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val + 1)).a
      (C.atLevel L (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val + 1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val + 1)) h.1) (x,t))
    (hN : 0 < N) (nodes : Fin (N+1) → ℝ) (hNodes : Function.Injective nodes) :
    ∃ Q : NoncollidingSemigroup I (C.atLevel L (i.val + 1)) N p,
      (∀ (t : ℝ≥0), 0 < t → ∀ x, ExactSolIPS.strictChamber I x →
        Q.transition t x = canonicalStrictAmbientKernel h i H hNull hc hk t x) ∧
      ∃ A : ℝ → Matrix (Fin (N+1)) (Fin (N+1)) ℝ,
        Continuous A ∧ A 0 = Matrix.vandermonde nodes ∧
        (∀ᶠ t : ℝ in 𝓝 0, (A t).det ≠ 0) ∧
        ∀ (t : ℝ≥0) (x : Fin N → ℝ), ExactSolIPS.strictChamber I x → ∀ a : Fin (N+1),
          Integrable (fun y => ∏ j : Fin N, (nodes a-y j)) (Q.transition t x) ∧
            (∫ y, (∏ j : Fin N, (nodes a-y j)) ∂Q.transition t x) =
              ∑ k : Fin (N+1), A t a k * particleRootCoordinates x k := by
  obtain ⟨Q,hQ⟩ := canonical_noncollidingSemigroup h i H hNull hc hk p hLaw hN
  refine ⟨Q,hQ,?_⟩
  have hInput := canonicalScalar_newtonInputs_of_coordinateLaw (N := N) h i p H hNull hc hk hLaw
  exact Q.exists_eventually_invertible_characteristicMoment_family hInput.2.1 hInput.1 nodes hNodes

#print axioms canonical_eventually_invertible_characteristicMoment_family

end CanonicalMixedEntrance
