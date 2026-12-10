import ActualEdgeAdjacentConsumer
import ActualEdgeLawConsumer
import CanonicalScalarDerivativeConsumer
import ReflectedFullFactorialConsumer
import ExactSolIPS.ScalarDerivativeDomination

open Set MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

private def transport_lifetimeFamily
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {s : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion s c}
    {a a' b b' : ℝ → ℝ} (ha : a = a') (hb : b = b')
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind) :
    LifetimeScalarKernelFamily a' b' E hB F hBa hind := ha ▸ hb ▸ H

private theorem transport_lifetimeKernel_apply
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {s : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion s c}
    {a a' b b' : ℝ → ℝ} (ha : a = a') (hb : b = b')
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn a b s) (R' : ScalarDiffusionRegularOn a' b' s)
    (z : s × ℝ≥0) :
    (transport_lifetimeFamily ha hb H).kernel R' z = H.kernel R z := by
  subst a' b'
  rfl

section Reflected

variable {I : Interval} {C : Coefficients} {n : ℕ}

/-- Construct the scalar and dual families at the common anchor supplied by
Definition 1.1, on the actual Brownian basis. -/
def ipsEdgeSourceData_of_standing (h : Standing I C (n+1)) :
    ActualEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.carrier (Classical.choose h.2) :=
  constructedEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.isOpen_carrier
    (scalarRegularOfPositive I C h.1).ordConnected (Classical.choose_spec h.2).1
    (by rw [ipsEdgeDiffusion_eq]; exact h.1)

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "edgeFiltration" => constructedBrownianDriverFiltration (Fin (n+1))

set_option maxHeartbeats 1000000 in
/-- The composed Section 4 result for the actual constructed paths. The
receiving scalar coordinate-law comparison identifies the density used in
the reflected determinant and in the Karlin–McGregor derivative bounds. -/
theorem ipsEdge_constructed_reflectedFredholm
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (hLaw : let D := ipsEdgeSourceData_of_standing h
      ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
        (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t, d.chamber I (P.path t ω)) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) := by
  let D := ipsEdgeSourceData_of_standing h
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) (Classical.choose h.2) e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  let H (i : Fin (n+1)) : LifetimeScalarKernelFamily C.a (C.atLevel (n+1) (i.val+1)).b
      D.exhaustion (drivers.1 0) edgeFiltration (drivers.2.1 0) (drivers.2.2.1 0) :=
    transport_lifetimeFamily (ipsEdgeDiffusion_eq C) (ipsEdgeDrift_eq C n i) (D.families i)
  have hComparison (i : Fin (n+1)) (t : ℝ≥0) (ht : 0 < t) (z : I.carrier) :
      (p i).coordinateKernel t z.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) := by
    refine (hLaw i t ht z).trans ?_
    exact (transport_lifetimeKernel_apply (ipsEdgeDiffusion_eq C) (ipsEdgeDrift_eq C n i)
      (D.families i) (D.regular i) _ (z,t)).symm
  have hAdjacent := actualEdge_reflectedAdjacentKernelIdentity_of_coordinateLaw h p H
    drivers.2.2.2.2.2 D.anchor_mem hComparison
  have hL1 (i : Fin (n+1)) : ScalarStartDerivativeLocalL1 (p i) :=
    canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i (p i) (H i)
      drivers.2.2.2.2.2 D.anchor_mem one_pos (hComparison i)
  have hDensity (i : Fin (n+1)) : PolynomialDensityAgreement I
      (C.atLevel (n+1) (i.val+1)) (p i) :=
    (canonicalScalar_newtonInputs_of_coordinateLaw (N := 1) h i (p i) (H i)
      drivers.2.2.2.2.2 D.anchor_mem one_pos (hComparison i)).2.1
  have hExchange (i : Fin (n+1)) : PolynomialDensityDerivativeExchange I
      (C.atLevel (n+1) (i.val+1)) (p i) :=
    polynomialDensityDerivativeExchange_of_localDomination (p i) (hDensity i)
      (hL1 i).polynomialDensityLocalDomination
  obtain ⟨hBounds,hLocal⟩ := reflectedInputs_of_scalarStartDerivativeLocalL1 p hL1
  obtain ⟨P,hPaths,hFixed⟩ := ipsEdge_constructed_determinantLaw D h.1 hSigma p hLaw d x hx
  refine ⟨P,hPaths,fun t ht M k z => ?_⟩
  exact reflectedFredholm_of_transition_and_scalarInputs (Nat.succ_pos n) p (fun i _ => hDensity i)
    hExchange hAdjacent hBounds hLocal x hx.1 P t ht d (hFixed t ht) k z

end Reflected

#print axioms ipsEdge_constructed_reflectedFredholm
