import ConstructedPaperProcessesConsumer
open ExactSolIPS Set MeasureTheory
open scoped NNReal

example {n : ℕ} {θ : ℝ} (hθ : 2 ≤ θ)
    (x : Fin (n+1) → ℝ) (hx : Direction.down.chamber positiveHalfLine x) :
    let q := canonicalKilledBesselTransitions (4-θ-2*((n+1:ℕ):ℝ))
    ∃ P : Process (InterlacingDiffusions.Stochastic.ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected .down positiveHalfLine (bessel θ) x P ∧
      ∀ (t : ℝ≥0), 0 < t →
      (∀ {M : ℕ}, 0 < M → ∀ (sel : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        (∀ j, z j ∈ positiveHalfLine.carrier) →
        HasFredholmValue positiveHalfLine (cutoffKernel .down sel z (besselKernel θ q x t))
          (eventProbability .down P t sel z)) ∧
      ∀ (u v : Fin (n+1) × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
        besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v :=
  theorem1_6_constructed hθ x hx
#print axioms ExactSolIPS.theorem1_6_constructed
#print axioms canonicalKilledBesselTransitions
