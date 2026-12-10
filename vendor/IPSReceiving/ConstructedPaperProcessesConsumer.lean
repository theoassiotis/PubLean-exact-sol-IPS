import ConstructedScalarTransitionsConsumer
import ActualConstructedReflectedConsumer
import CanonicalBesselTheoremConsumer
import ActualVandermondeEntrancePathConsumer
import CanonicalMixedZeroEntranceConsumer

open MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

noncomputable section

namespace ExactSolIPS

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))

/-- The constructed scalar laws at all paper levels, on the continuous-path sample type. -/

def ipsEdge_constructedLevelTransitions (h : Standing I C (n+1)) : LevelTransitions I C (n+1) :=
  let D := ipsEdgeSourceData_of_standing h
  fun i => constructedScalarTransitions h i (constructedRankFamily D i) drivers.2.2.2.2.2
    D.anchor_mem one_pos

theorem ipsEdge_constructedLevelTransitions_coordinateKernel (h : Standing I C (n+1)) :
    let D := ipsEdgeSourceData_of_standing h
    ∀ i (t : ℝ≥0) (x : I.carrier),
      ((ipsEdge_constructedLevelTransitions h) i).coordinateKernel t x.val =
        (D.families i).kernel (D.regular i) (x,t) := by
  intro D i t x
  exact (constructedScalarTransitions_coordinateKernel h i (constructedRankFamily D i)
    drivers.2.2.2.2.2 D.anchor_mem one_pos t x).trans
    (constructedRankFamily_kernel D h i (x,t))

/-- The exact determinant laws and Fredholm formula hold for the actual
constructed reflected process and its own constructed scalar laws. -/
theorem ipsEdge_constructed_isReflected_fredholm_of_standing (h : Standing I C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x) :
    let p := ipsEdge_constructedLevelTransitions h
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected d I C x P ∧
      (∀ (t : ℝ≥0), 0 < t → HasReflectedDeterminantLaw d p x P t) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) := by
  intro p
  obtain ⟨P,hP,_,hDet,hFred⟩ := ipsEdge_constructed_isReflected_determinantLaw_fredholm
    h p (fun i t _ x => ipsEdge_constructedLevelTransitions_coordinateKernel h i t x) d x hx
  exact ⟨P,hP,hDet,hFred⟩

/-- On the constructed descending reflected realization, the two BESQ
formulas require only identification of the supplied absorbed scalar law. -/
theorem theorem1_6_constructed_of_killedCoordinateLaw {θ : ℝ} (hθ : 2 ≤ θ)
    (q : KilledBesselTransitions (4-θ-2*((n+1:ℕ):ℝ)))
    (hKilled : ∀ (t : ℝ≥0), 0 < t → ∀ x : positiveHalfLine.carrier,
      (Measure.map (fun ω => (q.law x.val).path t ω 0) (q.law x.val).law).restrict (Ioi 0) =
        (canonicalKilledBesselKernel (4-θ-2*((n+1:ℕ):ℝ)) t x).restrict (Ioi 0))
    (x : Fin (n+1) → ℝ) (hx : Direction.down.chamber positiveHalfLine x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected .down positiveHalfLine (bessel θ) x P ∧
      ∀ (t : ℝ≥0), 0 < t →
      (∀ {M : ℕ}, 0 < M → ∀ (sel : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        (∀ j, z j ∈ positiveHalfLine.carrier) →
        HasFredholmValue positiveHalfLine (cutoffKernel .down sel z (besselKernel θ q x t))
          (eventProbability .down P t sel z)) ∧
      ∀ (u v : Fin (n+1) × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
        besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  let h := bessel_standing θ hθ (n+1)
  exact theorem1_6_constructed_of_coordinateLaws hθ (ipsEdge_constructedLevelTransitions h)
    (fun i t _ x => ipsEdge_constructedLevelTransitions_coordinateKernel h i t x)
    q hKilled x hx

/-- Both conclusions of Theorem 1.6 for the constructed descending
reflected process and the constructed absorbed BESQ transitions. -/
theorem theorem1_6_constructed {θ : ℝ} (hθ : 2 ≤ θ)
    (x : Fin (n+1) → ℝ) (hx : Direction.down.chamber positiveHalfLine x) :
    let q := canonicalKilledBesselTransitions (4-θ-2*((n+1:ℕ):ℝ))
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected .down positiveHalfLine (bessel θ) x P ∧
      ∀ (t : ℝ≥0), 0 < t →
      (∀ {M : ℕ}, 0 < M → ∀ (sel : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        (∀ j, z j ∈ positiveHalfLine.carrier) →
        HasFredholmValue positiveHalfLine (cutoffKernel .down sel z (besselKernel θ q x t))
          (eventProbability .down P t sel z)) ∧
      ∀ (u v : Fin (n+1) × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
        besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  let δ := 4-θ-2*((n+1:ℕ):ℝ)
  exact theorem1_6_constructed_of_killedCoordinateLaw hθ (canonicalKilledBesselTransitions δ)
    (fun t _ z => canonicalKilledBesselTransitions_coordinateLaw δ t z) x hx

/-- The constructed scalar version supplies the whole weak-start
positive-time Doob path family, with no law-comparison hypothesis. -/
theorem ipsEdge_constructedLevel_positiveTimeDoobPaths {N : ℕ} (h : Standing I C (n+1))
    (i : Fin (n+1)) :
    let p := (ipsEdge_constructedLevelTransitions h) i
    ∃ Q : NoncollidingSemigroup I (C.atLevel (n+1) (i.val+1)) (N+1) p,
      ∀ x, Direction.up.chamber I x → HasContinuousStrictEntrancePaths Q x := by
  intro p
  let D := ipsEdgeSourceData_of_standing h
  let H := constructedRankFamily D i
  exact canonical_actualVandermonde_positiveTimeEntrancePaths h i H drivers.2.2.2.2.2
    D.anchor_mem one_pos p (fun t x z =>
      constructedScalarTransitions_coordinateKernel h i H drivers.2.2.2.2.2 D.anchor_mem one_pos t z)

#print axioms ipsEdge_constructedLevelTransitions
#print axioms ipsEdge_constructed_isReflected_fredholm_of_standing
#print axioms theorem1_6_constructed_of_killedCoordinateLaw
#print axioms theorem1_6_constructed
#print axioms ipsEdge_constructedLevel_positiveTimeDoobPaths

end ExactSolIPS
