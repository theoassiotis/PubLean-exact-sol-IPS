import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IntrinsicKilledBesselLawClosureConsumer
import VandermondeAnalyticContourConsumer

open ExactSolIPS MeasureTheory Set
open scoped NNReal

namespace IPSComparator
universe u

theorem theorem1_3 :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : LevelTransitions I C N) (x : Fin N → ℝ), Direction.up.chamber I x →
  ∀ (P : Process Ω N), IsReflected .up I C x P →
  ∀ (t : ℝ≥0), 0 < t → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ), (∀ j, z j ∈ I.carrier) →
  HasFredholmValue I (cutoffKernel .up n z (reflectedKernel p x t))
    (eventProbability .up P t n z) := theorem1_3_intrinsic


theorem theorem1_5 :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : LevelTransitions I C N) (x : Fin N → ℝ), Direction.down.chamber I x →
  ∀ (P : Process Ω N), IsReflected .down I C x P →
  ∀ (t : ℝ≥0), 0 < t → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ), (∀ j, z j ∈ I.carrier) →
  HasFredholmValue I (cutoffKernel .down n z (reflectedKernel p x t))
    (eventProbability .down P t n z) := theorem1_5_intrinsic


theorem theorem1_6 :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N : ℕ}, 0 < N →
  ∀ θ : ℝ, 2 ≤ θ → ∀ (x : Fin N → ℝ), Direction.down.chamber positiveHalfLine x →
  ∀ (P : Process Ω N), IsReflected .down positiveHalfLine (bessel θ) x P →
  ∀ q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)),
  ∀ (t : ℝ≥0), 0 < t →
  (∀ {M : ℕ}, 0 < M → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ),
    (∀ j, z j ∈ positiveHalfLine.carrier) →
    HasFredholmValue positiveHalfLine (cutoffKernel .down n z (besselKernel θ q x t))
      (eventProbability .down P t n z)) ∧
  ∀ (u v : Fin N × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := theorem1_6_intrinsic


theorem theorem1_9_corrected :
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ),
    Direction.up.chamber I x →
  ∀ (P : Process Ω N), IsNoncolliding Q x P →
  ∀ (times : Fin M → ℝ≥0), StrictMono times → (∀ i, 0 < times i) →
  ∀ (pC : DensityExtension p) (γ : Fin M → ℝ → Contour),
    (∀ i, ∀ y ∈ I.carrier, AdmissibleContour x (pC.region (times i) y) (γ i y)) →
  HasDeterminantalCorrelations I P times (fun u v =>
    contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := theorem1_9_proposed_of_intrinsicScalarLaw


theorem reflected_exists :
  ∀ {I : Interval} {C : Coefficients} {n : ℕ}, Standing I C (n+1) →
  ∀ (d : Direction) (x : Fin (n+1) → ℝ), d.chamber I x →
    ∃ (p : LevelTransitions I C (n+1)) (Ω : Type) (mΩ : MeasurableSpace Ω)
      (P : @Process Ω mΩ (n+1)), IsReflected d I C x P ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) := by
  intro I C n h d x hx
  obtain ⟨P, hP, _, hFredholm⟩ := ipsEdge_constructed_isReflected_fredholm_of_standing h d x hx
  exact ⟨ipsEdge_constructedLevelTransitions h, _, _, P, hP, hFredholm⟩


theorem bessel_exists :
  ∀ {θ : ℝ} {n : ℕ}, 2 ≤ θ →
  ∀ (x : Fin (n+1) → ℝ), Direction.down.chamber positiveHalfLine x →
    ∃ (q : KilledBesselTransitions (4 - θ - 2 * ((n+1 : ℕ) : ℝ)))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Process Ω mΩ (n+1)),
      IsReflected .down positiveHalfLine (bessel θ) x P ∧
      ∀ (t : ℝ≥0), 0 < t →
        (∀ {M : ℕ}, 0 < M → ∀ (sel : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
          (∀ j, z j ∈ positiveHalfLine.carrier) →
          HasFredholmValue positiveHalfLine (cutoffKernel .down sel z (besselKernel θ q x t))
            (eventProbability .down P t sel z)) ∧
        ∀ (u v : Fin (n+1) × ℝ), u.2 ∈ positiveHalfLine.carrier →
          v.2 ∈ positiveHalfLine.carrier →
          besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v := by
  intro θ n hθ x hx
  obtain ⟨P, hP, hFormula⟩ := theorem1_6_constructed hθ x hx
  exact ⟨canonicalKilledBesselTransitions _, _, _, P, hP, hFormula⟩


theorem noncolliding_exists :
  ∀ {I : Interval} {C : Coefficients} {n : ℕ}, Standing I C (n+1) →
    ∃ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C (n+1) p)
      (pC : DensityExtension p), ∀ x, Direction.up.chamber I x →
        ∃ S : Set C(ℝ≥0,Fin (n+1) → ℝ), ∃ P : Process S (n+1),
          IsNoncolliding Q x P ∧
          ∀ {M : ℕ}, 0 < M → ∀ times : Fin M → ℝ≥0, StrictMono times → (∀ i, 0 < times i) →
            ∃ γ : Contour,
              (∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ) ∧
              HasDeterminantalCorrelations I P times (fun u v =>
                contourKernel pC x (newtonNumerator x) γ (times u.1) u.2 (times v.1) v.2) := fun h => exists_constructedVandermonde_with_analytic_contour h

#print axioms theorem1_3
#print axioms theorem1_5
#print axioms theorem1_6
#print axioms theorem1_9_corrected
#print axioms reflected_exists
#print axioms bessel_exists
#print axioms noncolliding_exists
end IPSComparator
