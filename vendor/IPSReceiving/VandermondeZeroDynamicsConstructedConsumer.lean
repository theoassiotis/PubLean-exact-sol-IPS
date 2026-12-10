import VandermondeZeroDynamicsActualConsumer
import ConstructedVandermondeCorrelationsConsumer

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

namespace ExactSolIPS

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- For the top-level generator in (24) and (25), the constructed scalar
laws give the intrinsic noncolliding SDE and the corrected contour formula
on the same continuous weak-start process. -/
theorem exists_constructedVandermondeNoncollidingAndCorrelations
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C (n+1) p),
      ∀ x, Direction.up.chamber I x →
        ∃ S : Set C(ℝ≥0,Fin (n+1) → ℝ), ∃ P : Process S (n+1),
          IsNoncolliding Q x P ∧ HasVandermondePathAndCorrelations Q x P := by
  let i : Fin (n+1) := Fin.last n
  let D := ipsEdgeSourceData_of_standing h
  let p := (ipsEdge_constructedLevelTransitions h) i
  let H := constructedRankFamily D i
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  have hLaw (t : ℝ≥0) (z : I.carrier) : p.coordinateKernel t z.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) :=
    constructedScalarTransitions_coordinateKernel h i H hNull D.anchor_mem one_pos t z
  have hp (s : ℝ) (_ : 0 < s) (u : ℝ) (_ : u ∈ I.carrier) :
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1)
        hNull D.anchor_mem one_pos s.toNNReal u := Eventually.of_forall fun _ => rfl
  have hL1 := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull
    D.anchor_mem one_pos (fun t _ z => hLaw t z)
  obtain ⟨hDet,hMoment,hCK⟩ := canonicalScalar_newtonInputs_of_coordinateLaw (N := n+1) h i p H hNull
    D.anchor_mem one_pos (fun t _ z => hLaw t z)
  obtain ⟨Q,hQ⟩ := ipsEdge_constructedLevel_positiveTimeDoobPaths (N := n) h i
  have hGoal :
      ∃ (p : ScalarTransitions I (C.atLevel (n+1) (i.val+1)))
        (Q : NoncollidingSemigroup I (C.atLevel (n+1) (i.val+1)) (n+1) p),
        ∀ x, Direction.up.chamber I x →
          ∃ S : Set C(ℝ≥0,Fin (n+1) → ℝ), ∃ P : Process S (n+1),
            IsNoncolliding Q x P ∧ HasVandermondePathAndCorrelations Q x P := by
    refine ⟨p,Q,?_⟩
    intro x hx
    obtain ⟨ν,hν,hLive,hMarg,z₀,M,hMapped,hFDD⟩ :=
      (hQ x hx).attachZero hx hL1 hMoment (Nat.succ_pos n) hDet
    let : IsProbabilityMeasure ν := hν
    obtain ⟨S,hS,hFull,hP,_⟩ := actualVandermonde_isNoncolliding_on_fullMeasure
      h i H hNull D.anchor_mem one_pos p Q hp x hx ν hLive hMarg z₀ M hMapped hFDD
    exact ⟨S,_,hP,hP.2.2.hasVandermondePathAndCorrelations hP.1 hx
      (Nat.succ_pos n) hDet hMoment hCK⟩
  have hTop : C.atLevel (n+1) (i.val+1) = C := by
    cases C
    simp [i,Coefficients.atLevel]
  rwa [hTop] at hGoal

#print axioms exists_constructedVandermondeNoncollidingAndCorrelations

end ExactSolIPS
