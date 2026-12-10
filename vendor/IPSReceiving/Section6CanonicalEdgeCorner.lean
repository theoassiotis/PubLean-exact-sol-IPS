import Section6StandingPath

/-! The direct fixed-top proof of Corollary 6.8. The top and the edge are
read on the same Gibbs array, with the reflected law identified from the
edge's chronological observations. -/

noncomputable section

open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- The continuous path of the projected reference edge has the Markov
law of the corresponding reflected system, with its Gibbs initial law. -/
theorem section6StandingReference_edgeContinuousFDD
    (h : Standing I C (n+1)) (hn : 0 < n) (d : Direction)
    (x : GTInteriorRow I.carrier n)
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (hS : Section6ReflectedRows h d S)
    (W : Section6StandingReference h (Measure.dirac x)) :
    let μ := section6CanonicalMeasure (Measure.dirac x ⊗ₘ lowerRowsLink (section6StandingLinks h) n)
    HasMarkovFiniteDimensionalLaws (μ.map (section6ReferenceEdgePath (n := n) d W.ref))
      (fun t f => f t) (section6StandingEdgeLink h d x) S := by
  intro μ
  let edge := section6ReferenceEdgePath (n := n) d W.ref
  apply HasMarkovFiniteDimensionalLaws.map_measurable_readout edge
    (measurable_section6ReferenceEdgePath d W.ref)
    (fun t f => f t) (fun t => ContinuousMap.measurable_eval t)
  apply (section6StandingReference_edge h hn d x S hS W).1.congr_observations
  intro t
  filter_upwards [section6ReferenceEdgePath_ae (n := n) d W.ref] with ω he
  funext i
  exact (section6EdgeProjection_lowerRowsAt d W.ref.raw t ω n i).trans (he t i).symm

set_option maxHeartbeats 1000000 in
/-- At a fixed strict top row, the continuous reference edge has the
same law as any realization of the checked reflected transitions started
from the Gibbs projection. Taking its last coordinate gives the law of
the top extreme by the pathwise same-array identity of Corollary 6.8. -/
theorem section6StandingReference_corner_pathLaw
    (h : Standing I C (n+1)) (hn : 0 < n) (d : Direction)
    (x : GTInteriorRow I.carrier n)
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (hS : Section6ReflectedRows h d S)
    (W : Section6StandingReference h (Measure.dirac x))
    (Q : Measure (GTPhysicalPath n)) [IsProbabilityMeasure Q]
    (hQ : HasMarkovFiniteDimensionalLaws Q (fun t f => f t) (section6StandingEdgeLink h d x) S) :
    let μ := section6CanonicalMeasure (Measure.dirac x ⊗ₘ lowerRowsLink (section6StandingLinks h) n)
    μ.map (section6ReferenceEdgePath (n := n) d W.ref) = Q ∧
      (μ.map (W.ref n).continuousPath).map (section6CornerPath d) =
        Q.map section6LastPath := by
  intro μ
  let edge := section6ReferenceEdgePath (n := n) d W.ref
  let P := μ.map edge
  have hEdge : Measurable edge := measurable_section6ReferenceEdgePath d W.ref
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hEdge.aemeasurable).mpr inferInstance
  let ev (t : ℝ≥0) (f : GTPhysicalPath n) := f t
  have hev (t : ℝ≥0) : Measurable (ev t) := ContinuousMap.measurable_eval t
  have hLaw : P = Q := measure_eq_of_common_markovFDD_readout P Q ev ev hev hev
    id measurable_id (fun _ => ae_of_all _ fun _ => rfl) (fun _ => ae_of_all _ fun _ => rfl)
    (section6StandingEdgeLink h d x) S (section6StandingReference_edgeContinuousFDD h hn d x S hS W) hQ
  refine ⟨hLaw, ?_⟩
  calc
    (μ.map (W.ref n).continuousPath).map (section6CornerPath d) =
      μ.map (section6CornerPath d ∘ (W.ref n).continuousPath) :=
        Measure.map_map (measurable_section6CornerPath d) (W.ref n).continuousPath_measurable
    _ = μ.map (section6LastPath ∘ edge) := section6_referenceCorner_pathLaw (n := n) d W.ref
    _ = P.map section6LastPath := (Measure.map_map measurable_section6LastPath hEdge).symm
    _ = Q.map section6LastPath := congrArg (fun R : Measure (GTPhysicalPath n) => R.map section6LastPath) hLaw

end ExactSolIPS.Reuse
