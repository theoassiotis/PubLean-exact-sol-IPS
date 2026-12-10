module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierPathLaw

/-! Use compatibility (34) to transfer simultaneous interior survival
from the actual killed lower Doob reference to a barrier row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {I : Set ℝ} {n : ℕ}

/-- A continuous lower Doob law on the strict chamber. The endpoint
constructors obtain this from the actual killed lower process. -/
structure GTCompatibleBarrierLaw (z : GTInteriorRow I n)
    (K : MarkovTransitionFamily (GTInteriorRow I n)) (ν : Measure (GTInteriorRow I n)) where
  law : Measure (GTPhysicalPath n)
  probability : IsProbabilityMeasure law
  finite_laws : HasMarkovFiniteDimensionalLaws law (fun t p => observationIn z id (p t)) ν K
  survives : ∀ᵐ p ∂law, ∀ t, p t ∈ (interiorStrictChamber I (n+1) : Set _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Simultaneous interior survival for the original row. Equality at
individual times by itself would not establish this conclusion. -/
theorem GTCompatibleBarrierLaw.ae_interior
    (hI : IsOpen I) (z : GTInteriorRow I n)
    (K : MarkovTransitionFamily (GTInteriorRow I n)) (ξ : Ω → GTInteriorRow I n)
    (Q : GTCompatibleBarrierLaw z K (μ.map ξ)) (L : GTLiveReferenceRow μ ℱ n)
    (hInit : ∀ᵐ ω ∂μ, L.path 0 ω = (ξ ω).val)
    (hM : HasNaturalMarkovProperty μ (L.observe z) (L.observe_measurable hI z) K)
    (hAt : ∀ t, ∀ᵐ ω ∂μ, L.path t ω ∈ (interiorStrictChamber I (n+1) : Set _)) :
    ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (interiorStrictChamber I (n+1) : Set _) := by
  let _ := Q.probability
  have hFDD := hasMarkovFiniteDimensionalLaws_of_natural_markov μ (L.observe z)
    (L.observe_measurable hI z) K hM
  rw [Measure.map_congr (L.observe_initial z ξ hInit)] at hFDD
  have hEq (t : ℝ≥0) : (fun ω => (L.observe z t ω).val) =ᵐ[μ] fun ω => L.continuousPath ω t := by
    filter_upwards [L.continuousPath_eq,hAt t] with ω he hm
    exact (observationIn_coe_of_mem z id _ hm).trans (he t).symm
  have h := ae_barrier_interior_of_compatible_markov_laws hI μ L.continuousPath
    L.continuousPath_measurable Q.law z (L.observe z) hEq (μ.map ξ) K hFDD Q.finite_laws Q.survives
  filter_upwards [h,L.continuousPath_eq] with ω hs he t
  exact he t ▸ hs t

/-- The lower marginal at each initial link is read from the full initial
Gibbs product in the required order. -/
theorem gtInitialLowerLaw_of_gibbs
    (ξ : ∀ n, Ω → GTInteriorRow I n) (hξ : ∀ n, Measurable (ξ n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (N : ℕ) (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (n : ℕ) (hn : n < N) :
    μ.map (ξ n) = link n ∘ₘ μ.map (ξ (n+1)) := by
  have h := initial_lowerRows_law μ (fun i _ => ξ i) (fun i _ => hξ i) link N ν hInit
    (n+1) (Nat.succ_le_of_lt hn)
  have ha := initial_adjacent_hasCondDistrib μ (fun i _ => ξ i) (fun i _ => hξ i) link n h
  rw [← Measure.snd_map_prodMk₀ (hξ (n+1)).aemeasurable (hξ n).aemeasurable,ha.map_eq,
    Measure.snd_compProd]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
