module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentInput

/-! Read the actual typed upper Markov law and full upper-history
posterior from an identified pair on the original basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ} {n : ℕ}
  (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
  (L : GTLiveReferenceRow μ ℱ n) (U : GTLiveReferenceRow μ ℱ (n+1))

structure GTIdentifiedUpper (K : MarkovTransitionFamily (GTInteriorRow I (n+1)))
    (Λ : Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) : Prop where
  markov : HasNaturalMarkovProperty μ (U.observe (z (n+1))) (U.observe_measurable hI (z (n+1))) K
  posterior : GTAdjacentPosterior z L U Λ
  at_time : ∀ t, ∀ᵐ ω ∂μ, U.path t ω ∈ (interiorStrictChamber I (n+2) : Set _)

def gtPairOverlay : GTReferenceFamily μ ℱ :=
  Function.update (Function.update (fun j => GTLiveReferenceRow.const (P := μ) (ℱ := ℱ) (z j).val) n L) (n+1) U

@[simp] theorem gtPairOverlay_lower : gtPairOverlay z L U n = L :=
  (Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self n)) _ _).trans (Function.update_self _ _ _)

@[simp] theorem gtPairOverlay_upper : gtPairOverlay z L U (n+1) = U := Function.update_self _ _ _

/-- Use the actual source intertwining and identified joint law to obtain
exactly the pair of typed conclusions needed by the finite-array induction. -/
theorem GTIdentifiedUpper.of_pairData
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow I j))
    (Λ : Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    {J : Type*} [MeasurableSpace J]
    (D : AdjacentPairData μ ((gtPairOverlay z L U).observe z) K n Λ J)
    (hUpper : ∀ t, ∀ᵐ ω ∂μ, U.path t ω ∈ (interiorStrictChamber I (n+2) : Set _)) :
    GTIdentifiedUpper z hI L U (K (n+1)) Λ := by
  let X := gtPairOverlay z L U
  obtain ⟨hMarkov,hPost⟩ := D.readout μ (X.observe z) (X.observe_stronglyMeasurable hI z) K n Λ
  have hl : X.observe z n = L.observe (z n) := by
    unfold GTReferenceFamily.observe gtObserve GTReferenceFamily.raw GTLiveReferenceRow.observe
    rw [show X n = L from gtPairOverlay_lower z L U]
  have hu : X.observe z (n+1) = U.observe (z (n+1)) := by
    unfold GTReferenceFamily.observe gtObserve GTReferenceFamily.raw GTLiveReferenceRow.observe
    rw [show X (n+1) = U from gtPairOverlay_upper z L U]
  refine ⟨?_,?_,hUpper⟩
  · simpa only [hu] using hMarkov
  · intro t
    have h := hPost t
    change HasCondDistrib (X.observe z n t) (fun ω (s : Iic t) => X.observe z (n+1) s.val ω) _ μ at h
    rwa [hl,hu] at h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
