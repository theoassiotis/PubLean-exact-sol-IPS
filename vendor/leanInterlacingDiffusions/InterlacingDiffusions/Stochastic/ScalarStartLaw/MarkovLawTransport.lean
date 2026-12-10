module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import Mathlib.Probability.IdentDistrib

/-! Transfer the actual initial and natural Markov laws of an observation
process across two bases with the same full observation history law. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
  {P : Measure Ω} {Q : Measure Ω'}
  {X : ℝ≥0 → Ω → A} {Y : ℝ≥0 → Ω' → A}

theorem initialLaw_eq_of_identDistrib
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q) :
    P.map (X 0) = Q.map (Y 0) :=
  (h.comp (measurable_pi_apply 0)).map_eq

/-- The full history law determines the literal restricted terminal measure
on any finite observation cylinder. -/
theorem map_restrict_markovCylinder_eq_of_identDistrib
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    (ts : List ℝ≥0) (U : ℝ≥0 → Set A) (hU : ∀ r, MeasurableSet (U r))
    (t : ℝ≥0) :
    (P.restrict (markovCylinder X ts U)).map (X t) =
      (Q.restrict (markovCylinder Y ts U)).map (Y t) := by
  let eval (r : ℝ≥0) (f : ℝ≥0 → A) := f r
  let C := markovCylinder eval ts U
  let x (ω : Ω) (r : ℝ≥0) := X r ω
  let y (ω : Ω') (r : ℝ≥0) := Y r ω
  have hx : Measurable x := Measurable.of_eval hX
  have hy : Measurable y := Measurable.of_eval hY
  have he (r : ℝ≥0) : Measurable (eval r) := measurable_pi_apply r
  have hC : MeasurableSet C := measurableSet_markovCylinder eval he ts U hU
  have hp : ((P.map x).restrict C).map (eval t) =
      (P.restrict (markovCylinder X ts U)).map (X t) := by
    rw [Measure.restrict_map hx hC, Measure.map_map (he t) hx]
    rfl
  have hq : ((Q.map y).restrict C).map (eval t) =
      (Q.restrict (markovCylinder Y ts U)).map (Y t) := by
    rw [Measure.restrict_map hy hC, Measure.map_map (he t) hy]
    rfl
  rw [← hp, ← hq, show P.map x = Q.map y from h.map_eq]

/-- Equal observable laws transfer the actual finite-dimensional transition
laws, with the same initial measure and transition family. -/
theorem hasMarkovFiniteDimensionalLaws_of_identDistrib
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    {ν : Measure A} {K : MarkovTransitionFamily A}
    (hYMarkov : HasMarkovFiniteDimensionalLaws Q Y ν K) :
    HasMarkovFiniteDimensionalLaws P X ν K := by
  intro ts hts t hBefore U hU
  rw [map_restrict_markovCylinder_eq_of_identDistrib hX hY h ts U hU t]
  exact hYMarkov ts hts t hBefore U hU

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- The finite prior cylinders have the same transition laws on both bases.
Finite-cylinder closure gives the genuine natural Markov property for the
original supplied process, throughout its full real-time filtration. -/
theorem hasNaturalMarkovProperty_of_identDistrib [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    {K : MarkovTransitionFamily A} (hYMarkov : HasNaturalMarkovProperty Q Y hY K) :
    HasNaturalMarkovProperty P X hX K := by
  classical
  apply hasNaturalMarkovProperty_of_finite_future_laws P X hX K
  intro ts _ s t hBefore hst U hU
  let F := Filtration.natural Y hY
  have hC : MeasurableSet[F s] (markovCylinder Y ts U) := by
    have he : markovCylinder Y ts U = ⋂ r ∈ ts.toFinset, Y r ⁻¹' U r := by
      ext ω
      simp only [markovCylinder,mem_ofPred_eq,mem_iInter,List.mem_toFinset,mem_preimage]
    rw [he]
    apply Finset.measurableSet_biInter
    intro r hr
    have hYr : Measurable[F s] (Y r) :=
      ((Filtration.stronglyAdapted_natural hY r).measurable).mono
        (F.mono (hBefore r (List.mem_toFinset.mp hr))) le_rfl
    exact hYr (hU r)
  have hLaw := map_restrict_markovCylinder_eq_of_identDistrib
    (fun r => (hX r).measurable) (fun r => (hY r).measurable) h ts U hU
  rw [hLaw t, hLaw s]
  exact natural_markov_future_law Q K Y hY hYMarkov s t hst _ hC

/-- Transfer the full natural Markov property and the prescribed starting
law together from another observation process. -/
theorem naturalMarkov_and_initialLaw_of_identDistrib [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hX : ∀ t, StronglyMeasurable (X t)) (hY : ∀ t, StronglyMeasurable (Y t))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    {K : MarkovTransitionFamily A} {ν : Measure A}
    (hYMarkov : HasNaturalMarkovProperty Q Y hY K) (hInit : Q.map (Y 0) = ν) :
    HasNaturalMarkovProperty P X hX K ∧ P.map (X 0) = ν :=
  ⟨hasNaturalMarkovProperty_of_identDistrib hX hY h hYMarkov,
    (initialLaw_eq_of_identDistrib h).trans hInit⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
