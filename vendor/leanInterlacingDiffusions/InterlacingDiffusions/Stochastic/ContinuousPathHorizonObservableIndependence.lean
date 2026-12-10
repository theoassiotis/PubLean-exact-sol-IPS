module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonIndependence

/-! Transfer independence of the original component processes through
their common continuous segment records and the all-time path law. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E A : Type*} [MeasurableSpace Ω]
  [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

private theorem measurable_postcomp {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] (a : C(E, A)) : Measurable (fun f : C(X, E) => a.comp f) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    a.continuous.measurable.comp (ContinuousMap.measurable_eval t)

variable (ν : Measure C(ℝ≥0, E)) [IsProbabilityMeasure ν]
  (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
  (F : ∀ n : ℕ, Ω → Segment E n) (hF : ∀ n, Measurable (F n))
  (hν : ∀ n, ν.map (restrict n) = (Q n).map (F n))
  (Z : ℝ≥0 → Ω → E)
  (hEq : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = Z t ω)

include hF hν hEq in
/-- Separate component processes under the horizon measures remain
independent as entire paths under the canonical all-time law. -/
theorem indepFun_components_of_horizon_laws
    {B : Type*} [MetricSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (a : C(E, A)) (b : C(E, B))
    (hInd : ∀ n : ℕ, IndepFun (fun ω t => a (Z t ω)) (fun ω t => b (Z t ω)) (Q n)) :
    IndepFun (fun f : C(ℝ≥0, E) => a.comp f) (fun f => b.comp f) ν := by
  apply indepFun_of_indep_restrictions ν _ _ (measurable_postcomp a) (measurable_postcomp b)
  intro n
  letI : CompactSpace (Iic (n : ℝ≥0)) := isCompact_iff_compactSpace.mp (isCompact_horizon n)
  let aSeg (f : Segment E n) : Segment A n := a.comp f
  let bSeg (f : Segment E n) : Segment B n := b.comp f
  have ha : Measurable aSeg := measurable_postcomp a
  have hb : Measurable bSeg := measurable_postcomp b
  have hSrc : IndepFun (aSeg ∘ F n) (bSeg ∘ F n) (Q n) := by
    apply (indepFun_continuousMap_iff_evaluations (Q n) _ _).2
    have hResA : Measurable (fun f : ℝ≥0 → A => fun t : Iic (n : ℝ≥0) => f t) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
    have hResB : Measurable (fun f : ℝ≥0 → B => fun t : Iic (n : ℝ≥0) => f t) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
    exact ((hInd n).comp hResA hResB).congr
      ((hEq n).mono fun _ hω => funext fun t => congrArg a (hω t).symm)
      ((hEq n).mono fun _ hω => funext fun t => congrArg b (hω t).symm)
  change IndepFun (aSeg ∘ restrict n) (bSeg ∘ restrict n) ν
  refine (indepFun_iff_map_prod_eq_prod_map_map ((ha.comp (measurable_restrict n)).aemeasurable)
    ((hb.comp (measurable_restrict n)).aemeasurable)).2 ?_
  have hPair := ha.prodMk hb
  have he := hSrc.map_prod_eq_prod_map_map (ha.comp (hF n)).aemeasurable
    (hb.comp (hF n)).aemeasurable
  calc
    ν.map (fun f => ((aSeg ∘ restrict n) f,(bSeg ∘ restrict n) f)) =
        (ν.map (restrict n)).map (fun f => (aSeg f,bSeg f)) :=
      (Measure.map_map hPair (measurable_restrict n)).symm
    _ = ((Q n).map (F n)).map (fun f => (aSeg f,bSeg f)) := by rw [hν]
    _ = ((Q n).map (aSeg ∘ F n)).prod ((Q n).map (bSeg ∘ F n)) :=
      (Measure.map_map hPair (hF n)).trans he
    _ = (ν.map (aSeg ∘ restrict n)).prod (ν.map (bSeg ∘ restrict n)) := by
      rw [← Measure.map_map ha (hF n), ← Measure.map_map hb (hF n), ← hν n,
        Measure.map_map ha (measurable_restrict n), Measure.map_map hb (measurable_restrict n)]

include hF hν hEq in
/-- Mutual independence of any finite array of component processes is
preserved for their full canonical continuous paths. -/
theorem iIndepFun_components_of_horizon_laws
    {ι : Type*} [Fintype ι] [Nonempty A] (a : ι → C(E, A))
    (hInd : ∀ n : ℕ, iIndepFun (fun i ω t => a i (Z t ω)) (Q n)) :
    iIndepFun (fun i (f : C(ℝ≥0, E)) => (a i).comp f) ν := by
  apply iIndepFun_of_indep_restrictions ν _ (fun i => measurable_postcomp (a i))
  intro n
  letI : CompactSpace (Iic (n : ℝ≥0)) := isCompact_iff_compactSpace.mp (isCompact_horizon n)
  let aSeg (i : ι) (f : Segment E n) : Segment A n := (a i).comp f
  have ha : ∀ i, Measurable (aSeg i) := fun i => measurable_postcomp (a i)
  have hSrc : iIndepFun (fun i => aSeg i ∘ F n) (Q n) := by
    apply (iIndepFun_continuousMap_iff_evaluations (Q n) _).2
    let r (f : ℝ≥0 → A) (t : Iic (n : ℝ≥0)) := f t
    have hr : Measurable r := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
    exact ((hInd n).comp (fun _ => r) (fun _ => hr)).congr
      (fun i => (hEq n).mono fun _ hω => funext fun t => congrArg (a i) (hω t).symm)
  change iIndepFun (fun i => aSeg i ∘ restrict n) ν
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((ha i).comp (measurable_restrict n)).aemeasurable)).2 ?_
  have hTuple : Measurable (fun f i => aSeg i f) := Measurable.of_eval ha
  have he := hSrc.map_fun_eq_pi_map (fun i => ((ha i).comp (hF n)).aemeasurable)
  calc
    ν.map (fun f i => (aSeg i ∘ restrict n) f) =
        (ν.map (restrict n)).map (fun f i => aSeg i f) :=
      (Measure.map_map hTuple (measurable_restrict n)).symm
    _ = ((Q n).map (F n)).map (fun f i => aSeg i f) := by rw [hν]
    _ = Measure.pi (fun i => (Q n).map (aSeg i ∘ F n)) :=
      (Measure.map_map hTuple (hF n)).trans he
    _ = Measure.pi (fun i => ν.map (aSeg i ∘ restrict n)) := by
      congr 1
      funext i
      rw [← Measure.map_map (ha i) (hF n), ← hν n, Measure.map_map (ha i) (measurable_restrict n)]

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
