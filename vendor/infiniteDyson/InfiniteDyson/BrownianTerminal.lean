module

public import LaguerreEvolution.Internal.PredictableStepApproximation

/-! The elementary unit-integrand bridge for the Brownian term in Lemma 8.22.
Uses the checked predictable interval at the pinned Laguerre import. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal


namespace InfiniteDyson

/-- The terminal Itô integral of the unit coefficient is the Brownian increment. -/
theorem exists_brownian_terminal_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => 1) T ∧
        (fun ω => B T ω - B 0 ω) =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H := by
  classical
  let q : PredictableInterval ℱ P :=
    ⟨0, T, bot_le, fun _ => 1, stronglyMeasurable_const, memLp_const 1⟩
  let H := intervalInputInClosure ℱ P (Finsupp.single q 1)
  refine ⟨H, ?_, ?_⟩
  · have hv : H.val = predictableIntervalLp q := by
      simp only [H, intervalInputInClosure_val, intervalInputCombination,
        Finsupp.linearCombination_single, one_smul]
    rw [hv]
    have heq : predictableIntervalFunction q = horizonIntegrand (fun _ _ => 1) T := by
      funext z
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) (T : ℝ)
      · simp only [predictableIntervalFunction, horizonIntegrand, q, NNReal.coe_zero,
          indicator_of_mem hz, indicator_of_mem (show z ∈ itoTimeWindow T from hz)]
      · simp only [predictableIntervalFunction, horizonIntegrand, q, NNReal.coe_zero,
          indicator_of_notMem hz, indicator_of_notMem (show z ∉ itoTimeWindow T from hz)]
    exact (predictableIntervalFunction_memLp_two q).coeFn_toLp.trans (Eventually.of_forall
      fun z => congrFun heq z)
  · have hi := itoTerminalIsometry_on_elementary hB ℱ hBa hind q
    change itoTerminalIsometry hB ℱ hBa hind H = _ at hi
    rw [hi]
    exact ((predictable_brownian_step_memLp_two hB ℱ q.start q.stop q.coefficient
      q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)).coeFn_toLp.trans
        (Eventually.of_forall fun ω => by simp only [q, one_mul])).symm


end InfiniteDyson
