import ExactSolIPS.IntrinsicBrownianCharacteristic
import ReflectedIntrinsicLawConsumer

/-! Import check for the original-filtration driver hypotheses in the
one-sided transition determinant and reflected Fredholm consumers. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {n : ℕ} {X : ℝ≥0 → Ω → Fin (n+1) → ℝ}

/-- The exact Brownian, adaptation, path-independence and increment-independence
assumptions used by the one-sided edge-chain law consumers. -/
theorem edgeDriverInputs_of_gaussianIncrementCharacteristic
    (h : HasGaussianIncrementCharacteristic X F μ) (hAdapt : StronglyAdapted F X)
    (hZero : X 0 =ᵐ[μ] 0) (hCont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) :
    let B := fun i t ω => X t ω i
    (∀ i, IsBrownianReal (B i) μ) ∧
      (∀ i, StronglyAdapted F (B i)) ∧
      (∀ i s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) μ) ∧
      (∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
        (fun sample r => B i.castSucc r sample) μ) ∧
      (∀ i j, i ≠ j → ∀ s t, s ≤ t →
        IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ) ∧
      (∀ i j, i ≠ j → ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
          inferInstance) (F s) μ) := by
  dsimp only
  refine ⟨fun i => h.isBrownianReal hAdapt hZero hCont i,
    fun i t => (continuous_apply i).comp_stronglyMeasurable (hAdapt t),
    fun i _ _ hst => h.indep_increment_coord hAdapt hst i, ?_,
    fun i j hij _ _ hst => (h.iIndepFun_increment hAdapt hst).indepFun hij,
    fun i j _ _ _ hst => h.indep_increment_pair hAdapt hst i j⟩
  intro i
  apply (h.iIndepFun_paths hAdapt hZero).indepFun
  intro he
  have hval := congrArg Fin.val he
  simp only [Fin.val_succ, Fin.val_castSucc] at hval
  omega

#print axioms edgeDriverInputs_of_gaussianIncrementCharacteristic
#print axioms hasGaussianIncrementCharacteristic_of_trigonometricDynkin
#print axioms reflectedDeterminantLaw_of_brownianEdgeChain
#print axioms reflectedFredholm_of_brownianEdgeChain

end ExactSolIPS
