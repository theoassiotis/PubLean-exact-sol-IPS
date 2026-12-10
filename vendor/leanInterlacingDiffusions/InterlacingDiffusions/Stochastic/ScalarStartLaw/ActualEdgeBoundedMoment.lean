module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsPolynomial

/-! The product-test path envelope follows directly from a bounded state
interval once the genuine edge prefix stays in the interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Interior survival in a bounded interval supplies the integrable path
bound required by the edge identification. -/
theorem exists_edgePathMomentBound_of_bounded_interval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n : ℕ} {I : Set ℝ} {M : ℝ} (hI : ∀ z ∈ I, |z| ≤ M)
    (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (T : ℝ≥0)
    (hLive : ∀ᵐ sample ∂P, ∀ r ≤ T, ∀ i, X r sample i ∈ I) :
    ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᵐ sample ∂P, ∀ r ≤ T, (∏ i, edgeEvenMomentTest n (X r sample i)) ≤ bound sample := by
  let C := 1+M^(2*(n+1))
  refine ⟨fun _ => C^(n+1),integrable_const _,?_⟩
  filter_upwards [hLive] with sample h r hr
  have hEach (i : Fin (n+1)) : edgeEvenMomentTest n (X r sample i) ≤ C := by
    have hPow := pow_le_pow_left₀ (abs_nonneg _) (hI _ (h r hr i)) (2*(n+1))
    rw [← abs_pow,abs_of_nonneg ((even_two_mul (n+1)).pow_nonneg _)] at hPow
    change 1 + X r sample i ^ (2*(n+1)) ≤ 1 + M ^ (2*(n+1))
    linarith only [hPow]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => edgeEvenMomentTest_nonneg n (X r sample i)) (fun i _ => hEach i))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
