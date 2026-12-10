module

public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixData
public import InterlacingDiffusions.Stochastic.StoppedConditionalMean

/-! Conditional increments for the actual finite sum of coordinate
Itô integrals on a compact closed-exit prefix. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
  (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
  (hXc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω))
  (hKa : ∀ i, StronglyAdapted ℱ (fun r ω => K r ω i))
  (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun r => K r ω i))

/-- The finite sum of actual local Itô integrals has a zero stopped
increment on every measurable event in the earlier filtration. -/
theorem c12_compact_closed_exit_sum_setIntegral_increment_zero
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω))
    (T s t : ℝ≥0) (hst : s ≤ t)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (hX : ∀ᵐ ω ∂P, ∀ r ≤ min t (boundedClosedExitTime q T ω), ((r : ℝ), X r ω) ∈ C)
    (hK : ∀ i, ∀ᵐ ω ∂P, ∀ r ≤ min t (boundedClosedExitTime q T ω), ‖K r ω i‖ ≤ (N i : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let I := c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc
    let D (ω : Ω) := (∑ i, I i (ρ t ω) ω) - ∑ i, I i (ρ s ω) ω
    Integrable D P ∧ (∫ ω in A, D ω ∂P) = 0 := by
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  let I := c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc
  let D (i : ι) (ω : Ω) := I i (ρ t ω) ω - I i (ρ s ω) ω
  obtain ⟨E,hE⟩ := c12_exists_compact_weight_bounds J X K (ρ t) C hC N hX hK
  have h (i : ι) : Integrable (D i) P ∧ (∫ ω in A, D i ω ∂P) = 0 :=
    continuousLocalIto_closed_exit_prefix_setIntegral_increment_zero (hB i) ℱ (hBa i) (hind i)
      (c12PrefixNoiseWeight J X K i) (c12PrefixNoiseWeight_adapted ℱ J X K hXa hKa i)
      (c12PrefixNoiseWeight_continuous J X K hXc hKc i) q hqa hqc T s t hst (E i) (hE i) A hA
  have hEq (ω : Ω) : (∑ i, I i (ρ t ω) ω) - ∑ i, I i (ρ s ω) ω = ∑ i, D i ω := by
    rw [Finset.sum_sub_distrib]
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => (h i).1)).congr
    (Eventually.of_forall fun ω => (hEq ω).symm),?_⟩
  change (∫ ω in A, (∑ i, I i (ρ t ω) ω) - ∑ i, I i (ρ s ω) ω ∂P) = 0
  simp_rw [hEq]
  rw [integral_finsetSum Finset.univ (fun i _ => (h i).1.integrableOn)]
  exact Finset.sum_eq_zero (fun i _ => (h i).2)

end InterlacingDiffusions.Stochastic
