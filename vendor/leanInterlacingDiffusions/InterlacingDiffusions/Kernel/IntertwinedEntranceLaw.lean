module

public import InterlacingDiffusions.Kernel.Normalization
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The measure identity of Corollary 2.20 follows from the actual
intertwining, for a supplied positive-time entrance law. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The positive-time consistency of an entrance law for a kernel family. -/
def IsKernelEntranceLaw {A : Type*} [MeasurableSpace A]
    (K : ℝ≥0 → Kernel A A) (μ : ℝ≥0 → Measure A) : Prop :=
  ∀ s t : ℝ≥0, 0 < s → 0 < t → K t ∘ₘ μ s = μ (s+t)

/-- Apply the actual normalized link at each entrance time. Intertwining
identifies the resulting entrance law of the joint transition. -/
theorem IsKernelEntranceLaw.comp_intertwining {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    {P : ℝ≥0 → Kernel A A} {Q : ℝ≥0 → Kernel B B}
    [∀ d, IsSFiniteKernel (P d)] [∀ d, IsSFiniteKernel (Q d)]
    {μ : ℝ≥0 → Measure A} (hμ : IsKernelEntranceLaw P μ)
    (L : Kernel A B) [IsSFiniteKernel L]
    (hInt : ∀ t > 0, L ∘ₖ P t = Q t ∘ₖ L) :
    IsKernelEntranceLaw Q (fun s => L ∘ₘ μ s) := by
  intro s t hs ht
  calc
    Q t ∘ₘ (L ∘ₘ μ s) = (Q t ∘ₖ L) ∘ₘ μ s := Measure.comp_assoc
    _ = (L ∘ₖ P t) ∘ₘ μ s := by rw [hInt t ht]
    _ = L ∘ₘ (P t ∘ₘ μ s) := Measure.comp_assoc.symm
    _ = L ∘ₘ μ (s+t) := by rw [hμ s t hs ht]

end InterlacingDiffusions
