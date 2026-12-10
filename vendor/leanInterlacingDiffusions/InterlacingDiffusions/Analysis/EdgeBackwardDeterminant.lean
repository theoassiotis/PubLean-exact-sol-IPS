module

public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import InterlacingDiffusions.Analysis.EdgeDeterminantContact

/-! Assemble the scalar backward equations into the backward equation
of the literal §4 edge determinant for a fixed terminal configuration. -/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace InterlacingDiffusions

/-- The backward equation holds for all positive times and all interior
source coordinates, including adjacent coincidences. -/
def edgeBackwardDomain {n : ℕ} (I : Set ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  Ioi (0 : ℝ) ×ˢ {x | ∀ i, x i ∈ I}

/-- Backward equation of the literal rank-indexed determinant. Each scalar
equation uses the same coefficients as the row containing that entry. -/
theorem exists_edgeDeterminant_backward_jets {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ) (y : Fin n → ℝ)
    (a b : Fin n → ℝ → ℝ)
    (hRow : ∀ i j : Fin n, ∃ J : Analysis.C12JetsOn (Ioi (0 : ℝ) ×ˢ I)
      (fun t r => S i ((i.val : ℤ) - j.val) t r (y j)),
        ∀ t > 0, ∀ r ∈ I,
          J.time t r = a i r * J.hessian t r 1 1 + b i r * J.space t r 1) :
    ∃ J : Analysis.C12JetsOn (edgeBackwardDomain I) (fun t x => edgeDeterminant S t x y),
      ∀ t > 0, ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
        J.time t x = ∑ i,
          (a i (x i) * J.hessian t x (Pi.single i 1) (Pi.single i 1) +
            b i (x i) * J.space t x (Pi.single i 1)) := by
  choose J hJ using hRow
  let K := edgeKernelRow S y
  let D (_ : Fin n) := Ioi (0 : ℝ) ×ˢ I
  have hs : edgeBackwardDomain I ⊆ Analysis.C12RowDeterminant.domain D :=
    fun _ h i => ⟨h.1,h.2 i⟩
  refine ⟨(Analysis.C12RowDeterminant.jets K D J).mono hs, ?_⟩
  intro t ht x hx
  exact Analysis.C12RowDeterminant.backward_generator K D (fun _ => isOpen_Ioi.prod hI) J a b
    (fun i j s r h => hJ i j s h.1 r h.2) t x (hs ⟨ht,hx⟩)

end InterlacingDiffusions
