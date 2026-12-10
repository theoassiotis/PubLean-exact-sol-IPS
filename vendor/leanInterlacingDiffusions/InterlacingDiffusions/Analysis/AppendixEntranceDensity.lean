module

public import InterlacingDiffusions.Analysis.EntranceDensityLimit
public import InterlacingDiffusions.Analysis.WeightedWronskian

/-! The entrance-density formulas of Appendix 6 with the denominator
discharged by the actual iterated-integral system (45)–(46). -/

@[expose] public section
noncomputable section

open Filter Matrix Set
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The local derivative formula for the source iterated-integral eigenfunction.
Here `p` is the scalar density at the fixed observation time `t`. -/
theorem appendix_entranceDensity_derivative {n : ℕ} {I : Set ℝ} {c x t rate : ℝ}
    {p : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hI : IsOpen I) (hIc : OrdConnected I)
    (hc : c ∈ I) (hx : x ∈ I) (hy : ∀ j, y j ∈ I) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n - 1 - i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x)
    (hp : ∀ v ∈ I, ContDiffAt ℝ (n - 1 : ℕ) (fun r => p r v) x) :
    let h := Analysis.weightedSystem n w c
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (Real.exp (-rate * t) * evaluationDeterminant h y *
        (derivativeDeterminant (fun j r => p r (y j)) x / derivativeDeterminant h x))) :=
  tendsto_doobDeterminantDensity_derivative
    (fun j => (Analysis.weightedSystem_contDiffOn hI hIc hc w hw j x hx).contDiffAt
      (hI.mem_nhds hx))
    (Analysis.weightedSystem_wronskian_ne_zero hI hIc hc hx w hw hwpos)
    (fun j => hp (y j) (hy j))

/-- Both formulas of Lemma 6.2 for the weights of (45).
The scalar density, common factor, and coefficient functions are evaluated
at the fixed observation time `t`. -/
theorem lemma62_of_source {n : ℕ} {I : Set ℝ} {c x t rate : ℝ} {p : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {y : Fin n → ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (hc : c ∈ I) (hx : x ∈ I)
    (hy : ∀ j, y j ∈ I) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n - 1 - i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x)
    (hp : ∀ v ∈ I, ContDiffAt ℝ (n - 1 : ℕ) (fun r => p r v) x)
    (hp0 : ∀ v ∈ I, 0 < p x v) (ha : ∀ v ∈ I, HasEntranceTaylor p f a x v) :
    let h := Analysis.weightedSystem n w c
    let coefficient := Real.exp (-rate * t) * f x ^ n * coalescenceFactorials n /
      derivativeDeterminant h x
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (coefficient * evaluationDeterminant h y *
        (of fun i j : Fin n => a i.val (y j)).det * ∏ j, p x (y j))) ∧
    (∀ b : ℕ → ℝ, (∀ m v, v ∈ I → a m v = v ^ m * b m) →
      Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
        (𝓝 ((coefficient * ∏ i : Fin n, b i.val) *
          evaluationDeterminant h y * vandermonde y * ∏ j, p x (y j)))) := by
  dsimp only
  have hh (j) := (Analysis.weightedSystem_contDiffOn hI hIc hc w hw j x hx).contDiffAt
    (hI.mem_nhds hx)
  have hW := Analysis.weightedSystem_wronskian_ne_zero hI hIc hc hx w hw hwpos
  have hp' (j) := (hp (y j) (hy j)).continuousAt
  have hp0' (j) := (hp0 (y j) (hy j)).ne'
  have ha' (j) := ha (y j) (hy j)
  exact ⟨lemma62_biorthogonal hh hW hp' hp0' ha', fun _b hb =>
    lemma62_polynomial hh hW hp' hp0' ha' (fun m j => hb m (y j) (hy j))⟩

end InterlacingDiffusions
