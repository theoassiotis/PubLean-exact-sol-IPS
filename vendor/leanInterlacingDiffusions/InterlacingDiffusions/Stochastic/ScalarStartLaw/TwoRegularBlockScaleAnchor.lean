module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularIntegratedProductBlock

/-! The literal two-wall block is independent of the physical scale anchor.
The scalar transition densities stay in the Lebesgue convention. -/

@[expose] public section
noncomputable section
open Set Matrix

namespace InterlacingDiffusions

/-- Changing the scale anchor in the literal determinant costs reciprocal
factors on the lower rows and right columns. Only the two lower level
arrays enter into the corresponding scale values. -/
theorem ScalarTwoRegularExtension.diffusionBlockDensity_change_scale_anchor
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    {c₀ c : ℝ} (hc₀ : c₀ ∈ Icc l u) (hc : c ∈ Icc l u) {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (p cdf phat : ℝ → ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hy : ∀ i, y i ∈ Icc l u) (hyp : ∀ j, yp j ∈ Icc l u) :
    diffusionBlockDensity rank p cdf phat (scalarScaleDensity a b c₀ 1) x xp y yp =
      diffusionBlockDensity rank p cdf phat (scalarScaleDensity a b c 1) x xp y yp := by
  let m := scalarScaleDensity a b c 1
  let d := scalarScaleDensity a b c₀ 1 c
  have hd : d ≠ 0 := (scalarScaleDensity_pos a b c₀ one_pos c).ne'
  have hY (i : Fin ny) : scalarScaleDensity a b c₀ 1 (y i) = d * m (y i) :=
    E.scaleDensity_change_anchor hc₀ hc (hy i)
  have hYP (i : Fin ny) : scalarScaleDensity a b c₀ 1 (yp i) = d * m (yp i) :=
    E.scaleDensity_change_anchor hc₀ hc (hyp i)
  calc
    _ = diffusionBlockDensity rank p cdf phat (fun z => d*m z) x xp y yp := by
      apply congrArg Matrix.det
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j => simp [diffusionBlockMatrix, Matrix.fromBlocks, hYP j]
      | inr i =>
        cases j with
        | inl j => simp [diffusionBlockMatrix, Matrix.fromBlocks, BlockFormula.C, hY i]
        | inr j => rfl
    _ = _ := diffusionBlockDensity_scale_normalization rank p cdf phat m hd x xp y yp

end InterlacingDiffusions
