module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Terminal continuity on the live carrier and Borel measurability of its
zero extension. Only interior continuity of the scalar rows is needed. -/

@[expose] public section
noncomputable section

open Matrix Set

namespace InterlacingDiffusions

theorem continuousOn_diffusionBlockDensity_terminal {nx ny : ℕ}
    {I : Set ℝ} (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hp : ∀ i, ContinuousOn (p (x i)) I) (hF : ∀ i, ContinuousOn (F (x i)) I)
    (hC : ∀ i, ContinuousOn (diffusionTerminalC p mhat (y i)) I)
    (hphat : ∀ i, ContinuousOn (phat (y i)) I) (hmhat : ContinuousOn mhat I) :
    ContinuousOn (fun w => diffusionBlockDensity b p F phat mhat x w.1 y w.2)
      (interlacingLiveSet weak I I) := by
  let S := interlacingLiveSet weak I I
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun w : S => diffusionBlockDensity b p F phat mhat x w.val.1 y w.val.2)
  simp only [diffusionBlockDensity_eq_terminalColumns]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  have hX (j : Fin nx) : Continuous (fun w : S => w.val.1 j) :=
    (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
  have hY (j : Fin ny) : Continuous (fun w : S => w.val.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  rcases i with i | i <;> rcases j with j | j
  · exact (hp i).comp_continuous (hX j) (fun w => w.property.2.2.1 j)
  · have hm := hmhat.comp_continuous (hY j) (fun w => w.property.2.2.2 j)
    have hf := (hF i).comp_continuous (hY j) (fun w => w.property.2.2.2 j)
    exact hm.mul (hf.sub continuous_const)
  · exact (hC i).comp_continuous (hX j) (fun w => w.property.2.2.1 j)
  · exact (hphat i).comp_continuous (hY j) (fun w => w.property.2.2.2 j)

theorem measurable_diffusionBlockDensity_terminal_indicator {nx ny : ℕ}
    {I : Set ℝ} (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hS : MeasurableSet (interlacingLiveSet weak I I))
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hp : ∀ i, ContinuousOn (p (x i)) I) (hF : ∀ i, ContinuousOn (F (x i)) I)
    (hC : ∀ i, ContinuousOn (diffusionTerminalC p mhat (y i)) I)
    (hphat : ∀ i, ContinuousOn (phat (y i)) I) (hmhat : ContinuousOn mhat I) :
    Measurable ((interlacingLiveSet weak I I).indicator
      (fun w => diffusionBlockDensity b p F phat mhat x w.1 y w.2)) := by
  classical
  exact (continuousOn_diffusionBlockDensity_terminal weak b p F phat mhat x y
    hp hF hC hphat hmhat).measurable_piecewise continuous_zero.continuousOn hS

end InterlacingDiffusions
