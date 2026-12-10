module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjectionUnequal
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjectionEqual
import Mathlib.Tactic

/-! Scalar terminal primitive identities on finite compact intervals.
A left subtraction is used only for the unequal inverse fibre. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace InterlacingDiffusions

private theorem integral_terminalPrimitive_on_subinterval
    {f G : ℝ → ℝ} {l r a b : ℝ}
    (hf : ContinuousOn f (Icc l r)) (hG : ContinuousOn G (Icc l r))
    (hD : ∀ u ∈ Ioo l r, HasDerivAt G (f u) u)
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
    (∫ u in Icc a b, f u) = G b - G a := by
  have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc hla hbr
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.mono hsub).integrableOn_compact isCompact_Icc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hG.mono hsub)
    (fun u hu => hD u ⟨hla.trans_lt hu.1, hu.2.trans_le hbr⟩) hi
  rwa [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h

/-- Right and middle terminal columns on a compact cut, with the primitive
left at its original normalization. -/
theorem diffusionTerminalRightCDFData_of_compact
    {f G : ℝ → ℝ} {l r : ℝ}
    (hf : ContinuousOn f (Icc l r)) (hG : ContinuousOn G (Icc l r))
    (hD : ∀ u ∈ Ioo l r, HasDerivAt G (f u) u) :
    DiffusionTerminalRightCDFData (Icc l r) f G (G r) where
  integrable := hf.integrableOn_compact isCompact_Icc
  right a ha := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici a ∩ Icc l r = Icc a r := by
      ext u
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ha.1.trans h.1,h.2⟩⟩
    rw [hset]
    exact integral_terminalPrimitive_on_subinterval hf hG hD ha.1 ha.2 le_rfl
  middle a ha b hb hab := by
    rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc ha.1 hb.2)]
    exact integral_terminalPrimitive_on_subinterval hf hG hD ha.1 hab hb.2

/-- All terminal columns on a compact cut. The unequal fibre subtracts the
left primitive value, retaining the actual finite cutoff masses. -/
theorem diffusionTerminalCDFData_of_compact
    {f G : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : ContinuousOn f (Icc l r)) (hG : ContinuousOn G (Icc l r))
    (hD : ∀ u ∈ Ioo l r, HasDerivAt G (f u) u) :
    DiffusionTerminalCDFData (Icc l r) f (fun a => G a - G l) (G r - G l) where
  integrable := hf.integrableOn_compact isCompact_Icc
  right a ha := by
    rw [(diffusionTerminalRightCDFData_of_compact hf hG hD).right a ha]
    ring
  middle a ha b hb hab := by
    rw [(diffusionTerminalRightCDFData_of_compact hf hG hD).middle a ha b hb hab]
    ring
  full := integral_terminalPrimitive_on_subinterval hf hG hD le_rfl hlr le_rfl
  left a ha := by
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic a ∩ Icc l r = Icc l a := by
      ext u
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans ha.2⟩⟩
    rw [hset]
    exact integral_terminalPrimitive_on_subinterval hf hG hD le_rfl ha.1 ha.2

end InterlacingDiffusions
