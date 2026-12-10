module

public import InterlacingDiffusions.Kernel.DiffusionBlockTerminalMass
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks
import Mathlib.Tactic

/-! The exact rank-to-level regrouping preserves the terminal volume. -/

@[expose] public section
noncomputable section

open Function MeasureTheory Set

namespace InterlacingDiffusions

def rankedTerminalPairEquiv {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    (Fin m → ℝ) ≃ᵐ ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin nx ⊕ Fin ny => ℝ) r).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin nx ⊕ Fin ny => ℝ))

@[simp] theorem rankedTerminalPairEquiv_fst_apply {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (z : Fin m → ℝ) (i : Fin nx) :
    (rankedTerminalPairEquiv r z).1 i = z (r.symm (.inl i)) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin nx ⊕ Fin ny => ℝ) r z) (.inl i) = _
  simpa only [Equiv.apply_symm_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply r (β := fun _ => ℝ) z (r.symm (.inl i))

@[simp] theorem rankedTerminalPairEquiv_snd_apply {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (z : Fin m → ℝ) (i : Fin ny) :
    (rankedTerminalPairEquiv r z).2 i = z (r.symm (.inr i)) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin nx ⊕ Fin ny => ℝ) r z) (.inr i) = _
  simpa only [Equiv.apply_symm_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply r (β := fun _ => ℝ) z (r.symm (.inr i))

theorem rankedTerminalPairEquiv_regroup {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (z : Fin m → ℝ) :
    Sum.elim (rankedTerminalPairEquiv r z).1 (rankedTerminalPairEquiv r z).2 ∘ r = z := by
  funext i
  cases h : r i with
  | inl j =>
    simp only [Function.comp_apply, h, Sum.elim_inl, rankedTerminalPairEquiv_fst_apply]
    rw [← h, Equiv.symm_apply_apply]
  | inr j =>
    simp only [Function.comp_apply, h, Sum.elim_inr, rankedTerminalPairEquiv_snd_apply]
    rw [← h, Equiv.symm_apply_apply]

theorem rankedTerminalPairEquiv_measurePreserving {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    MeasurePreserving (rankedTerminalPairEquiv r)
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      ((Measure.pi (fun _ : Fin nx => (volume : Measure ℝ))).prod
        (Measure.pi (fun _ : Fin ny => (volume : Measure ℝ)))) :=
  (measurePreserving_piCongrLeft (fun _ : Fin nx ⊕ Fin ny => (volume : Measure ℝ)) r).trans
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin nx ⊕ Fin ny => (volume : Measure ℝ)))

theorem mem_weakChamber_iff_rankedTerminalUnequal {n : ℕ} (z : Fin (2*n+1) → ℝ) :
    z ∈ weakChamber (2*n+1) ↔
      unequalInterlaces (rankedTerminalPairEquiv (unequalFlowRankEquiv n) z).1
        (rankedTerminalPairEquiv (unequalFlowRankEquiv n) z).2 := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have hm : Monotone z := h
    simp only [lower, upper, rankedTerminalPairEquiv_fst_apply, rankedTerminalPairEquiv_snd_apply]
    exact ⟨hm (by simp [Fin.le_def, unequalFlowRank]),
      hm (by simp [Fin.le_def, unequalFlowRank])⟩
  · rw [← rankedTerminalPairEquiv_regroup (unequalFlowRankEquiv n) z]
    exact monotone_unequalFlowRankEquiv h

theorem mem_weakChamber_iff_rankedTerminalEqual {n : ℕ} (z : Fin (2*n) → ℝ) :
    z ∈ weakChamber (2*n) ↔
      equalInterlaces (rankedTerminalPairEquiv (equalFlowRankEquiv n) z).1
        (rankedTerminalPairEquiv (equalFlowRankEquiv n) z).2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm : Monotone z := h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [rankedTerminalPairEquiv_fst_apply, rankedTerminalPairEquiv_snd_apply]
      exact hm (by simp [Fin.le_def, equalFlowRank])
    · simp only [rankedTerminalPairEquiv_fst_apply, rankedTerminalPairEquiv_snd_apply]
      exact hm (by simp [Fin.le_def, equalFlowRank]; omega)
  · rw [← rankedTerminalPairEquiv_regroup (equalFlowRankEquiv n) z]
    exact monotone_equalFlowRankEquiv h

/-- Product volume on the weak ranked physical chamber becomes the literal
terminal interlacing volume after regrouping the two levels. -/
theorem map_rankedTerminalPairEquiv_restrict_terminalVolume {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) (I : Set ℝ)
    (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ w ∈ weak, Monotone w.2) :
    Measure.map (rankedTerminalPairEquiv r)
      ((Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict
        (weakChamber m ∩ scalarInteriorProduct I m)) =
      terminalInterlacingVolume weak I := by
  let e := rankedTerminalPairEquiv r
  let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
  let W := {w : (Fin nx → ℝ) × (Fin ny → ℝ) |
    w ∈ weak ∧ (∀ i, w.1 i ∈ I) ∧ ∀ j, w.2 j ∈ I}
  have hPre : e ⁻¹' W = weakChamber m ∩ scalarInteriorProduct I m := by
    ext z
    simp only [W, mem_preimage, mem_ofPred_eq, mem_inter_iff, scalarInteriorProduct, e, ← hWeak,
      rankedTerminalPairEquiv_fst_apply, rankedTerminalPairEquiv_snd_apply]
    exact and_congr_right fun _ => ⟨fun h i => by
      cases hi : r i with
      | inl j => exact (r.symm_apply_apply i ▸ hi ▸ rfl : r.symm (.inl j) = i) ▸ h.1 j
      | inr j => exact (r.symm_apply_apply i ▸ hi ▸ rfl : r.symm (.inr j) = i) ▸ h.2 j,
      fun h => ⟨fun i => h _, fun j => h _⟩⟩
  change Measure.map e (μ.restrict _) = _
  rw [← hPre, ← e.restrict_map, (rankedTerminalPairEquiv_measurePreserving r).map_eq]
  exact (restrict_interlacingLiveSet_eq_weak_terminalInterlacing I weak hY).symm

end InterlacingDiffusions
