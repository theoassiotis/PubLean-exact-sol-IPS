module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientBlockKernel

/-! Kernel and measure transport for the involution reversing the one-wall
orientation, with the physical half-closed live state retained. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Coordinate reversal and sign change as the measurable involution of the
ambient pair space. -/
def greaterYReverseMeasurableEquiv (n : ℕ) :
    ((Fin n ⊕ Fin (n+1)) → ℝ) ≃ᵐ ((Fin n ⊕ Fin (n+1)) → ℝ) where
  toEquiv := ⟨reverseNegateCoordinates (greaterYReverseEquiv n),
    reverseNegateCoordinates (greaterYReverseEquiv n),
    reverseNegateCoordinates_involutive _ (greaterYReverseEquiv_involutive n),
    reverseNegateCoordinates_involutive _ (greaterYReverseEquiv_involutive n)⟩
  measurable_toFun := (measurePreserving_reverseNegateCoordinates (greaterYReverseEquiv n)).measurable
  measurable_invFun := (measurePreserving_reverseNegateCoordinates (greaterYReverseEquiv n)).measurable

@[simp] theorem greaterYReverseMeasurableEquiv_symm (n : ℕ) :
    (greaterYReverseMeasurableEquiv n).symm = greaterYReverseMeasurableEquiv n := rfl

@[simp] theorem greaterYReverseMeasurableEquiv_apply_apply {n : ℕ} (z : (Fin n ⊕ Fin (n+1)) → ℝ) :
    greaterYReverseMeasurableEquiv n (greaterYReverseMeasurableEquiv n z) = z :=
  (greaterYReverseMeasurableEquiv n).left_inv z

theorem greaterYReverseMeasurableEquiv_mem_live_iff {n : ℕ} {I : Set ℝ} {wall : ℝ}
    (z : (Fin n ⊕ Fin (n+1)) → ℝ) :
    greaterYReverseMeasurableEquiv n z ∈
      greaterYOneRegularRightLiveState n ((fun r : ℝ => -r) ⁻¹' I) (-wall) ↔
    z ∈ greaterYOneRegularRightLiveState n I wall := by
  let e := greaterYReverseEquiv n
  have hw (i : Fin n ⊕ Fin (n+1)) : -z (e i) ∈ insert (-wall) ((fun r : ℝ => -r) ⁻¹' I) ↔
      z (e i) ∈ insert wall I := by simp only [mem_insert_iff, mem_preimage, neg_inj, neg_neg]
  change (greaterYInterlaces (reverseNegateCoordinates Fin.revPerm (fun i => z (.inl i)))
      (reverseNegateCoordinates Fin.revPerm (fun j => z (.inr j))) ∧
      StrictMono (reverseNegateCoordinates Fin.revPerm (fun j => z (.inr j))) ∧
      ∀ i, -z (e i) ∈ insert (-wall) ((fun r : ℝ => -r) ⁻¹' I)) ↔ _
  rw [greaterYInterlaces_reverseNegate_iff,strictMono_reverseNegate_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => by
      have hi := (hw (e i)).mp (h (e i))
      rw [show e (e i) = i from greaterYReverseEquiv_involutive n i] at hi
      exact hi,
      fun h i => (hw i).mpr (h (e i))⟩

theorem map_restrict_rankedInteriorTerminal_greaterYReverse {n : ℕ} (I : Set ℝ) :
    (volume.restrict (rankedInteriorTerminal (greaterYFlowRankEquiv n) ((fun r : ℝ => -r) ⁻¹' I))).map
      (greaterYReverseMeasurableEquiv n) = volume.restrict (rankedInteriorTerminal (greaterYFlowRankEquiv n) I) := by
  let e := greaterYReverseMeasurableEquiv n
  let O := rankedInteriorTerminal (greaterYFlowRankEquiv n) I
  let Oᵣ := rankedInteriorTerminal (greaterYFlowRankEquiv n) ((fun r : ℝ => -r) ⁻¹' I)
  have hPre : e ⁻¹' O = Oᵣ := by
    ext z
    exact (mem_rankedInteriorTerminal_reverseNegate_iff (e z)).symm.trans
      (by rw [show reverseNegateCoordinates (greaterYReverseEquiv n) (e z) = z from e.left_inv z])
  change (volume.restrict Oᵣ).map e = volume.restrict O
  have hVol : volume.map e = volume :=
    (measurePreserving_reverseNegateCoordinates (greaterYReverseEquiv n)).map_eq
  rw [← hPre,← e.measurableEmbedding.restrict_map,hVol]

theorem map_withDensity_measurableEquiv_of_inverse {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun z => f (e.symm z)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- Conjugation of a transition kernel between isomorphic Borel spaces. -/
def transportKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (κ : Kernel β β) : Kernel α α :=
  (κ.comap e e.measurable).map e.symm

@[simp] theorem transportKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (κ : Kernel β β) (x : α) :
    transportKernel e κ x = (κ (e x)).map e.symm := by
  simp only [transportKernel,Kernel.map_apply _ e.symm.measurable,Kernel.comap_apply]

theorem map_bind_transportKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (κ : Kernel β β) (μ : Measure β) :
    (μ.bind κ).map e.symm = (μ.map e.symm).bind (transportKernel e κ) := by
  rw [Measure.map_bind κ.measurable.aemeasurable e.symm.measurable.aemeasurable,
    Measure.bind_map e.symm.measurable.aemeasurable (transportKernel e κ).measurable.aemeasurable]
  congr 1
  funext z
  simp only [transportKernel_apply,MeasurableEquiv.apply_symm_apply]

theorem transportKernel_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) :
    transportKernel e Kernel.id = Kernel.id := by
  ext x s hs
  rw [transportKernel_apply,Kernel.id_apply,Kernel.id_apply,Measure.map_dirac' e.symm.measurable,
    MeasurableEquiv.symm_apply_apply]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
