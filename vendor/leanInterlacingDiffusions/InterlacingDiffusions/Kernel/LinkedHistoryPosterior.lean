module

public import Mathlib.Probability.HasCondDistrib

/-! Composition of successive conditional links for a multilevel
process, with the lower history dropped after its current row is read. -/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω A F B C : Type*}
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace F] [MeasurableSpace B] [MeasurableSpace C]

/-- Suppose the tail of an array conditional on the two upper histories
depends only on the current middle row, and this row conditional on the
top history has the given link. Then the conditional law of the whole
array below the top is the product of the successive links. -/
theorem linkedHistoryPosterior
    (μ : Measure Ω) [SFinite μ] (top : Ω → A) (middleHistory : Ω → F)
    (current : F → B) (hCurrent : Measurable current) (tail : Ω → C)
    (nextRow : Kernel A B) (lowerRows : Kernel B C)
    [IsSFiniteKernel nextRow] [IsSFiniteKernel lowerRows]
    (hNext : HasCondDistrib (current ∘ middleHistory) top nextRow μ)
    (hTail : HasCondDistrib tail (fun ω => (top ω,middleHistory ω))
      (lowerRows.comap (fun q : A × F => current q.2)
        (hCurrent.comp (@measurable_snd A F ‹MeasurableSpace A› ‹MeasurableSpace F›))) μ) :
    HasCondDistrib (fun ω => (current (middleHistory ω),tail ω)) top
      (nextRow ⊗ₖ lowerRows.comap (Prod.snd : A × B → B) measurable_snd) μ := by
  let lowerLink : Kernel (A × B) C := lowerRows.comap (Prod.snd : A × B → B) measurable_snd
  have hTail' : HasCondDistrib tail (fun ω => (top ω,middleHistory ω))
      (lowerLink.comap (Prod.map (id : A → A) current) (by fun_prop)) μ := by
    simpa only [lowerLink,← Kernel.comap_comp_right,Function.comp_def,Prod.map_snd] using hTail
  have hLower : HasCondDistrib tail (fun ω => (top ω,current (middleHistory ω))) lowerLink μ :=
    hTail'.comp_right
  have hMeas : AEMeasurable (fun ω => ((top ω,current (middleHistory ω)),tail ω)) μ :=
    hLower.aemeasurable
  refine ⟨MeasurableEquiv.prodAssoc.measurable.comp_aemeasurable hMeas,?_⟩
  calc
    μ.map (fun ω => (top ω,current (middleHistory ω),tail ω)) =
        (μ.map (fun ω => ((top ω,current (middleHistory ω)),tail ω))).map MeasurableEquiv.prodAssoc :=
      (AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable hMeas).symm
    _ = ((μ.map top ⊗ₘ nextRow) ⊗ₘ lowerLink).map MeasurableEquiv.prodAssoc := by
      have hMiddle : μ.map (fun ω => (top ω,current (middleHistory ω))) = μ.map top ⊗ₘ nextRow :=
        hNext.map_eq
      rw [hLower.map_eq,hMiddle]
    _ = μ.map top ⊗ₘ (nextRow ⊗ₖ lowerRows.comap (Prod.snd : A × B → B) measurable_snd) := Measure.compProd_assoc'

end InterlacingDiffusions
