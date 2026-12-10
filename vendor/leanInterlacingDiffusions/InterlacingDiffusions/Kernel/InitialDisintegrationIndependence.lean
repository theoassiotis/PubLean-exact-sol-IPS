module

public import InterlacingDiffusions.Kernel.LinkedHistoryCausality
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! An independent increment retains its law and its independence from
a specified past observation after disintegrating by a label in that past. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InterlacingDiffusions

/-- Let the initial label be read from the past. Conditional on almost
every initial label, a random variable independent of the past still has
its original law and is independent of that same past. -/
theorem indepFun_of_initial_disintegration
    {Ω A U V : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace.CountablyGenerated (V × U)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → A) (past : Ω → V) (increment : Ω → U)
    (read : V → A) (hRead : Measurable read) (hLabel : label =ᵐ[μ] read ∘ past)
    (hPast : Measurable past) (hIncrement : Measurable increment)
    (C : Kernel A Ω) [IsMarkovKernel C]
    (hC : HasCondDistrib id label C μ)
    (hIndep : IndepFun increment past μ) :
    ∀ᵐ a ∂μ.map label,
      HasLaw increment (μ.map increment) (C a) ∧ IndepFun increment past (C a) := by
  let ν := μ.map increment
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hIncrement.aemeasurable).mpr inferInstance
  have hEq : (fun ω => (label ω,past ω)) =ᵐ[μ] fun ω => (read (past ω),past ω) :=
    hLabel.mono fun _ he => Prod.ext he rfl
  have hi : IndepFun (fun ω => (label ω,past ω)) increment μ :=
    (hIndep.symm.comp (hRead.prodMk measurable_id) measurable_id).congr hEq.symm EventuallyEq.rfl
  have hp : HasCondDistrib past label (C.map past) μ := hC.comp_left hPast
  let _ : IsMarkovKernel (C.map past) := Kernel.IsMarkovKernel.map C hPast
  let η := C.map (fun ω => (past ω, increment ω))
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.map C (hPast.prodMk hIncrement)
  have hPi : HasCondDistrib (fun ω => (past ω,increment ω)) label
      ((C.map past) ×ₖ Kernel.const A ν) μ :=
    hasCondDistrib_prod_independent_input μ label past increment _ ν hp
      ⟨hIncrement.aemeasurable,rfl⟩ hi
  have hMap : HasCondDistrib (fun ω => (past ω,increment ω)) label η μ :=
    hC.comp_left (hPast.prodMk hIncrement)
  let _ : IsProbabilityMeasure (μ.map label) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable_fst).mpr inferInstance
  have hLaw : η =ᵐ[μ.map label] (C.map past) ×ₖ Kernel.const A ν :=
    Kernel.ae_eq_of_compProd_eq (hMap.map_eq.symm.trans hPi.map_eq)
  filter_upwards [hLaw] with a ha
  have he : (C a).map (fun ω => (past ω,increment ω)) = ((C a).map past).prod ν := by
    simpa only [η, Kernel.prod_apply, Kernel.const_apply, Kernel.map_apply _ hPast,
      Kernel.map_apply _ (hPast.prodMk hIncrement)] using ha
  have hn : (C a).map increment = ν := by
    have hs := congrArg Measure.snd he
    rw [Measure.snd_map_prodMk₀ hPast.aemeasurable hIncrement.aemeasurable, Measure.snd_prod] at hs
    exact hs
  refine ⟨⟨hIncrement.aemeasurable,hn⟩,?_⟩
  apply IndepFun.symm
  exact (indepFun_iff_map_prod_eq_prod_map_map hPast.aemeasurable hIncrement.aemeasurable).mpr
    (hn ▸ he)

end InterlacingDiffusions
