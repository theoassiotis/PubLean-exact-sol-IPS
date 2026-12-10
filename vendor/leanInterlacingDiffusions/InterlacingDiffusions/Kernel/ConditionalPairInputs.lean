module

public import InterlacingDiffusions.Kernel.InitialDisintegrationIndependence

/-! The lower path law and the whole independent upper driver vector
on the same conditional starting-row fibres. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InterlacingDiffusions

/-- An identified conditional lower path law and a fresh vector of
independent drivers retain both properties on the actual starting
fibres. The law of each driver and of the entire vector is preserved. -/
theorem ae_pair_inputs_of_initial_disintegration
    {Ω A L ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace L]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    [MeasurableSpace.CountablyGenerated L]
    [MeasurableSpace.CountablyGenerated ((A × L) × (∀ i, D i))]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → A) (hLabel : Measurable label)
    (wallPath : Ω → L) (hWall : Measurable wallPath)
    (driver : ∀ i, Ω → D i) (hDriver : ∀ i, Measurable (driver i))
    (κ : Kernel A L) [IsMarkovKernel κ]
    (C : Kernel A Ω) [IsMarkovKernel C] (hC : HasCondDistrib id label C μ)
    (hLower : HasCondDistrib wallPath label κ μ)
    (hIndependent : IndepFun (fun ω i => driver i ω) (fun ω => (label ω,wallPath ω)) μ)
    (hCoords : iIndepFun driver μ) :
    ∀ᵐ a ∂μ.map label,
      HasLaw wallPath (κ a) (C a) ∧
      iIndepFun driver (C a) ∧
      IndepFun (fun ω i => driver i ω) wallPath (C a) := by
  let paths (ω : Ω) (i : ι) := driver i ω
  have hPaths : Measurable paths := Measurable.of_eval hDriver
  have hInput := indepFun_of_initial_disintegration μ label (fun ω => (label ω,wallPath ω))
    paths Prod.fst measurable_fst EventuallyEq.rfl (hLabel.prodMk hWall) hPaths C hC hIndependent
  let _ : IsMarkovKernel (C.map wallPath) := Kernel.IsMarkovKernel.map C hWall
  have hLower' : HasCondDistrib wallPath label (C.map wallPath) μ := hC.comp_left hWall
  have hMap : C.map wallPath =ᵐ[μ.map label] κ :=
    Kernel.ae_eq_of_compProd_eq (hLower'.map_eq.symm.trans hLower.map_eq)
  filter_upwards [hInput,hMap] with a hInputs hEq
  refine ⟨⟨hWall.aemeasurable,(Kernel.map_apply _ hWall _).symm.trans hEq⟩,?_,
    hInputs.2.comp measurable_id measurable_snd⟩
  have he := hInputs.1.map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hDriver i).aemeasurable).mpr
  calc
    (C a).map paths = μ.map paths := he
    _ = Measure.pi (fun i => μ.map (driver i)) :=
      hCoords.map_fun_eq_pi_map (fun i => (hDriver i).aemeasurable)
    _ = Measure.pi (fun i => (C a).map (driver i)) := by
      congr 1
      funext i
      have h := congrArg (Measure.map (fun d : ∀ i, D i => d i)) he
      rw [Measure.map_map (measurable_pi_apply i) hPaths,
        Measure.map_map (measurable_pi_apply i) hPaths] at h
      exact h.symm

end InterlacingDiffusions
