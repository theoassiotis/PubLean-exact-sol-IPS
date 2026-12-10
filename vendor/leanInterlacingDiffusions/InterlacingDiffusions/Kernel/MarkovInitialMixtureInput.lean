module

public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Kernel.ConditionalLink

/-! Conditional laws for input-dependent path constructions with a
measurable starting parameter. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- Mapping after retaining the parameter amounts to applying the
section of the response at that parameter. -/
theorem parameter_map_kernel_apply
    {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (C : Kernel X U) [IsSFiniteKernel C]
    (F : X × U → W) (hF : Measurable F) (x : X) :
    ((Kernel.id ×ₖ C).map F) x = (C x).map (fun u => F (x,u)) := by
  ext S hS
  have h := Kernel.deterministic_prod_apply' (f := (id : X → X)) measurable_id C x (hF hS)
  change (Kernel.id ×ₖ C) x (F ⁻¹' S) = _ at h
  have hm : Measurable (fun u => F (x,u)) := hF.comp measurable_prodMk_left
  rw [Kernel.map_apply' _ hF _ hS,Measure.map_apply hm hS]
  exact h

/-- If an actual path is an almost sure function of its initial row
and input, its conditional law comes by pushing forward the conditional
input kernel with that same function. -/
theorem hasCondDistrib_of_parameter_map
    {Ω X U W : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W]
    (μ : Measure Ω) [SFinite μ] (x₀ : Ω → X) (input : Ω → U) (path : Ω → W)
    (C : Kernel X U) [IsSFiniteKernel C] (hInput : HasCondDistrib input x₀ C μ)
    (F : X × U → W) (hF : Measurable F)
    (hPath : path =ᵐ[μ] fun ω => F (x₀ ω,input ω)) :
    HasCondDistrib path x₀ ((Kernel.id ×ₖ C).map F) μ := by
  let G (xu : X × U) := (xu.1,F xu)
  have hG : Measurable G := measurable_fst.prodMk hF
  have hEq : (fun ω => (x₀ ω,path ω)) =ᵐ[μ] fun ω => G (x₀ ω,input ω) :=
    hPath.mono fun _ he => Prod.ext rfl he
  refine ⟨(hG.comp_aemeasurable hInput.aemeasurable).congr hEq.symm,?_⟩
  rw [Measure.map_congr hEq]
  change μ.map (G ∘ fun ω => (x₀ ω,input ω)) = (μ.map x₀) ⊗ₘ (Kernel.id ×ₖ C).map F
  rw [← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hInput.aemeasurable,
    hInput.map_eq]
  ext S hS
  rw [Measure.map_apply hG hS,Measure.compProd_apply (hG hS),Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun u => F (x,u)) := hF.comp measurable_prodMk_left
  rw [parameter_map_kernel_apply C F hF,Measure.map_apply hm (measurable_prodMk_left hS)]
  rfl

/-- Integrate a conditional law whose given pair can be reduced to its
first coordinate by composing the conditional kernel of the second
coordinate with the remaining law. -/
theorem hasCondDistrib_comp_of_condDistrib_prod
    {Ω X Y W : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W]
    (μ : Measure Ω) [SFinite μ] (x : Ω → X) (y : Ω → Y) (z : Ω → W)
    (L : Kernel X Y) [IsSFiniteKernel L] (C : Kernel Y W) [IsSFiniteKernel C]
    (hY : HasCondDistrib y x L μ)
    (hZ : HasCondDistrib z (fun ω => (x ω,y ω))
      (C.comap (Prod.snd : X × Y → Y)
        (@measurable_snd X Y ‹MeasurableSpace X› ‹MeasurableSpace Y›)) μ) :
    HasCondDistrib z x (C ∘ₖ L) μ := by
  let π (p : (X × Y) × W) := (p.1.1,p.2)
  have hπ : Measurable π := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨hπ.comp_aemeasurable hZ.aemeasurable,?_⟩
  change μ.map (π ∘ fun ω => ((x ω,y ω),z ω)) = (μ.map x) ⊗ₘ (C ∘ₖ L)
  rw [← AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hZ.aemeasurable,hZ.map_eq,hY.map_eq]
  ext S hS
  rw [Measure.map_apply hπ hS,Measure.compProd_apply (hπ hS),Measure.compProd_apply hS,
    Measure.lintegral_compProd]
  · apply lintegral_congr
    intro a
    rw [Kernel.comp_apply' C L a (measurable_prodMk_left hS)]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left (hπ hS)

/-- The actual random-start path has the common Markov laws as soon as
its conditional inputs and the laws of the corresponding response
sections have been identified. -/
theorem hasMarkovFiniteDimensionalLaws_map_of_conditionalInput
    {Ω X U W A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x₀ : Ω → X) (input : Ω → U) (path : Ω → W)
    (C : Kernel X U) [IsSFiniteKernel C] (hInput : HasCondDistrib input x₀ C μ)
    (F : X × U → W) (hF : Measurable F)
    (hPath : path =ᵐ[μ] fun ω => F (x₀ ω,input ω))
    (Z : ℝ≥0 → W → A) (hZ : ∀ t, Measurable (Z t))
    (Λ : Kernel X A) (M : MarkovTransitionFamily A)
    (hFibres : ∀ᵐ x ∂(μ.map x₀),
      HasMarkovFiniteDimensionalLaws ((C x).map (fun u => F (x,u))) Z (Λ x) M) :
    HasMarkovFiniteDimensionalLaws (μ.map path) Z (Λ ∘ₘ (μ.map x₀)) M := by
  refine hasMarkovFiniteDimensionalLaws_map_of_hasCondDistrib μ x₀ path _
    (hasCondDistrib_of_parameter_map μ x₀ input path C hInput F hF hPath) Z hZ Λ M ?_
  filter_upwards [hFibres] with x hx
  rw [parameter_map_kernel_apply C F hF]
  exact hx

/-- A mixed path law recovers its conditional kernel when the parameter
is the actual measurable time-zero readout. -/
theorem hasCondDistrib_of_pathMixture
    {Ω X W : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure Ω) [SFinite μ] (x₀ : Ω → X) (path : Ω → W) (hp : AEMeasurable path μ)
    (C : Kernel X W) [IsSFiniteKernel C] (read : W → X) (hRead : Measurable read)
    (hInitial : read ∘ path =ᵐ[μ] x₀) (hSupport : ∀ x, ∀ᵐ f ∂C x, read f = x)
    (hMixture : μ.map path = C ∘ₘ (μ.map x₀)) :
    HasCondDistrib path x₀ C μ := by
  let G (w : W) := (read w,w)
  have hG : Measurable G := hRead.prodMk measurable_id
  have hEq : (fun ω => (x₀ ω,path ω)) =ᵐ[μ] G ∘ path :=
    hInitial.mono fun _ he => Prod.ext he.symm rfl
  refine ⟨(hG.comp_aemeasurable hp).congr hEq.symm,?_⟩
  rw [Measure.map_congr hEq,← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hp,hMixture]
  exact link_joint_law (μ.map x₀) C hRead hSupport

/-- Disintegration of an actual sample law is concentrated on the
fibre of any measurable time-zero readout used in the conditioning. -/
theorem hasCondDistrib_ae_initial_readout
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
    (μ : Measure Ω) [SFinite μ] (read : Ω → X) (hRead : Measurable read)
    (C : Kernel X Ω) [IsSFiniteKernel C] (hC : HasCondDistrib id read C μ) :
    ∀ᵐ x ∂(μ.map read), ∀ᵐ ω ∂C x, read ω = x := by
  let E : Set (X × Ω) := {v | read v.2 = v.1}
  have hE : MeasurableSet E := measurableSet_eq_fun (hRead.comp measurable_snd) measurable_fst
  have h : ∀ᵐ v ∂(μ.map (fun ω => (read ω,id ω))), v ∈ E :=
    (ae_map_iff hC.aemeasurable hE).mpr (Eventually.of_forall fun _ => rfl)
  rw [hC.map_eq] at h
  exact Measure.ae_ae_of_ae_compProd h

end InterlacingDiffusions
