import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Map
import MatrixBougerol.RelativeNullAugmentation

/-! A measurable selector for a Borel solution graph with unique driver
projection. The fixed-time result expresses causality through a second
Borel graph for the restricted input and observed solution. These lemmas
leave the actual SDE solution graph and its prefix uniqueness explicit. -/

open Set Function MeasureTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- Extend the unique solution readout from the realized driver range. -/
def uniqueDriverSelector {S D X : Type*} (driver : S → D) (state : S → X)
    (fallback : X) : D → X :=
  Function.extend driver state (fun _ => fallback)

/-- Lusin--Souslin gives measurability of the readout on the realized
input range, and measurable extension supplies its values elsewhere. -/
theorem measurable_uniqueDriverSelector {S D X : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace D]
    [MeasurableSpace.CountablySeparated D] [MeasurableSpace X]
    {driver : S → D} {state : S → X}
    (hDriver : Measurable driver) (hInj : Injective driver) (hState : Measurable state)
    (fallback : X) : Measurable (uniqueDriverSelector driver state fallback) :=
  (hDriver.measurableEmbedding hInj).measurable_extend hState measurable_const

theorem uniqueDriverSelector_driver {S D X : Type*}
    {driver : S → D} {state : S → X} (hInj : Injective driver) (fallback : X) (s : S) :
    uniqueDriverSelector driver state fallback (driver s) = state s :=
  hInj.extend_apply state (fun _ => fallback) s

/-- Selecting from the projected law recovers the whole original joint
law of the driver and the solution, with its exact normalization. -/
theorem uniqueDriverSelector_jointLaw {S D X : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace D]
    [MeasurableSpace.CountablySeparated D] [MeasurableSpace X]
    {driver : S → D} {state : S → X}
    (hDriver : Measurable driver) (hInj : Injective driver) (hState : Measurable state)
    (fallback : X) (μ : Measure S) :
    (μ.map driver).map (fun d => (d,uniqueDriverSelector driver state fallback d)) =
      μ.map (fun s => (driver s,state s)) := by
  rw [Measure.map_map (f := driver) (g := fun d => (d,uniqueDriverSelector driver state fallback d))
    (measurable_id.prodMk (measurable_uniqueDriverSelector hDriver hInj hState fallback)) hDriver]
  congr 1
  funext s
  simp only [Function.comp_apply,uniqueDriverSelector_driver hInj fallback s]

/-- The selected path on any new realization of the driver has the same
joint law as the weak solution and driver. -/
theorem uniqueDriverSelector_transfer_jointLaw {S D X Ω : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace D]
    [MeasurableSpace.CountablySeparated D] [MeasurableSpace X] [MeasurableSpace Ω]
    {driver : S → D} {state : S → X} {W : Ω → D}
    (hDriver : Measurable driver) (hInj : Injective driver) (hState : Measurable state)
    (fallback : X) (μ : Measure S) (ν : Measure Ω) (hW : Measurable W)
    (hLaw : ν.map W = μ.map driver) :
    ν.map (fun ω => (W ω,uniqueDriverSelector driver state fallback (W ω))) =
      μ.map (fun s => (driver s,state s)) := by
  have hSel := measurable_uniqueDriverSelector hDriver hInj hState fallback
  change ν.map ((fun d => (d,uniqueDriverSelector driver state fallback d)) ∘ W) = _
  rw [← Measure.map_map (f := W) (g := fun d => (d,uniqueDriverSelector driver state fallback d))
    (measurable_id.prodMk hSel) hW,hLaw]
  exact uniqueDriverSelector_jointLaw hDriver hInj hState fallback μ

/-- A Borel deterministic solution relation with a unique driver
projection admits a measurable selector agreeing on every solution. -/
theorem exists_measurable_selector_of_unique_borel_graph {D X : Type*}
    [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace X] [StandardBorelSpace X]
    (R : Set (D × X)) (hR : MeasurableSet R)
    (hUnique : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p.2 = q.2) (fallback : X) :
    ∃ F : D → X, Measurable F ∧ ∀ p ∈ R, F p.1 = p.2 := by
  have : StandardBorelSpace R := hR.standardBorel
  let driver : R → D := fun p => p.val.1
  let state : R → X := fun p => p.val.2
  have hDriver : Measurable driver := measurable_fst.comp measurable_subtype_coe
  have hState : Measurable state := measurable_snd.comp measurable_subtype_coe
  have hInj : Injective driver := by
    intro p q h
    apply Subtype.ext
    exact Prod.ext h (hUnique p.val p.property q.val q.property h)
  refine ⟨uniqueDriverSelector driver state fallback,measurable_uniqueDriverSelector hDriver hInj hState fallback,?_⟩
  intro p hp
  exact uniqueDriverSelector_driver hInj fallback ⟨p,hp⟩

/-- A selector agreeing on a full-measure solution graph transfers its
solution property and the joint law to any copy of the driving law. -/
theorem selector_transfer_of_borel_graph {D X Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace X] [MeasurableSpace Ω]
    {R : Set (D × X)} {F : D → X} (hF : Measurable F)
    (hAgree : ∀ p ∈ R, F p.1 = p.2)
    (μ : Measure (D × X)) (hSolution : ∀ᵐ p ∂μ, p ∈ R)
    (ν : Measure Ω) {W : Ω → D} (hW : Measurable W)
    (hLaw : ν.map W = μ.map Prod.fst) :
    (∀ᵐ ω ∂ν, (W ω,F (W ω)) ∈ R) ∧
      ν.map (fun ω => (W ω,F (W ω))) = μ := by
  have hReconstruct : (fun p : D × X => (p.1,F p.1)) =ᵐ[μ] id := by
    filter_upwards [hSolution] with p hp
    exact Prod.ext rfl (hAgree p hp)
  have hJoint : ν.map (fun ω => (W ω,F (W ω))) = μ := by
    change ν.map ((fun d => (d,F d)) ∘ W) = μ
    rw [← Measure.map_map (f := W) (g := fun d => (d,F d)) (measurable_id.prodMk hF) hW,hLaw,
      Measure.map_map (f := Prod.fst) (g := fun d => (d,F d)) (measurable_id.prodMk hF) measurable_fst]
    exact (Measure.map_congr hReconstruct).trans Measure.map_id
  refine ⟨?_,hJoint⟩
  have h : ∀ᵐ p ∂ν.map (fun ω => (W ω,F (W ω))), p ∈ R := hJoint.symm ▸ hSolution
  exact ae_of_ae_map ((hW.prodMk (hF.comp hW)).aemeasurable) h

/-- If solution prefixes lie in a second Borel graph with a unique driver
projection, the readout is a measurable function of the driver prefix. -/
theorem exists_measurable_prefix_selector_of_unique_borel_graph
    {D X D₀ X₀ : Type*}
    [MeasurableSpace D] [MeasurableSpace X]
    [MeasurableSpace D₀] [StandardBorelSpace D₀]
    [MeasurableSpace X₀] [StandardBorelSpace X₀]
    (R : Set (D × X)) (R₀ : Set (D₀ × X₀)) (hR₀ : MeasurableSet R₀)
    (hUnique₀ : ∀ p ∈ R₀, ∀ q ∈ R₀, p.1 = q.1 → p.2 = q.2)
    (driverPrefix : D → D₀) (readout : X → X₀)
    (hPrefix : ∀ p ∈ R, (driverPrefix p.1,readout p.2) ∈ R₀) (fallback : X₀) :
    ∃ F₀ : D₀ → X₀, Measurable F₀ ∧
      ∀ p ∈ R, F₀ (driverPrefix p.1) = readout p.2 := by
  obtain ⟨F₀,hF₀,hEq₀⟩ := exists_measurable_selector_of_unique_borel_graph R₀ hR₀ hUnique₀ fallback
  exact ⟨F₀,hF₀,fun p hp => hEq₀ _ (hPrefix p hp)⟩

/-- The transferred solution readout is measurable in the completion of
its driver's prefix sigma algebra. The prefix selector is supplied by
the preceding Borel graph result. -/
theorem selector_readout_measurable_completed_driverPrefix
    {D X D₀ X₀ Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace X] [MeasurableSpace D₀]
    [MeasurableSpace X₀] [MeasurableSpace Ω]
    {R : Set (D × X)} {F : D → X} (hF : Measurable F)
    (ν : Measure Ω) {W : Ω → D} (hW : Measurable W)
    (hSolution : ∀ᵐ ω ∂ν, (W ω,F (W ω)) ∈ R)
    {driverPrefix : D → D₀}
    {readout : X → X₀} (hReadout : Measurable readout)
    {F₀ : D₀ → X₀} (hF₀ : Measurable F₀)
    (hEq₀ : ∀ p ∈ R, F₀ (driverPrefix p.1) = readout p.2) :
    Measurable[MatrixBougerol.RelativeNullAugmentation.relativeCompletion ν
      (MeasurableSpace.comap (fun ω => driverPrefix (W ω)) inferInstance)]
      (fun ω => readout (F (W ω))) := by
  have hAE : (fun ω => readout (F (W ω))) =ᵐ[ν] (fun ω => F₀ (driverPrefix (W ω))) := by
    filter_upwards [hSolution] with ω hω
    exact (hEq₀ _ hω).symm
  exact MatrixBougerol.RelativeNullAugmentation.measurable_of_ae_eq ν _
    (hReadout.comp (hF.comp hW)) (hF₀.comp (Measurable.of_comap_le le_rfl)) hAE

#print axioms exists_measurable_selector_of_unique_borel_graph
#print axioms selector_transfer_of_borel_graph
#print axioms selector_readout_measurable_completed_driverPrefix

end ExactSolIPS
