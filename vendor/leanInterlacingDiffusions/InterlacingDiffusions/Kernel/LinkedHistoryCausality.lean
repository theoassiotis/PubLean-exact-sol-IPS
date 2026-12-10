module

public import InterlacingDiffusions.Kernel.LinkedHistoryPosterior
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! A row constructed from the middle history and conditionally fresh
input preserves the lower posterior given that middle history. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω A F B C D U V : Type*}
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace F] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace V]

private theorem hasCondDistrib_congr_ae
    {μ : Measure Ω} {X X' : Ω → F} {Y Y' : Ω → C} {κ : Kernel F C}
    (h : HasCondDistrib Y X κ μ) (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    HasCondDistrib Y' X' κ μ := by
  have hPair : (fun ω => (X ω,Y ω)) =ᵐ[μ] fun ω => (X' ω,Y' ω) := by
    filter_upwards [hX,hY] with ω hx hy
    rw [hx,hy]
  exact ⟨h.aemeasurable.congr hPair,by rw [← Measure.map_congr hPair,h.map_eq,Measure.map_congr hX]⟩

private theorem comap_const_eq {f : D → F} (hf : Measurable f) (ν : Measure U) :
    (Kernel.const F ν).comap f hf = Kernel.const D ν := by
  ext x S hS
  simp only [Kernel.comap_apply,Kernel.const_apply]

private theorem compProd_comap_fst_eq_prod
    (κ : Kernel F C) (η : Kernel F U) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    κ ⊗ₖ η.comap (Prod.fst : F × C → F) (@measurable_fst F C ‹MeasurableSpace F› ‹MeasurableSpace C›) = κ ×ₖ η := by
  ext z S hS
  rw [Kernel.compProd_apply hS,Kernel.prod_apply' _ _ _ hS]
  simp only [Kernel.comap_apply]

/-- Exchange the two conditionally independent coordinates in a product
of conditional laws, keeping the conditioning variable literal. -/
theorem hasCondDistrib_tail_given_middle_input
    (μ : Measure Ω) [SFinite μ] (middle : Ω → F) (tail : Ω → C) (input : Ω → U)
    (lower : Kernel F C) [IsMarkovKernel lower] (fresh : Kernel F U) [IsSFiniteKernel fresh]
    (hTail : HasCondDistrib tail middle lower μ)
    (hInput : HasCondDistrib input (fun ω => (middle ω,tail ω))
      (fresh.comap (Prod.fst : F × C → F) (@measurable_fst F C ‹MeasurableSpace F› ‹MeasurableSpace C›)) μ) :
    HasCondDistrib tail (fun ω => (middle ω,input ω))
      (lower.comap (Prod.fst : F × U → F) (@measurable_fst F U ‹MeasurableSpace F› ‹MeasurableSpace U›)) μ := by
  let K := fresh.comap (Prod.fst : F × C → F) (@measurable_fst F C ‹MeasurableSpace F› ‹MeasurableSpace C›)
  have hPair : HasCondDistrib (fun ω => (tail ω,input ω)) middle (lower ×ₖ fresh) μ := by
    refine ⟨MeasurableEquiv.prodAssoc.measurable.comp_aemeasurable hInput.aemeasurable,?_⟩
    calc
      μ.map (fun ω => (middle ω,tail ω,input ω)) =
          (μ.map (fun ω => ((middle ω,tail ω),input ω))).map MeasurableEquiv.prodAssoc :=
        (AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
          hInput.aemeasurable).symm
      _ = ((μ.map middle ⊗ₘ lower) ⊗ₘ K).map MeasurableEquiv.prodAssoc := by
        rw [hInput.map_eq,hTail.map_eq]
      _ = μ.map middle ⊗ₘ (lower ×ₖ fresh) := by
        rw [Measure.compProd_assoc',compProd_comap_fst_eq_prod]
  have hSwap := hPair.comp_left measurable_swap
  rw [Kernel.map_prod_swap,← compProd_comap_fst_eq_prod] at hSwap
  exact hSwap.of_compProd

/-- Replace the input readout of a conditional kernel by a measurable
version which agrees on the original probability space. -/
theorem hasCondDistrib_comap_congr_ae
    (μ : Measure Ω) [SFinite μ] (full : Ω → D) (input : Ω → U)
    (fresh : Kernel B U) [IsSFiniteKernel fresh]
    {key key' : D → B} (hKey : Measurable key) (hKey' : Measurable key')
    (hEq : key ∘ full =ᵐ[μ] key' ∘ full)
    (hInput : HasCondDistrib input full (fresh.comap key hKey) μ) :
    HasCondDistrib input full (fresh.comap key' hKey') μ := by
  refine ⟨hInput.aemeasurable,hInput.map_eq.trans ?_⟩
  ext S hS
  rw [Measure.compProd_apply hS,Measure.compProd_apply hS,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left (κ := fresh.comap key hKey) hS).aemeasurable
      hInput.aemeasurable_fst,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left (κ := fresh.comap key' hKey') hS).aemeasurable
      hInput.aemeasurable_fst]
  apply lintegral_congr_ae
  filter_upwards [hEq] with ω he
  simp only [Kernel.comap_apply,show key (full ω) = key' (full ω) from he]

/-- Adding a top history that is measured from the middle history and
conditionally fresh input gives the same lower posterior as conditioning
on the middle history. The full lower datum may contain any additional
information. Both readout equalities may hold almost surely. -/
theorem hasCondDistrib_tail_given_causal_history
    (μ : Measure Ω) [SFinite μ] (top : Ω → A) (middle : Ω → F) (tail : Ω → C)
    (full : Ω → D) (input : Ω → U)
    (read : D → F × C) (hRead : Measurable read)
    (hFull : read ∘ full =ᵐ[μ] fun ω => (middle ω,tail ω))
    (initialMiddle : F → B) (hInitialMiddle : Measurable initialMiddle)
    (makeTop : F × U → A) (hMakeTop : Measurable makeTop)
    (hTop : (fun ω => makeTop (middle ω,input ω)) =ᵐ[μ] top)
    (lower : Kernel F C) [IsMarkovKernel lower] (fresh : Kernel B U) [IsSFiniteKernel fresh]
    (hTail : HasCondDistrib tail middle lower μ)
    (hInput : HasCondDistrib input full
      (fresh.comap (initialMiddle ∘ Prod.fst ∘ read) (hInitialMiddle.comp (measurable_fst.comp hRead))) μ) :
    HasCondDistrib tail (fun ω => (top ω,middle ω))
      (lower.comap (Prod.snd : A × F → F) (@measurable_snd A F ‹MeasurableSpace A› ‹MeasurableSpace F›)) μ := by
  let κ := fresh.comap initialMiddle hInitialMiddle
  have hFullInput : HasCondDistrib input full
      ((κ.comap (Prod.fst : F × C → F) (@measurable_fst F C ‹MeasurableSpace F› ‹MeasurableSpace C›)).comap read hRead) μ := by
    simpa only [κ,← Kernel.comap_comp_right,Function.comp_assoc] using hInput
  have hReadInput : HasCondDistrib input (fun ω => (middle ω,tail ω))
      (κ.comap (Prod.fst : F × C → F) (@measurable_fst F C ‹MeasurableSpace F› ‹MeasurableSpace C›)) μ :=
    hasCondDistrib_congr_ae hFullInput.comp_right hFull (EventuallyEq.rfl)
  have hPair := hasCondDistrib_tail_given_middle_input μ middle tail input lower κ hTail hReadInput
  let readTop (z : F × U) : A × F := (makeTop z,z.1)
  have hReadTop : Measurable readTop := hMakeTop.prodMk measurable_fst
  have hPair' : HasCondDistrib tail (fun ω => (middle ω,input ω))
      ((lower.comap (Prod.snd : A × F → F) (@measurable_snd A F ‹MeasurableSpace A› ‹MeasurableSpace F›)).comap readTop hReadTop) μ := by
    simpa only [← Kernel.comap_comp_right,show Prod.snd ∘ readTop = Prod.fst from rfl] using hPair
  have hEq : readTop ∘ (fun ω => (middle ω,input ω)) =ᵐ[μ] fun ω => (top ω,middle ω) :=
    hTop.mono fun _ h => Prod.ext h rfl
  exact hasCondDistrib_congr_ae hPair'.comp_right hEq (EventuallyEq.rfl)

/-- One induction step for the whole lower array posterior. The middle
link is evaluated at the current row and the fresh input is conditioned
on the initial middle row. -/
theorem linkedHistoryPosterior_of_causal_history
    (μ : Measure Ω) [SFinite μ] (top : Ω → A) (middle : Ω → F) (tail : Ω → C)
    (full : Ω → D) (input : Ω → U)
    (read : D → F × C) (hRead : Measurable read)
    (hFull : read ∘ full =ᵐ[μ] fun ω => (middle ω,tail ω))
    (initialMiddle current : F → B)
    (hInitialMiddle : Measurable initialMiddle) (hCurrent : Measurable current)
    (makeTop : F × U → A) (hMakeTop : Measurable makeTop)
    (hTop : (fun ω => makeTop (middle ω,input ω)) =ᵐ[μ] top)
    (nextRow : Kernel A B) [IsSFiniteKernel nextRow]
    (lowerRows : Kernel B C) [IsMarkovKernel lowerRows]
    (fresh : Kernel B U) [IsSFiniteKernel fresh]
    (hNext : HasCondDistrib (current ∘ middle) top nextRow μ)
    (hTail : HasCondDistrib tail middle (lowerRows.comap current hCurrent) μ)
    (hInput : HasCondDistrib input full
      (fresh.comap (initialMiddle ∘ Prod.fst ∘ read) (hInitialMiddle.comp (measurable_fst.comp hRead))) μ) :
    HasCondDistrib (fun ω => (current (middle ω),tail ω)) top
      (nextRow ⊗ₖ lowerRows.comap (Prod.snd : A × B → B)
        (@measurable_snd A B ‹MeasurableSpace A› ‹MeasurableSpace B›)) μ := by
  apply linkedHistoryPosterior μ top middle current hCurrent tail nextRow lowerRows hNext
  simpa only [← Kernel.comap_comp_right,Function.comp_def] using
    hasCondDistrib_tail_given_causal_history μ top middle tail full input read hRead hFull
      initialMiddle hInitialMiddle makeTop hMakeTop hTop (lowerRows.comap current hCurrent) fresh hTail hInput

/-- In a Gibbs initial law, the conditional law of the initial upper row
given the whole array below it is the Bayes reverse of the first link,
evaluated at the initial middle row. -/
theorem hasCondDistrib_initial_top_given_lower_of_gibbs
    [StandardBorelSpace A] [Nonempty A]
    (μ : Measure Ω) [SFinite μ] (top : Ω → A) (middle : Ω → B) (tail : Ω → C)
    (ν : Measure A) [IsFiniteMeasure ν] (link : Kernel A B) [IsMarkovKernel link]
    (lower : Kernel B C) [IsMarkovKernel lower]
    (hGibbs : HasLaw (fun ω => (top ω,middle ω,tail ω))
      (ν ⊗ₘ (link ⊗ₖ lower.comap (Prod.snd : A × B → B)
        (@measurable_snd A B ‹MeasurableSpace A› ‹MeasurableSpace B›))) μ) :
    HasCondDistrib top (fun ω => (middle ω,tail ω))
      ((condDistrib (Prod.fst : A × B → A) (Prod.snd : A × B → B) (ν ⊗ₘ link)).comap (Prod.fst : B × C → B)
        (@measurable_fst B C ‹MeasurableSpace B› ‹MeasurableSpace C›)) μ := by
  let K := lower.comap (Prod.snd : A × B → B) (@measurable_snd A B ‹MeasurableSpace A› ‹MeasurableSpace B›)
  let νRows := ν ⊗ₘ link
  let reverse := condDistrib (Prod.fst : A × B → A) (Prod.snd : A × B → B) νRows
  have hTop := hGibbs.aemeasurable.fst
  have hMid := hGibbs.aemeasurable.snd.fst
  have hTail := hGibbs.aemeasurable.snd.snd
  have hJoint : μ.map (fun ω => ((top ω,middle ω),tail ω)) = (ν ⊗ₘ link) ⊗ₘ K := by
    calc
      _ = (μ.map (fun ω => (top ω,middle ω,tail ω))).map MeasurableEquiv.prodAssoc.symm :=
        (AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
          hGibbs.aemeasurable).symm
      _ = _ := by rw [hGibbs.map_eq,Measure.compProd_assoc]
  have hRows : μ.map (fun ω => (top ω,middle ω)) = ν ⊗ₘ link := by
    rw [← Measure.fst_map_prodMk₀ (hTop.prodMk hMid) hTail,hJoint,Measure.fst_compProd]
  have hMiddle : μ.map middle = νRows.map Prod.snd := by
    rw [← Measure.snd_map_prodMk₀ hTop hMid,hRows]
    rfl
  have hFirst : HasCondDistrib top middle reverse μ := by
    refine ⟨hMid.prodMk hTop,?_⟩
    calc
      _ = (μ.map (fun ω => (top ω,middle ω))).map Prod.swap :=
        (AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hTop.prodMk hMid)).symm
      _ = _ := by
        rw [hRows,hMiddle]
        exact (compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable).symm
  have hLower : HasCondDistrib tail (fun ω => (top ω,middle ω)) K μ :=
    ⟨(hTop.prodMk hMid).prodMk hTail,by rw [hJoint,hRows]⟩
  have hLower' : HasCondDistrib tail (fun ω => (middle ω,top ω))
      (lower.comap (Prod.fst : B × A → B) (@measurable_fst B A ‹MeasurableSpace B› ‹MeasurableSpace A›)) μ := by
    have hs := hLower.measurableEquiv_comp_right MeasurableEquiv.prodComm
    change HasCondDistrib tail (fun ω => (middle ω,top ω)) (K.comap Prod.swap measurable_swap) μ at hs
    simpa only [K,← Kernel.comap_comp_right,
      show Prod.snd ∘ (Prod.swap : B × A → A × B) = Prod.fst from rfl] using hs
  exact hasCondDistrib_tail_given_middle_input μ middle top tail reverse lower hFirst hLower'

/-- Independent noise with a given law can be appended to a conditional
input while retaining the exact original conditioning variable. -/
theorem hasCondDistrib_prod_independent_input
    (μ : Measure Ω) [IsProbabilityMeasure μ] (full : Ω → D) (initial : Ω → A) (noise : Ω → U)
    (κ : Kernel D A) [IsSFiniteKernel κ] (ν : Measure U) [SFinite ν]
    (hInitial : HasCondDistrib initial full κ μ) (hNoise : HasLaw noise ν μ)
    (hInd : IndepFun (fun ω => (full ω,initial ω)) noise μ) :
    HasCondDistrib (fun ω => (initial ω,noise ω)) full (κ ×ₖ Kernel.const D ν) μ := by
  have hPair := hInitial.aemeasurable.prodMk hNoise.aemeasurable
  have hProd := hInd.map_prod_eq_prod_map_map hInitial.aemeasurable hNoise.aemeasurable
  refine ⟨MeasurableEquiv.prodAssoc.measurable.comp_aemeasurable hPair,?_⟩
  calc
    _ = (μ.map (fun ω => ((full ω,initial ω),noise ω))).map MeasurableEquiv.prodAssoc :=
      (AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable hPair).symm
    _ = (((μ.map full ⊗ₘ κ) ⊗ₘ Kernel.const (D × A) ν)).map MeasurableEquiv.prodAssoc := by
      rw [hProd,hInitial.map_eq,hNoise.map_eq,Measure.compProd_const]
    _ = _ := by
      rw [Measure.compProd_assoc',← compProd_comap_fst_eq_prod]
      simp only [comap_const_eq]

/-- The conditional law given a datum and independent noise is the
original kernel pulled back along the datum projection. -/
theorem hasCondDistrib_given_independent_noise
    (μ : Measure Ω) [IsProbabilityMeasure μ] (full : Ω → D) (initial : Ω → A) (noise : Ω → U)
    (κ : Kernel D A) [IsMarkovKernel κ]
    (hInitial : HasCondDistrib initial full κ μ) (hNoise : AEMeasurable noise μ)
    (hInd : IndepFun (fun ω => (full ω,initial ω)) noise μ) :
    HasCondDistrib initial (fun ω => (full ω,noise ω))
      (κ.comap (Prod.fst : D × U → D)
        (@measurable_fst D U ‹MeasurableSpace D› ‹MeasurableSpace U›)) μ := by
  let ν := μ.map noise
  have hNoiseGiven : HasCondDistrib noise (fun ω => (full ω,initial ω))
      ((Kernel.const D ν).comap (Prod.fst : D × A → D) (@measurable_fst D A ‹MeasurableSpace D› ‹MeasurableSpace A›)) μ := by
    refine ⟨hInitial.aemeasurable.prodMk hNoise,?_⟩
    rw [comap_const_eq,Measure.compProd_const]
    exact hInd.map_prod_eq_prod_map_map hInitial.aemeasurable hNoise
  exact hasCondDistrib_tail_given_middle_input μ full initial noise κ (Kernel.const D ν) hInitial hNoiseGiven

/-- A pair of mutually independent driver inputs which is independent of
the initial data has its second input independent of the combined initial
data and first input. -/
theorem indepFun_pair_left_of_indepFun_pair_right
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → D) (Y : Ω → V) (Z : Ω → U)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ)
    (hXYZ : IndepFun X (fun ω => (Y ω,Z ω)) μ) (hYZ : IndepFun Y Z μ) :
    IndepFun (fun ω => (X ω,Y ω)) Z μ := by
  have hXY : IndepFun X Y μ := hXYZ.comp measurable_id measurable_fst
  apply (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hZ).mpr
  apply MeasurableEquiv.prodAssoc.measurableEmbedding.map_injective
  rw [AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
    ((hX.prodMk hY).prodMk hZ), hXY.map_prod_eq_prod_map_map hX hY,Measure.prodAssoc_prod]
  change μ.map (fun ω => (X ω,Y ω,Z ω)) = _
  rw [hXYZ.map_prod_eq_prod_map_map hX (hY.prodMk hZ),hYZ.map_prod_eq_prod_map_map hY hZ]

/-- For two independent driver rows which are jointly independent of the
initial data, condition on the lower initial data and lower drivers.
The new row has its original initial conditional law and fresh drivers. -/
theorem hasCondDistrib_initial_with_independent_driver_rows
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lowerData : Ω → D) (initial : Ω → A)
    (lowerDrivers : Ω → V) (upperDrivers : Ω → U)
    (κ : Kernel D A) [IsMarkovKernel κ] (ν : Measure U) [SFinite ν]
    (hInitial : HasCondDistrib initial lowerData κ μ)
    (hLower : AEMeasurable lowerDrivers μ) (hUpper : HasLaw upperDrivers ν μ)
    (hIndependent : IndepFun (fun ω => (lowerData ω,initial ω))
      (fun ω => (lowerDrivers ω,upperDrivers ω)) μ)
    (hDrivers : IndepFun lowerDrivers upperDrivers μ) :
    HasCondDistrib (fun ω => (initial ω,upperDrivers ω)) (fun ω => (lowerData ω,lowerDrivers ω))
      ((κ ×ₖ Kernel.const D ν).comap (Prod.fst : D × V → D)
        (@measurable_fst D V ‹MeasurableSpace D› ‹MeasurableSpace V›)) μ := by
  have hLowerInd : IndepFun (fun ω => (lowerData ω,initial ω)) lowerDrivers μ :=
    hIndependent.comp measurable_id measurable_fst
  have hUpperInd0 := indepFun_pair_left_of_indepFun_pair_right μ
    (fun ω => (lowerData ω,initial ω)) lowerDrivers upperDrivers
    hInitial.aemeasurable hLower hUpper.aemeasurable hIndependent hDrivers
  have hUpperInd : IndepFun (fun ω => ((lowerData ω,lowerDrivers ω),initial ω)) upperDrivers μ := by
    let perm (s : (D × A) × V) := ((s.1.1,s.2),s.1.2)
    exact hUpperInd0.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd :
      Measurable perm) measurable_id
  have hLowerGiven := hasCondDistrib_given_independent_noise μ lowerData initial lowerDrivers κ hInitial
    hLower hLowerInd
  simpa only [Kernel.comap_prod,comap_const_eq] using
    hasCondDistrib_prod_independent_input μ (fun ω => (lowerData ω,lowerDrivers ω)) initial upperDrivers
      (κ.comap (Prod.fst : D × V → D) measurable_fst) ν hLowerGiven hUpper hUpperInd

end InterlacingDiffusions
