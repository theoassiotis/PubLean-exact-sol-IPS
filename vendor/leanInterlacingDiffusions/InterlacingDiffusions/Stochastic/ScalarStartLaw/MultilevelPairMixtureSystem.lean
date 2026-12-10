module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! Read the ordinary reflected row on almost every starting-row
fibre and complete that fibre without changing its physical paths. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Fibres

variable {A Ω ι : Type*} [MeasurableSpace A] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {w : InterlacingWallIndices ι (Fin (n+1))}

/-- A supplied random-start upper row gives an actual fixed-start
transformed system on every eligible fibre of a common full set.
The lower-law premise needed by the coupling theorem remains separate. -/
theorem exists_suppliedTransformedSystem_on_initialMixture_fibre
    (ν : Measure A) [IsProbabilityMeasure ν] (C : Kernel A Ω) [IsMarkovKernel C]
    (hMix : P = C ∘ₘ ν) (x₀ : A → ι → ℝ)
    (upper : ℝ≥0 → Ω → ι → ℝ) (lower : ℝ≥0 → Ω → interiorStrictChamber I (n+1))
    (hInitial : ∀ᵐ x ∂ν, ∀ᵐ ω ∂C x, upper 0 ω = x₀ x)
    (hUa : StronglyAdapted ℱ upper) (hLa : StronglyAdapted ℱ lower)
    (hUc : ∀ᵐ ω ∂P, Continuous (fun t => upper t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => (lower t ω).val))
    (hInc : ∀ᵐ ω ∂P, ∀ t,
      (∀ i k, w.lower i = some k → (lower t ω).val k ≤ upper t ω i) ∧
      (∀ i k, w.upper i = some k → upper t ω i ≤ (lower t ω).val k))
    (S : ∀ j : ℕ, SuppliedRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w upper (fun t ω => (lower t ω).val) (fun _ => (j : ℝ≥0))) :
    ∀ᵐ x ∂ν, ∀ (hBx : ∀ i, IsBrownianReal (B i) (C x))
      (hxInd : ∀ i s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) (C x)),
      iIndepFun (fun i ω t => B i t ω) (C x) →
      IndepFun (fun ω t => (lower t ω).val) (fun ω i t => B i t ω) (C x) →
      ∃ U : SuppliedTransformedSystem (C x) B hBx ℱ hBa hxInd a b I w (x₀ x),
        U.upper = upper ∧ U.lower = lower := by
  have lift {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ x ∂ν, ∀ᵐ ω ∂C x, p ω :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  have hCaps := exists_rankedReflectedPrefix_all_caps_of_initialMixture ν C hMix S
  filter_upwards [hInitial,lift hUc,lift hLc,lift hInc,hCaps]
    with x hInit hUC hLC hI hCap hBx hxInd hIndependent hInput
  let U : SuppliedTransformedSystem (C x) B hBx ℱ hBa hxInd a b I w (x₀ x) := {
    upper := upper
    lower := lower
    upper_initial := hInit.mono fun _ h i => congrFun h i
    upper_adapted := hUa
    lower_adapted := hLa
    upper_continuous := hUC
    lower_continuous := hLC
    ranked_incidence := hI
    drivers_independent := hIndependent
    lower_independent_of_drivers := hInput
    upper_prefix := hCap hBx hxInd }
  exact ⟨U,rfl,rfl⟩

end Fibres

section Completion

variable {Ω ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {w : InterlacingWallIndices ι (Fin (n+1))} {x₀ : ι → ℝ}

/-- Complete the probability space of a supplied fixed-start system.
The physical rows, Brownian driver values and ranked supports are unchanged. -/
def SuppliedTransformedSystem.complete (U : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x₀) :
    @SuppliedTransformedSystem (NullMeasurableSpace Ω P) ι n inferInstance P.completion
      (completion_probability P) (fun i t ω => B i t ω)
      (fun i => completedPrefixDriver_isBrownian (hB i) (hBa i))
      (completedPrefixFiltration ℱ P) (fun i => completedPrefixFiltration_adapted (P := P) (hBa i))
      (fun i => completedPrefixDriver_increment_indep (hind i)) a b I w x₀ := by
  letI : IsProbabilityMeasure P.completion := completion_probability P
  let pr := completion_toRaw_measurePreserving P
  let V (ω : Ω) (i : ι) (t : ℝ≥0) := B i t ω
  let Y (ω : Ω) (t : ℝ≥0) := (U.lower t ω).val
  have hVi (i : ι) : Measurable (fun ω : Ω => V ω i) :=
    Measurable.of_eval fun t => ((hBa i t).mono (ℱ.le t)).measurable
  have hV : Measurable V := Measurable.of_eval hVi
  have hY : Measurable Y := Measurable.of_eval fun t => ((U.lower_real_adapted t).mono (ℱ.le t)).measurable
  refine {
    upper := U.upper
    lower := U.lower
    upper_initial := U.upper_initial
    upper_adapted := fun t => (U.upper_adapted t).mono
      (le_nullAugmentedFiltration (completionFiltration ℱ P) P.completion t)
    lower_adapted := fun t => (U.lower_adapted t).mono
      (le_nullAugmentedFiltration (completionFiltration ℱ P) P.completion t)
    upper_continuous := U.upper_continuous
    lower_continuous := U.lower_continuous
    ranked_incidence := U.ranked_incidence
    drivers_independent := ?_
    lower_independent_of_drivers := ?_
    upper_prefix := fun T => (U.upper_prefix T).map fun S => S.complete }
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hVi i).comp pr.measurable).aemeasurable)).2
    calc
      _ = P.map V := by
        change P.completion.map (V ∘ (fun ω : NullMeasurableSpace Ω P => ω)) = _
        rw [← Measure.map_map hV pr.measurable,pr.map_eq]
      _ = Measure.pi (fun i => P.map (fun ω => V ω i)) :=
        U.drivers_independent.map_fun_eq_pi_map (fun i => (hVi i).aemeasurable)
      _ = _ := by
        congr 1
        funext i
        rw [← Measure.map_map (hVi i) pr.measurable,pr.map_eq]
  · apply (indepFun_iff_map_prod_eq_prod_map_map
      (hY.comp pr.measurable).aemeasurable (hV.comp pr.measurable).aemeasurable).2
    change P.completion.map ((fun ω : Ω => (Y ω,V ω)) ∘
        (fun ω : NullMeasurableSpace Ω P => ω)) =
      (P.completion.map (Y ∘ (fun ω : NullMeasurableSpace Ω P => ω))).prod
        (P.completion.map (V ∘ (fun ω : NullMeasurableSpace Ω P => ω)))
    rw [← Measure.map_map (hY.prodMk hV) pr.measurable,
      ← Measure.map_map hY pr.measurable,← Measure.map_map hV pr.measurable,pr.map_eq]
    exact U.lower_independent_of_drivers.map_prod_eq_prod_map_map hY.aemeasurable hV.aemeasurable

end Completion

/-- The finite-dimensional laws of the actual measurable observations
are identical on the raw fibre and its completion. -/
theorem hasMarkovFiniteDimensionalLaws_completion_iff
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, Measurable (Z t))
    (ν : Measure A) (M : MarkovTransitionFamily A) :
    HasMarkovFiniteDimensionalLaws P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => Z t ω) ν M ↔
        HasMarkovFiniteDimensionalLaws P Z ν M := by
  let pr := completion_toRaw_measurePreserving P
  have hm : Measurable (fun ω t => Z t ω) := Measurable.of_eval hZ
  have hLaw : IdentDistrib (fun (ω : NullMeasurableSpace Ω P) t => Z t ω)
      (fun ω t => Z t ω) P.completion P := by
    refine ⟨(hm.comp pr.measurable).aemeasurable,hm.aemeasurable,?_⟩
    change P.completion.map ((fun ω t => Z t ω) ∘ (fun (ω : NullMeasurableSpace Ω P) => ω)) = _
    rw [← Measure.map_map hm pr.measurable,pr.map_eq]
  have hZc (t : ℝ≥0) : Measurable (fun ω : NullMeasurableSpace Ω P => Z t ω) :=
    (hZ t).comp pr.measurable
  exact ⟨ScalarStartLaw.hasMarkovFiniteDimensionalLaws_of_identDistrib hZ hZc hLaw.symm,
    ScalarStartLaw.hasMarkovFiniteDimensionalLaws_of_identDistrib hZc hZ hLaw⟩

end InterlacingDiffusions.Stochastic
