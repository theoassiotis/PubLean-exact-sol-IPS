module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularLaw

/-! Produce the conditional lower path laws from the actual lower Markov
law and forward/reverse Gibbs readouts, with a common chamber-volume base. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Restricting the upper argument commutes with actual fibre normalization. -/
theorem normalizedLink_comap_apply {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsSFiniteKernel κ] (i : C → A) (hi : Measurable i)
    (h : B → ℝ≥0∞) (hh : Measurable h) (x : C) :
    normalizedLink (κ.comap i hi) h x = normalizedLink κ h (i x) := by
  rw [normalizedLink_apply _ hh,normalizedLink_apply _ hh]
  simp only [kernelNormalizer,Kernel.comap_apply]

namespace Stochastic.ScalarStartLaw
open ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n

/-- The normalized actual lower fibres are dominated by the same
sigma-finite lower chamber volume, also with both physical reflecting walls. -/
theorem exists_sigmaFinite_domination_actualTwoRegularNormalizedLower
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hc : c ∈ Ioo l u)
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    ∃ base : Measure Y, SigmaFinite base ∧ ∀ x : Xi, ((Λ h x).map liveYProjection) ≪ base := by
  let w := actualPhysicalDualSpeed (Ioo l u) a b c 1
  let Γ := regularWeightedFibreKernel (I := Ioo l u) (J := Icc l u) isOpen_Ioo measurableSet_Icc
    (isClosed_unequalInterlacing (n+1)) w
  let i := twoRegularInteriorUpperInclusion (l := l) (u := u) (n := n)
  let hm := measurableEmbedding_twoRegularInteriorUpperInclusion (l := l) (u := u) (n := n)
  have hw := measurable_actualPhysicalDualSpeed R hc 1
  have hf := actualPhysicalDualSpeed_ne_top (I := Ioo l u) (a := a) (b := b) (c := c) (k := 1)
  letI := regularWeightedFibreKernel_isSFinite (I := Ioo l u) (J := Icc l u) isOpen_Ioo measurableSet_Icc
    (isClosed_unequalInterlacing (n+1)) hf
  obtain ⟨base,hσ,hDom⟩ := exists_sigmaFinite_domination_normalizedRegularWeightedFibre (I := Ioo l u) (J := Icc l u)
    isOpen_Ioo measurableSet_Icc (isClosed_unequalInterlacing (n+1)) w hw hf (h ∘ liveYProjection)
  refine ⟨base,hσ,?_⟩
  intro x
  have he : Λ h x = normalizedLink Γ (h ∘ liveYProjection) (i x) :=
    normalizedLink_comap_apply Γ i hm.measurable _ (hh.comp measurable_liveYProjection) x
  rw [he]
  exact hDom (i x)

/-- The actual lower Markov law and the initial forward/reverse Gibbs
conditionals produce a single conditional path kernel whose fibres all
have the linked initial law and original lower Doob transitions. -/
theorem normalizedTwoRegular_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hc : c ∈ Ioo l u)
    (path : Ω → YP) (hPath : Measurable path)
    (x : Ω → Xi) (y₀ : Y) (M : MarkovTransitionFamily Y)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (hMarkov : HasNaturalMarkovProperty (μ.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) M)
    (rev : Kernel Y Xi) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) x
      ((Λ h).map liveYProjection) μ)
    (hReverse : HasCondDistrib x path
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    ∃ C : Kernel Xi YP, IsMarkovKernel C ∧ HasCondDistrib path x C μ ∧
      ∀ᵐ z ∂μ.map x, HasMarkovFiniteDimensionalLaws (C z)
        (fun t f => observationIn y₀ id (f t)) ((Λ h z).map liveYProjection) M := by
  letI : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  letI : IsMarkovKernel ((Λ h).map liveYProjection) :=
    Kernel.IsMarkovKernel.map (Λ h) measurable_liveYProjection
  have hZ (t : ℝ≥0) : StronglyMeasurable (fun f : YP => observationIn y₀ id (f t)) :=
    ((measurable_observationIn
      (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  obtain ⟨base,hσ,hDom⟩ := exists_sigmaFinite_domination_actualTwoRegularNormalizedLower R hc h hh
  letI := hσ
  have hD : ∀ᵐ z ∂μ.map x, ((Λ h).map liveYProjection) z ≪ base := by
    filter_upwards with z
    rw [Kernel.map_apply _ measurable_liveYProjection]
    exact hDom z
  obtain ⟨C,hC,hLaw,hFDD⟩ := exists_condDistrib_markov_path_given_initial_label_of_dominated_link
    μ path hPath.aemeasurable x (fun t f => observationIn y₀ id (f t)) hZ M hMarkov
    ((Λ h).map liveYProjection) rev hLink hReverse base hD
  refine ⟨C,hC,hLaw,?_⟩
  filter_upwards [hFDD] with z hz
  rwa [Kernel.map_apply _ measurable_liveYProjection] at hz

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
