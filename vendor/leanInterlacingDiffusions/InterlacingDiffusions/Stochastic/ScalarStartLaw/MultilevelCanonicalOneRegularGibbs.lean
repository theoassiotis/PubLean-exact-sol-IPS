module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularVolume
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The actual one-wall normalized Gibbs link has a common sigma-finite
lower dominating measure. Its forward and reverse initial readouts give
the conditional lower path laws needed by the one-regular pair theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

variable {a b : ℝ → ℝ} {I : Set ℝ} {c wall k : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
local notation "X" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {p : Pair | unequalInterlaces p.1 p.2}
local notation "S" => interlacingLiveSet weak (insert wall I) I
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen

include hc in
/-- A single sigma-finite measure dominates the actual lower marginal of
every normalized one-wall fibre, for every strict interior upper start. -/
theorem exists_sigmaFinite_domination_normalizedOneRegularFibre
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    ∃ base : Measure Y, SigmaFinite base ∧ ∀ x : X, ((Λ h x).map liveYProjection) ≪ base := by
  let Γ := regularWeightedFibreKernel R.isOpen (R.isOpen.measurableSet.insert wall)
    (isClosed_unequalInterlacing (n+1)) speed
  let _ := regularWeightedFibreKernel_isSFinite R.isOpen (R.isOpen.measurableSet.insert wall)
    (isClosed_unequalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  obtain ⟨base,hBase,hDom⟩ := exists_sigmaFinite_domination_normalizedRegularWeightedFibre
    R.isOpen (R.isOpen.measurableSet.insert wall) (isClosed_unequalInterlacing (n+1)) speed
    (measurable_actualPhysicalDualSpeed R hc k)
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
    (h ∘ (liveYProjection : S → Y))
  refine ⟨base,hBase,fun x => ?_⟩
  have he : Λ h x = normalizedLink Γ (h ∘ liveYProjection) (regularInteriorUpperInclusion x) := by
    rw [actualOneWallUnequalNormalizedLink,normalizedLink_apply _ (hh.comp measurable_liveYProjection),
      normalizedLink_apply _ (hh.comp measurable_liveYProjection)]
    rfl
  rw [he]
  exact hDom (regularInteriorUpperInclusion x)

include hc in
/-- Forward and reverse actual initial Gibbs readouts, together with the
lower Markov law, give a common full set of initial upper fibres on which
all lower chronological finite-dimensional laws have their source kernels. -/
theorem normalizedOneRegular_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → YP) (hPath : Measurable path) (x : Ω → X) (y₀ : Y)
    (M : MarkovTransitionFamily Y)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hNorm : ∀ x' : X, 0 < H h x' ∧ H h x' < ∞)
    (hMarkov : HasNaturalMarkovProperty (μ.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) M)
    (rev : Kernel Y X) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) x
      ((Λ h).map liveYProjection) μ)
    (hReverse : HasCondDistrib x path
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    ∃ C : Kernel X YP, IsMarkovKernel C ∧ HasCondDistrib path x C μ ∧
      ∀ᵐ z ∂μ.map x, HasMarkovFiniteDimensionalLaws (C z)
        (fun t f => observationIn y₀ id (f t)) ((Λ h z).map liveYProjection) M := by
  let _ : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hNorm
  let _ : IsMarkovKernel ((Λ h).map liveYProjection) :=
    Kernel.IsMarkovKernel.map (Λ h) measurable_liveYProjection
  have hZ (t : ℝ≥0) : StronglyMeasurable (fun f : YP => observationIn y₀ id (f t)) :=
    ((measurable_observationIn
      (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  obtain ⟨base,hσ,hDom⟩ := exists_sigmaFinite_domination_normalizedOneRegularFibre R hc h hh
  let _ := hσ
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

end InterlacingDiffusions.Stochastic.ScalarStartLaw
