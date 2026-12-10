module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalUnequalFibres
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! Identify the ordinary unequal canonical pair for an arbitrary upper
initial distribution in the nonregular endpoint case. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

open ContinuousPathHorizon

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xset) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xset) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : S) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1

/-- Start from the actual continuous reflected system and its conditional
lower path law. Disintegrate the actual SDER by the initial upper row,
apply the fixed-start theorem on each eligible fibre, and mix its exact
joint finite-dimensional laws. The physical upper row is strictly
ordered simultaneously at all times. -/
theorem canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b I w)
    (x₀ : Xset) (y₀ : Yset) (z₀ : S)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ (Xset : Set _))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ (Yset : Set _))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (κ : Kernel Xset YP) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f) (label x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily Yset) (J : MarkovTransitionFamily S)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s))
    (hJointK : ∀ s t,
      letI := actualUnequalFellerBlockKernel_isFinite (n := n+1) F₀ G₀ R hNull hc hk hv hLower hUpper (t-s)
      J.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair)
    (hLowerFDD : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((Λ x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) (Λ ∘ₘ μ.map (label x₀)) J ∧
    (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ (Xset : Set _)) := by
  let C := condDistrib id (label x₀) μ
  have hm : Measurable (label x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hC : HasCondDistrib id (label x₀) C μ :=
    ⟨(hm.prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib hm.aemeasurable measurable_id.aemeasurable).symm⟩
  have hν := measure_eq_comp_of_condDistrib_id μ (label x₀) C hC
  have hYP (x : Xset) : (((Λ).map liveYProjection) x) = (Λ x).map liveYProjection :=
    Kernel.map_apply _ measurable_liveYProjection x
  have hLowerFDD' : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        (((Λ).map liveYProjection) x) M := by
    simpa only [hYP] using hLowerFDD
  have hSys := exists_canonicalUnequal_transformed_system_on_fibres μ R hSDER x₀ y₀ hInitial hY
    hInc κ ((Λ).map liveYProjection) M C hC hPath hFresh hIndependent hLowerFDD'
  have hYFib := Measure.ae_ae_of_ae_comp (hν ▸ hY)
  have hOut : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (C x) (Z z₀) (Λ x) J ∧
      (∀ᵐ f ∂C x, ∀ t, (f t).1.1 ∈ (Xset : Set _)) := by
    filter_upwards [hSys,hYFib] with x hx hy
    obtain ⟨hB,hInd,U,hU,hL,hFDD⟩ := hx
    have hFDD' : HasMarkovFiniteDimensionalLaws (C x) U.lower ((Λ x).map liveYProjection) M := by
      simpa only [hYP] using hFDD
    obtain ⟨hD,hGeom⟩ := suppliedUnequalDoob_fibre_markovFDD_of_nonregular_BC
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise
      hh hPos hEigen hNorm x z₀ U M J hLowerK hJointK hFDD'
    have hp : ∀ᵐ f ∂C x, ∀ t, (U.lower t f).val = (f t).1.2 := by
      filter_upwards [hy] with f hf t
      rw [hL]
      exact observationIn_coe_of_mem _ _ _ (hf t)
    refine ⟨hD.congr_observations (fun t => ?_),hGeom.mono (fun f hf t => ?_)⟩
    · filter_upwards [hp] with f he
      simp only [SuppliedTransformedSystem.observation,hU,he]
    · rw [← show U.upper t f = (f t).1.1 from congrFun (congrFun hU t) f]
      exact (hf t).1
  have hZ (t : ℝ≥0) : Measurable (Z z₀ t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_unequalInterlacing (n+1)) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨?_,?_⟩
  · nth_rewrite 1 [hν]
    exact hasMarkovFiniteDimensionalLaws_initialMixture (μ.map (label x₀)) C Λ
      (Z z₀) hZ J (hOut.mono fun _ hx => hx.1)
  · have he := (⟨fun v : Val => v.1.1,continuous_fst.comp continuous_fst⟩ :
        C(Val,Fin (n+2) → ℝ)).continuous_postcomp (X := ℝ≥0)
    have hp : MeasurableSet {f : Path | ∀ t, (f t).1.1 ∈ (Xset : Set _)} :=
      he.measurable (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_interiorStrictChamber R.isOpen (n+2)).isLocallyClosed)
    have hFinal := Measure.ae_comp_of_ae_ae hp (hOut.mono fun _ hx => hx.2)
    simpa only [← hν] using hFinal

include hc in
/-- The lower-path premise of the arbitrary-upper-start theorem follows
from the actual lower Markov law and the forward and reverse initial
Gibbs readouts. The literal dual-speed density supplies a common
dominating measure, so there is one full set of upper starts for all
lower finite-dimensional laws. -/
theorem normalizedUnequal_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → YP) (hPath : Measurable path)
    (x : Ω → Xset) (y₀ : Yset) (M : MarkovTransitionFamily Yset)
    (hh : Measurable h) (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (hMarkov : HasNaturalMarkovProperty (μ.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) M)
    (rev : Kernel Yset Xset) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) x
      ((Λ).map liveYProjection) μ)
    (hReverse : HasCondDistrib x path
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    ∃ C : Kernel Xset YP, IsMarkovKernel C ∧ HasCondDistrib path x C μ ∧
      ∀ᵐ z ∂μ.map x, HasMarkovFiniteDimensionalLaws (C z)
        (fun t f => observationIn y₀ id (f t)) ((Λ z).map liveYProjection) M := by
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  let _ : IsMarkovKernel Λ :=
    isMarkovKernel_normalizedLink L (hh.comp measurable_liveYProjection) hNorm
  let _ : IsMarkovKernel ((Λ).map liveYProjection) :=
    Kernel.IsMarkovKernel.map Λ measurable_liveYProjection
  have hZ (t : ℝ≥0) : StronglyMeasurable (fun f : YP => observationIn y₀ id (f t)) :=
    ((measurable_observationIn
      (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  obtain ⟨base,hσ,hDom⟩ := exists_sigmaFinite_domination_normalizedPhysicalWeightedFibre
    R.isOpen (isClosed_unequalInterlacing (n+1)) speed
    (measurable_actualPhysicalDualSpeed R hc k) hfSpeed hPair
  let _ := hσ
  have hD : ∀ᵐ z ∂μ.map x, ((Λ).map liveYProjection) z ≪ base := by
    filter_upwards with z
    rw [Kernel.map_apply _ measurable_liveYProjection]
    exact hDom z
  obtain ⟨C,hC,hLaw,hFDD⟩ := exists_condDistrib_markov_path_given_initial_label_of_dominated_link
    μ path hPath.aemeasurable x (fun t f => observationIn y₀ id (f t)) hZ M hMarkov
    ((Λ).map liveYProjection) rev hLink hReverse base hD
  refine ⟨C,hC,hLaw,?_⟩
  filter_upwards [hFDD] with z hz
  rwa [Kernel.map_apply _ measurable_liveYProjection] at hz

end InterlacingDiffusions.Stochastic.ScalarStartLaw
