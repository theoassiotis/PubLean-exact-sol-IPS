module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! The actual nonregular ordinary unequal pair for arbitrary upper starts,
using genuine elapsed transition families and actual Gibbs lower-path input. -/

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
theorem canonicalNonregularDoob_randomUpper_actual_law_of_gibbs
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
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hLowerMarkov : HasNaturalMarkovProperty (μ.map (fun f : Path => canonicalReflectedLowerRow.comp f))
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable)
      (actualNonregularLowerDoobTransitionFamily G₀ R hNull hc hk rate h hh hPos hEigen))
    (rev : Kernel Yset Xset) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun f : Path => observationIn y₀ id (f 0).1.2) (label x₀)
      ((Λ).map liveYProjection) μ)
    (hReverse : HasCondDistrib (label x₀) (fun f : Path => canonicalReflectedLowerRow.comp f)
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) (Λ ∘ₘ μ.map (label x₀))
      (actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
        Lb K hb hρ hNoise hh hPos hEigen) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ (Xset : Set _)) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I ∧ (Z z₀ t f).val = (f t).1) := by
  let M := actualNonregularLowerDoobTransitionFamily G₀ R hNull hc hk rate h hh hPos hEigen
  let J := actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen
  have hm : Measurable (fun f : Path => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := ℝ≥0)).measurable
  obtain ⟨κ,hκ,hPath,hLowerFDD⟩ := normalizedUnequal_lowerPath_markovFDD_of_gibbs R hc h μ
    (fun f : Path => canonicalReflectedLowerRow.comp f) hm (label x₀) y₀ M hh hNorm
    hLowerMarkov rev hLink hReverse
  letI := hκ
  obtain ⟨hFDD,hUpperLive⟩ := canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
    μ hSDER x₀ y₀ z₀ hInitial hY hInc κ hPath hFresh hIndependent M J
    (fun _ _ _ => rfl) (fun _ _ => rfl) hLowerFDD
  refine ⟨hFDD,hUpperLive,?_⟩
  filter_upwards [hUpperLive,hY,hInc] with f hX hfY hi t
  have hPhys : (f t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I :=
    ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ (hi t).1 (hi t).2,
      (hfY t).1,(hX t).2,(hfY t).2⟩
  exact ⟨hPhys,observationIn_coe_of_mem z₀ id _ hPhys⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
