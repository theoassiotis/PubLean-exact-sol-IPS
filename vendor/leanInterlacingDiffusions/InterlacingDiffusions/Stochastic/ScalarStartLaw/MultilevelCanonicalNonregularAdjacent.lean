module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelArrayLaw
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.TwoLevelSourceSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! Actual normalized nonregular adjacent-pair data for the multilevel
source induction. All joint-link support and intertwining obligations
are proved from the literal source kernels. -/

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

local notation "Rows" => fun m : ℕ => interiorStrictChamber I (m+1)
local notation "Ph" => fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H

/-- The literal normalized nonregular joint law gives the uniform adjacent
array interface, with actual support and source intertwining (27). -/
def actualNonregular_adjacentPairData_of_markovFDD
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ m, ℝ≥0 → Ω → Rows m) (hX : ∀ m t, StronglyMeasurable (X m t))
    (P : ∀ m, MarkovTransitionFamily (Rows m))
    (x₀ : Xset) (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t*h y)
    (hNorm : ∀ x : Xset, 0 < H x ∧ H x < ∞)
    (raw : ℝ≥0 → Ω → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, StronglyMeasurable (Z t))
    (J : MarkovTransitionFamily S)
    (hJointK : ∀ s t, J.kernel s t = actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk
      hv hLower hUpper (t-s) (η (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (P (n+1)).kernel s t = Ph (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ μ.map (X (n+1) 0)) J)
    (hObsPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[μ] raw t)
    (hUp : ∀ t, (fun ω => (raw t ω).1) =ᵐ[μ] fun ω => (X (n+1) t ω).val)
    (hLow : ∀ t, (fun ω => (raw t ω).2) =ᵐ[μ] fun ω => (X n t ω).val) :
    Multilevel.AdjacentPairData μ X P n ((Λ).map (liveYProjection : S → Yset)) S := by
  letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  letI : IsMarkovKernel Λ := isMarkovKernel_normalizedLink L (hh.comp measurable_liveYProjection) hNorm
  refine {
    obs := Z
    obs_measurable := fun t => (hZ t).measurable
    upper := physicalUpperProjection x₀
    upper_measurable := measurable_physicalUpperProjection R.isOpen x₀
    upper_eq := ?_
    lower := liveYProjection
    lower_measurable := measurable_liveYProjection
    lower_eq := ?_
    transition := J
    jointLink := Λ
    link_markov := inferInstance
    lower_link := rfl
    support := fun x => ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen
      (isClosed_unequalInterlacing (n+1)) (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
      (hh.comp measurable_liveYProjection) x₀ x
    intertwining := ?_
    law := hFDD }
  · intro t
    filter_upwards [hObsPair t,hUp t] with ω hp hu
    apply Subtype.ext
    have hz : (Z t ω).val.1 ∈ (Xset : Set _) := by
      rw [congrArg Prod.fst hp,hu]
      exact (X (n+1) t ω).property
    exact (physicalUpperProjection_eq_of_mem x₀ (Z t ω) hz).trans
      ((congrArg Prod.fst hp).trans hu)
  · intro t
    filter_upwards [hObsPair t,hLow t] with ω hp hl
    exact Subtype.ext ((congrArg Prod.snd hp).trans hl)
  · intro s t hst
    rw [hUpperK s t hst,hJointK s t]
    exact (actualFellerUnequalWeightedDoob_intertwining F₀ G₀ R hNull hc hk
      hv hLower hUpper (t-s) rate h hh hPos (hEigen (t-s)) hNorm).2.2.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
