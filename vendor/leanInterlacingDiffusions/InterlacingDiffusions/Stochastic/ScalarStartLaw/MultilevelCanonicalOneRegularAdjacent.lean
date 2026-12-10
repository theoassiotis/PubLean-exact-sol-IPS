module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularActualLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelArrayLaw
public import InterlacingDiffusions.Kernel.HistoryConditionalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedUpperPaths
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! Upper and lower observations of the actual regular-wall joint Doob
finite-dimensional laws on the original sample space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue

local notation "Rows" => fun m : ℕ => interiorStrictChamber I (m+1)

/-- The actual physical one-regular joint law supplies the array induction
interface. The upper row is observed on its interior carrier only at fixed
times, while the joint carrier retains the regular reflecting endpoint. -/
def actualOneRegular_adjacentPairData_of_markovFDD
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ m, ℝ≥0 → Ω → Rows m) (hX : ∀ m t, StronglyMeasurable (X m t))
    (P : ∀ m, MarkovTransitionFamily (Rows m))
    (x₀ : Xi) (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (raw : ℝ≥0 → Ω → A) (Z : ℝ≥0 → Ω → Live)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (J : MarkovTransitionFamily Live)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (eff rate (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (P (n+1)).kernel s t = Ph (t-s) rate h)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ((Λ h) ∘ₘ μ.map (X (n+1) 0)) J)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[μ] raw t)
    (hUpper : ∀ t, (fun ω => (raw t ω).1) =ᵐ[μ] fun ω => (X (n+1) t ω).val)
    (hLower : ∀ t, (fun ω => (raw t ω).2) =ᵐ[μ] fun ω => (X n t ω).val) :
    Multilevel.AdjacentPairData μ X P n ((Λ h).map (liveYProjection : Live → Y)) Live := by
  letI : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  refine {
    obs := Z
    obs_measurable := fun t => (hZ t).measurable
    upper := regularInteriorUpperObservation (wall := wall) x₀
    upper_measurable := measurable_regularInteriorUpperObservation R.isOpen x₀
    upper_eq := ?_
    lower := liveYProjection
    lower_measurable := measurable_liveYProjection
    lower_eq := ?_
    transition := J
    jointLink := Λ h
    link_markov := inferInstance
    lower_link := rfl
    support := fun x => ae_actualOneWallUnequalNormalizedLink_projection R.isOpen
      (measurable_actualPhysicalDualSpeed R hc k) h hh x₀ x
    intertwining := ?_
    law := hFDD }
  · intro t
    filter_upwards [hPair t,hUpper t] with ω hp hu
    apply Subtype.ext
    have hz : (Z t ω).val.1 ∈ (Xi : Set XA) := by
      rw [congrArg Prod.fst hp,hu]
      exact (X (n+1) t ω).property
    exact (regularInteriorUpperObservation_eq_of_mem x₀ (Z t ω) hz).trans
      ((congrArg Prod.fst hp).trans hu)
  · intro t
    filter_upwards [hPair t,hLower t] with ω hp hl
    exact Subtype.ext ((congrArg Prod.snd hp).trans hl)
  · intro s t hst
    rw [hUpperK s t hst,hJointK s t]
    exact (X₀.actualOneWallUnequalUpperWeightedDoob_intertwining Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hSigma rate h hh hPosFin hEigen hH (t-s)).2.2.2

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
