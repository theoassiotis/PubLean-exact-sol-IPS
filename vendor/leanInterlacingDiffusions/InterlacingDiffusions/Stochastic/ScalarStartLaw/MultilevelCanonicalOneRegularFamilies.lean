module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout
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

/-- The actual elapsed killed-dual Doob transition family. -/
def actualOneRegularLowerDoobTransitionFamily
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y) : MarkovTransitionFamily Y :=
  elapsedTransitionFamily (fun t => Pd t (eff rate t) h)
    (actualFellerKMDoobKernel_semigroup Y₀ R.dual hNull₀ hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (eff rate) h hh hPosFin
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen)

/-- The actual elapsed one-regular joint block Doob transition family on
the physical half-closed pair carrier, including the reflecting endpoint. -/
def actualOneRegularJointDoobTransitionFamily
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y) : MarkovTransitionFamily Live :=
  elapsedTransitionFamily (fun t => Qh t (eff rate t) h)
    (X₀.actualOneWallUnequalYDoobKernel_semigroup Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma rate h hh hPosFin hEigen)

/-- The actual elapsed upper Doob transition family, normalized by the
literal finite positive one-wall fibre integral. -/
def actualOneRegularUpperDoobTransitionFamily
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) : MarkovTransitionFamily Xi :=
  elapsedTransitionFamily (fun t => Ph t rate h)
    (X₀.actualOneWallUnequalUpperDoobKernel_semigroup Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma rate h hh hEigen hH)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
