module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFixedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoobSemigroup

/-! Actual elapsed-time transition families used by the arbitrary-start
regular-wall coupling, with semigroup obligations proved by source kernels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Pair" => (XA × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "Lw" => actualTwoRegularInteriorWeightedFibreKernel a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η rate t) (H h))
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat

def twoRegularElapsedTransitionFamily {T : Type*} [MeasurableSpace T]
    (U : ℝ≥0 → Kernel T T)
    (hU : U 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (U t)) ∧
      ∀ s t, U (s+t) = U t ∘ₖ U s) : MarkovTransitionFamily T where
  kernel s t := U (t-s)
  markov s t := hU.2.1 _
  identity s := by rw [tsub_self,hU.1]
  composition s t r hst htr := by
    rw [← hU.2.2,add_comm,tsub_add_tsub_cancel htr hst]

/-- The actual lower dual Doob transition family. -/
def actualTwoRegularLowerDoobTransition (rate : ℝ) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y) : MarkovTransitionFamily Y :=
  twoRegularElapsedTransitionFamily (fun t => Pd t (η rate t) h)
    (actualFellerKMDoobKernel_semigroup G Rd hNull₀ hc hkhat (η rate) h hh hPosFin
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen)

/-- The literal unequal joint two-wall Doob transition family. -/
def actualTwoRegularJointDoobTransition
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y) : MarkovTransitionFamily Live :=
  twoRegularElapsedTransitionFamily (fun t => Qh t (η rate t) h)
    (F₀.actualTwoRegularUnequalYDoobKernel_semigroup hlu hNull₀ Lb hb R Dₗ Dᵤ G hc rate h hh hPosFin hEigen)

/-- The actual upper observation transition family, normalized by its
literal positive finite source fibre integral. -/
def actualTwoRegularUpperDoobTransition (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) : MarkovTransitionFamily Xi :=
  twoRegularElapsedTransitionFamily (fun t => Ph t rate h)
    (F₀.actualTwoRegularUnequalUpperDoobKernel_semigroup hlu hNull₀ Lb hb R G hc rate h hh hEigen hH)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
