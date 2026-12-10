module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
import Mathlib.Tactic

/-! An actual all-time interior lower reference from the one-regular Doob
position mixture, for an arbitrary initial pair law. Both wall orientations
are retained. No survival of the supplied barrier is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallRegularTwoLevelStage ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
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
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

include X₀ D L hb hρ hNoise q₀ huv hSigma in
/-- The reference is constructed from the actual one-wall pair position
mixture and its checked lower Doob projection. The initial pair law is
arbitrary, including any normalized Gibbs-link mixture. -/
theorem exists_oneRegularLowerBarrierReference
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (μ₀ : Measure Live) [IsProbabilityMeasure μ₀]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h) :
    ∃ Q : Measure C(ℝ≥0,Fin (n+1) → ℝ), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (Y : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t))
        (μ₀.map liveYProjection) M := by
  obtain ⟨ν,J,hν,hJ,hLive,hFDD⟩ :=
    exists_actualOneWallUnequalDoobPositionMixture X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma z₀ h hh hPos (fellerDoobEigenvalue rate)
      (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hEigen μ₀
  let : IsProbabilityMeasure ν := hν
  have hS : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak
      R.isOpen (isClosed_unequalInterlacing (n+1))
  have hp (s t : ℝ≥0) (hst : s ≤ t) :
      Kernel.deterministic (liveYProjection : Live → Y) measurable_liveYProjection ∘ₖ J.kernel s t =
        M.kernel s t ∘ₖ Kernel.deterministic liveYProjection measurable_liveYProjection := by
    rw [hJ,hM s t hst]
    exact (X₀.actualOneWallUnequalYDoobKernel_projection Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma (t-s) rate h hh hPos (hEigen (t-s))).2.2
  exact exists_lowerContinuousReference_of_pairLaw hS z₀ R.isOpen y₀
    Prod.snd continuous_snd liveYProjection measurable_liveYProjection (fun _ => rfl)
    ν hLive μ₀ J hFDD M hp

include X₀ D L hb hρ hNoise q₀ huv hSigma in
/-- compatibility (34), encoded by the literal lower kernel
identity, transfers all-time interior survival to the actual continuous
barrier. Its physical membership is required only at deterministic times. -/
theorem ae_barrier_interior_oneRegular_of_compatible_law
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (μ₀ : Measure Live) [IsProbabilityMeasure μ₀]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → C(ℝ≥0,Fin (n+1) → ℝ)) (hF : Measurable F)
    (Z : ℝ≥0 → Ω → Y)
    (hPhysical : ∀ t, Subtype.val ∘ Z t =ᵐ[μ] fun ω => F ω t)
    (hActual : HasMarkovFiniteDimensionalLaws μ Z (μ₀.map liveYProjection) M) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, F ω t ∈ (Y : Set _) := by
  obtain ⟨Q,hQ,hSurv,hRef⟩ := exists_oneRegularLowerBarrierReference X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma z₀ y₀ rate h hh hPos hEigen μ₀ M hM
  let : IsProbabilityMeasure Q := hQ
  exact ae_barrier_interior_of_compatible_markov_laws R.isOpen μ F hF Q y₀ Z hPhysical
    (μ₀.map liveYProjection) M hActual hRef hSurv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
