module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob
import Mathlib.Tactic

/-! An actual all-time interior lower reference from the two-regular Doob
position mixture, for an arbitrary initial pair law. Both physical walls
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
open TwoRegularJointStage ContinuousPathHorizon
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet dualInteriorRegular)

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u) {n : ℕ}

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Rd" => dualInteriorRegular (E := E)
local notation "kd" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc kd
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc kd

include F₀ hlu Lb hb R Dₗ Dᵤ in
/-- The reference is constructed from the actual two-wall pair position
mixture and its checked lower Doob projection. The initial pair law is
arbitrary, including any normalized Gibbs-link mixture. -/
theorem exists_twoRegularLowerBarrierReference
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
    exists_actualTwoRegularUnequalDoobPositionMixture F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc z₀ h hh hPos (fellerDoobEigenvalue rate)
      (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hEigen μ₀
  let : IsProbabilityMeasure ν := hν
  have hS : MeasurableSet (Live : Set A) :=
    ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularBlockLiveCarrier _
      (isClosed_unequalInterlacing (n+1))
  have hp (s t : ℝ≥0) (hst : s ≤ t) :
      Kernel.deterministic (liveYProjection : Live → Y) measurable_liveYProjection ∘ₖ J.kernel s t =
        M.kernel s t ∘ₖ Kernel.deterministic liveYProjection measurable_liveYProjection := by
    rw [hJ,hM s t hst]
    exact (F₀.actualTwoRegularUnequalYDoobKernel_projection hlu hNull₀ Lb hb R G hc (t-s) rate h hh hPos (hEigen (t-s))).2.2
  exact exists_lowerContinuousReference_of_pairLaw hS z₀ isOpen_Ioo y₀
    Prod.snd continuous_snd liveYProjection measurable_liveYProjection (fun _ => rfl)
    ν hLive μ₀ J hFDD M hp

include F₀ hlu Lb hb R Dₗ Dᵤ in
/-- compatibility (34), encoded by the literal lower kernel
identity, transfers all-time interior survival to the actual continuous
barrier. Its physical membership is required only at deterministic times. -/
theorem ae_barrier_interior_twoRegular_of_compatible_law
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
  obtain ⟨Q,hQ,hSurv,hRef⟩ := exists_twoRegularLowerBarrierReference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc z₀ y₀ rate h hh hPos hEigen μ₀ M hM
  let : IsProbabilityMeasure Q := hQ
  exact ae_barrier_interior_of_compatible_markov_laws isOpen_Ioo μ F hF Q y₀ Z hPhysical
    (μ₀.map liveYProjection) M hActual hRef hSurv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
