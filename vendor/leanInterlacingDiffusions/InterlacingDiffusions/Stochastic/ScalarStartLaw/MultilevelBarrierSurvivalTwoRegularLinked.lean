module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvivalTwoRegular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularNormalizedFibreReadout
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
open ScalarTwoRegularSiegmundFamily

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


local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n

include F₀ hlu Lb hb R Dₗ Dᵤ in
/-- Construct the lower continuous reference from the actual normalized
joint link mixed against an arbitrary upper initial probability. -/
theorem exists_twoRegularLinkedLowerBarrierReference
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hNorm : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : Measure Xi) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h) :
    ∃ Q : Measure C(ℝ≥0,Fin (n+1) → ℝ), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (Y : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t))
        (((Λ h).map liveYProjection) ∘ₘ ν) M := by
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hNorm
  obtain ⟨Q,hQ,hSurv,hFDD⟩ := exists_twoRegularLowerBarrierReference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    z₀ y₀ rate h hh hPos hEigen ((Λ h) ∘ₘ ν) M hM
  refine ⟨Q,hQ,hSurv,?_⟩
  rwa [Measure.map_comp ν (Λ h) measurable_liveYProjection] at hFDD

include F₀ hlu Lb hb R Dₗ Dᵤ in
/-- compatibility with the literal linked lower initial law
implies actual all-time interior survival of the supplied continuous row. -/
theorem ae_barrier_interior_twoRegular_of_linked_initial_law
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hNorm : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : Measure Xi) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (ξ : Measure Y) (hξ : ξ = ((Λ h).map liveYProjection) ∘ₘ ν)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → C(ℝ≥0,Fin (n+1) → ℝ)) (hF : Measurable F)
    (Z : ℝ≥0 → Ω → Y)
    (hPhysical : ∀ t, Subtype.val ∘ Z t =ᵐ[μ] fun ω => F ω t)
    (hActual : HasMarkovFiniteDimensionalLaws μ Z ξ M) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, F ω t ∈ (Y : Set _) := by
  obtain ⟨Q,hQ,hSurv,hRef⟩ := exists_twoRegularLinkedLowerBarrierReference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    z₀ y₀ rate h hh hPos hEigen hNorm ν M hM
  let : IsProbabilityMeasure Q := hQ
  rw [hξ] at hActual
  exact ae_barrier_interior_of_compatible_markov_laws isOpen_Ioo μ F hF Q y₀ Z hPhysical
    (((Λ h).map liveYProjection) ∘ₘ ν) M hActual hRef hSurv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
