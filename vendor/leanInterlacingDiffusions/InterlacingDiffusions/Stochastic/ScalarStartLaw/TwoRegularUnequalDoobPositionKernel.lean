module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobFixedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The actual two-wall joint Doob positions form a measurable kernel
on continuous paths and can be mixed over the original live carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet dualInteriorRegular)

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
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "Pair" => ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Q" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc
  (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))

private theorem markovTransitionFamily_eq_of_kernel_eq
    {T : Type*} [MeasurableSpace T] {M N : MarkovTransitionFamily T}
    (h : ∀ s t, M.kernel s t = N.kernel s t) : M = N := by
  cases M with | mk k _ _ _ =>
  cases N with | mk j _ _ _ =>
  have hk : k = j := funext fun s => funext fun t => h s t
  cases hk
  rfl

include Dₗ Dᵤ in
/-- The genuine deterministic-start laws may be chosen as one Markov
kernel on continuous positions, with identical transition at every start. -/
theorem exists_actualTwoRegularUnequalDoobPositionKernel
    (z₀ : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      F₀.actualTwoRegularUnequalSemigroupKernel_isFinite hlu hNull₀ Lb hb R G hc d
    ∃ (Path : Kernel Live C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel Path ∧
      (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
      ∀ z : Live, (∀ᵐ f ∂Path z, ∀ t : ℝ≥0, f t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (Path z) (fun t f => observationIn z₀ id (f t))
          (Measure.dirac z) M := by
  choose ν hν hPhysical M hM hFDD using fun z =>
    exists_actualTwoRegularUnequalDoobPositionLaw F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      z₀ z h hh hPosFin η hη₀ hη hηAdd hEigen
  let _ (z : Live) : IsProbabilityMeasure (ν z) := hν z
  have he (z : Live) : M z = M z₀ :=
    markovTransitionFamily_eq_of_kernel_eq fun s t => (hM z s t).trans (hM z₀ s t).symm
  have hFDD₀ (z : Live) :
      HasMarkovFiniteDimensionalLaws (ν z) (fun t f => observationIn z₀ id (f t))
        (Measure.dirac z) (M z₀) := he z ▸ hFDD z
  have hS : MeasurableSet (Live : Set Pair) :=
    ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularBlockLiveCarrier _
      (isClosed_unequalInterlacing (n+1))
  have hMeas := measurable_continuousPathLaw_of_markov hS z₀ ν id measurable_id (M z₀) hPhysical hFDD₀
  exact ⟨⟨ν,hMeas⟩,M z₀,⟨hν⟩,hM z₀,fun z => ⟨hPhysical z,hFDD₀ z⟩⟩

include Dₗ Dᵤ in
/-- Mixtures of the genuine two-wall Doob processes have the same literal
joint transitions and simultaneous closed-primal/open-dual geometry. -/
theorem exists_actualTwoRegularUnequalDoobPositionMixture
    (z₀ : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (μ : Measure Live) [IsProbabilityMeasure μ] :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      F₀.actualTwoRegularUnequalSemigroupKernel_isFinite hlu hNull₀ Lb hb R G hc d
    ∃ (ν : Measure C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live),
      IsProbabilityMeasure ν ∧
      (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ Live) ∧
      HasMarkovFiniteDimensionalLaws ν (fun t f => observationIn z₀ id (f t)) μ M := by
  obtain ⟨Path,M,hPath,hM,hFDD⟩ := exists_actualTwoRegularUnequalDoobPositionKernel
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc z₀ h hh hPosFin η hη₀ hη hηAdd hEigen
  let _ : IsMarkovKernel Path := hPath
  let ν := Path ∘ₘ μ
  refine ⟨ν,M,inferInstance,hM,?_,?_⟩
  · have hS : IsLocallyClosed (Live : Set Pair) :=
      isLocallyClosed_twoRegularUnequalBlockLiveSet l u (n+1)
    rw [ae_iff]
    change (μ.bind Path) {f : C(ℝ≥0,Pair) | ∀ t : ℝ≥0, f t ∈ Live}ᶜ = 0
    rw [Measure.bind_apply (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS).compl
      Path.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z => ae_iff.mp (hFDD z).1)
  · have hS : MeasurableSet (Live : Set Pair) :=
      ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularBlockLiveCarrier _
        (isClosed_unequalInterlacing (n+1))
    have h := continuousPath_mixture_markovFDD hS z₀ Path id measurable_id M Path.measurable
      (fun z => (hFDD z).2) μ
    rwa [Measure.map_id] at h

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
