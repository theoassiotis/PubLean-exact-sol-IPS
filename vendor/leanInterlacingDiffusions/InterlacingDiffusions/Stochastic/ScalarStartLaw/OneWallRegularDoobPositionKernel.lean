module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFixedStart

/-! Measurable mixtures of the continuous positions of the actual regular-wall
SDER under its lower-coordinate Doob transform. -/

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

local notation "J" => Fin (n+2) ⊕ Fin (n+1)
local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => actualOneWallUnequalSemigroupKernel (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

private theorem markovTransitionFamily_eq_of_kernel_eq
    {E : Type*} [MeasurableSpace E] {M N : MarkovTransitionFamily E}
    (h : ∀ s t, M.kernel s t = N.kernel s t) : M = N := by
  cases M with | mk k _ _ _ =>
  cases N with | mk l _ _ _ =>
  have hk : k = l := funext fun s => funext fun t => h s t
  cases hk
  rfl

/-- The set of continuous paths that stay in a locally closed carrier at
all times is measurable, including when the carrier is half-closed. -/
theorem measurableSet_continuousPath_all_time_mem
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] {S : Set E}
    (hS : IsLocallyClosed S) :
    MeasurableSet {f : C(ℝ≥0,E) | ∀ t : ℝ≥0, f t ∈ S} := by
  obtain ⟨U,Z,hU,hZ,hS⟩ := hS
  have he : {f : C(ℝ≥0,E) | ∀ t : ℝ≥0, f t ∈ S} =
      (⋂ n : ℕ, {f : C(ℝ≥0,E) | MapsTo f (Iic (n : ℝ≥0)) U}) ∩
      {f : C(ℝ≥0,E) | MapsTo f univ Z} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, hS, MapsTo, mem_univ,
      true_implies, mem_Iic]
    exact ⟨fun h => ⟨fun n t _ => (h t).1,fun t => (h t).2⟩,
      fun h t => ⟨h.1 ⌈t⌉₊ (Nat.le_ceil t),h.2 (x := t)⟩⟩
  rw [he]
  exact (MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_horizon n) hU).measurableSet).inter
    (ContinuousMap.isClosed_setOfPred_mapsTo hZ univ).measurableSet

include hSigma huv q₀ in
/-- The Doob position laws of the actual regular-wall SDER form a
probability kernel on continuous paths, with the displayed block-kernel
transitions at every starting point of the half-closed chamber. -/
theorem exists_actualOneWallUnequalDoobPositionKernel
    (z₀ : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      actualOneWallUnequalSemigroupKernel_isFinite_forDoob X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma d
    ∃ (Path : Kernel Live C(ℝ≥0,A)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel Path ∧
      (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
      ∀ z : Live, (∀ᵐ f ∂Path z, ∀ t : ℝ≥0, f t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (Path z) (fun t f => observationIn z₀ id (f t))
          (Measure.dirac z) M := by
  choose ν hν hPhysical M hM hFDD using fun z =>
    exists_actualOneWallUnequalDoobPositionLaw X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma z₀ z h hh hPosFin η hη₀ hη hηAdd hEigen
  let _ (z : Live) : IsProbabilityMeasure (ν z) := hν z
  have he (z : Live) : M z = M z₀ :=
    markovTransitionFamily_eq_of_kernel_eq fun s t => (hM z s t).trans (hM z₀ s t).symm
  have hFDD₀ (z : Live) :
      HasMarkovFiniteDimensionalLaws (ν z) (fun t f => observationIn z₀ id (f t))
        (Measure.dirac z) (M z₀) := he z ▸ hFDD z
  have hS : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak
      R.isOpen (isClosed_unequalInterlacing (n+1))
  have hMeas := measurable_continuousPathLaw_of_markov hS z₀ ν id measurable_id (M z₀) hPhysical hFDD₀
  exact ⟨⟨ν,hMeas⟩,M z₀,⟨hν⟩,hM z₀,fun z => ⟨hPhysical z,hFDD₀ z⟩⟩

include hSigma huv q₀ in
/-- Mixtures of the actual regular-wall Doob processes have the same
exact joint transitions and trajectories in the physical carrier. -/
theorem exists_actualOneWallUnequalDoobPositionMixture
    (z₀ : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (μ : Measure Live) [IsProbabilityMeasure μ] :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      actualOneWallUnequalSemigroupKernel_isFinite_forDoob X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma d
    ∃ (ν : Measure C(ℝ≥0,A)) (M : MarkovTransitionFamily Live),
      IsProbabilityMeasure ν ∧
      (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ Live) ∧
      HasMarkovFiniteDimensionalLaws ν (fun t f => observationIn z₀ id (f t)) μ M := by
  obtain ⟨Path,M,hPath,hM,hFDD⟩ :=
    exists_actualOneWallUnequalDoobPositionKernel X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma z₀ h hh hPosFin η hη₀ hη hηAdd hEigen
  let _ : IsMarkovKernel Path := hPath
  let ν := Path ∘ₘ μ
  refine ⟨ν,M,inferInstance,hM,?_,?_⟩
  · have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
    have hS : IsLocallyClosed (Live : Set A) :=
      interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
        (isLocallyClosed_oneWall_physicalSpace W hSide) R.isOpen.isLocallyClosed
    rw [ae_iff]
    change ν {f : C(ℝ≥0,A) | ∀ t : ℝ≥0, f t ∈ Live}ᶜ = 0
    change (μ.bind Path) {f : C(ℝ≥0,A) | ∀ t : ℝ≥0, f t ∈ Live}ᶜ = 0
    rw [Measure.bind_apply (measurableSet_continuousPath_all_time_mem hS).compl Path.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z => ae_iff.mp (hFDD z).1)
  · have hS : MeasurableSet (Live : Set A) :=
      OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen (isClosed_unequalInterlacing (n+1))
    have h := continuousPath_mixture_markovFDD hS z₀ Path id measurable_id M Path.measurable
      (fun z => (hFDD z).2) μ
    rwa [Measure.map_id] at h

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
