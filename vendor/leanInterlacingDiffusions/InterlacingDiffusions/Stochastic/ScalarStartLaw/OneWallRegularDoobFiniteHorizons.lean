module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! Coherent lower-coordinate Doob tilts on the original random-start
regular-wall SDER, preserving the upper Brownian family and pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber I (n+2)) (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen h
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen h
local notation "hf" => (h ∘ (liveYProjection : Live → Y))
local notation "η" => fellerDoobEigenvalue rate
local notation "μf" => oneWallInitialFibreMeasure
  (wall := wall) (a := a) (b := b) (c := c) (k := k) x R.ordConnected R.isOpen h
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include hB hBi q₀ huv hSigma in
/-- Every actual finite-horizon lower Doob tilt retains the literal
normalized initial law and the same upper drivers. Both original physical
regulators are used in the tilted equations on the same basis. -/
theorem actualOneWallUnequalDoobFiniteHorizons
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞) :
    let μ : Measure (StrictUnequalInitialFibre x) := μf
    let Pj := (Measure.prod μ P).completion
    let Ξ := InitialProductSpace μ P
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
    let BL := B ∘ Sum.inr
    let ℱl := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration BL (fun i => hBm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
    let z₀ : Live := regularStrictFibrePair (wall := wall) x R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_oneWallInitialFibreMeasure (W := W) x R D hc hk h hh hH
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∃ C : RegularUnequalCouplingBasis Pj ℱj ℱl XB a b isLower wall x (fun ω => ω.1.val) K,
      let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime hf η T
      Pj.map (liveCarrierPath z₀ C.observation 0) = Λ x ∧
      (∀ s T : ℝ≥0, s ≤ T → ∀ A, MeasurableSet[ℱj s] A → Q T A = Q s A) ∧
      ∀ T : ℝ≥0,
        ∃ (hQ : IsProbabilityMeasure (Q T))
          (tilt : BrownianVectorTilt Pj (Q T) XB (initialDriverInput BL) ℱj),
          letI := hQ
          (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < C.lifetime ω) ∧
          iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
          IndepFun (fun ω t i => XB i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
          ∃ A : ReflectedContactHorizon (Q T) tilt.brownian ℱj tilt.adapted
            tilt.coordinate_increment_indep a b
            (oneWallLowerContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall)
            (oneWallUpperContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall)
            C.observation T, A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
  intro μ Pj Ξ ℱj BL ℱl XB z₀
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_oneWallInitialFibreMeasure
    (W := W) x R D hc hk h hh hH
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  obtain ⟨C⟩ := exists_regularUnequalProductCouplingBasis X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma P B hB hBm hBi x μ Ly hyb
  let Z := C.observation
  let τ := C.lifetime
  let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const C.lifetime_isStoppingTime.measurable'
  have hCar : MeasurableSet (Live : Set ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      (unequalInitialWeak (n+1)) R.isOpen (isClosed_unequalInterlacing (n+1))
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hCar z₀ Z t (C.adapted t).measurable
  have hInitial := oneWallFibreProduct_initialMap (W := W) x R D hc hk h hh P z₀ Z C.initial
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    X₀.actualOneWallUnequalSemigroupKernel_isFinite Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma t
  have hPairEigen (t : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂K t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (K t) (Kdual t)
      (X₀.actualOneWallUnequalSemigroupKernel_project_y Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hSigma t) hh (hEigen t) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma
  have hHm : Measurable hf := hh.comp measurable_liveYProjection
  have hHf (z : Live) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  have hCoherent := nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt
    K hf hHm hHf η (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
    hPairEigen (C.killed z₀)
  refine ⟨C,hInitial,hCoherent,?_⟩
  intro T
  have hProb : IsProbabilityMeasure (Q T) :=
    (nnrealKilledRandomInitialDoobMeasure_finite_laws Pj z₀ Z τ ℱj hτ hAdapt K hK₀ hKadd
      hf hHm hHf η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos T).1
  let _ : IsProbabilityMeasure (Q T) := hProb
  have hTilt := initialProductComplete_driverTilt_randomInitialKilledDoob μ P B hB hBm hBi
    R.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
    C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
    (Eventually.of_forall fun _ _ _ => rfl) h hh η T hProb
  have hUpperIndependent := hTilt.iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ P (B ∘ Sum.inl)
      (fun i => hBm (.inl i)) (hBi.precomp Sum.inl_injective))
  have hLowerIndependent := hTilt.indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable)
    (initialProductComplete_driverFiltration_le_input μ P BL (fun i => hBm (.inr i)))
  have hSurv : ∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T (hτ T)).mono
      fun _ h => h T le_rfl
  exact ⟨hProb,hTilt,hSurv,hUpperIndependent,hLowerIndependent,
    C.reflected (Q T) hTilt.brownian hTilt.adapted hTilt.coordinate_increment_indep
      hTilt.absolutelyContinuous T hSurv⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
