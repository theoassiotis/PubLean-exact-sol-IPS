module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoobSemigroup
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! Coherent finite-horizon lower-coordinate Doob tilts for the actual
two-wall reference process, with the original upper drivers and pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily

section Basis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- Reference data on the original joint and autonomous lower filtrations. -/
structure TwoRegularUnequalCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (l u : ℝ)
    (x : interiorStrictChamber (Ioo l u) (n+2)) (y : Ω → Fin (n+1) → ℝ)
    (K : ℝ≥0 → Kernel (twoRegularUnequalBlockLiveSet l u (n+1))
      (twoRegularUnequalBlockLiveSet l u (n+1))) where
  observation : ℝ≥0 → Ω → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x.val,y ω)
  adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱY (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱY lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ᵐ ω ∂P, 0 < lifetime ω
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  regulator_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousOn (fun u => lowerPush u ω) (Iic t) ∧ ContinuousOn (fun u => upperPush u ω) (Iic t)
  live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ twoRegularUnequalBlockLiveSet l u (n+1)
  killed : ∀ z₀ : twoRegularUnequalBlockLiveSet l u (n+1), ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedContactHorizon Q hB ℱ hBa hind a b
      (twoRegularLowerContactGap (InterlacingWallIndices.unequal (n+1)) l)
      (twoRegularUpperContactGap (InterlacingWallIndices.unequal (n+1)) u) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

end Basis

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E)
  (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ) (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)


local notation "Interior" => Ioo l u
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n h
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n h
local notation "hf" => (h ∘ (liveYProjection : Live → Y))
local notation "η" => fellerDoobEigenvalue rate
local notation "μ" => twoRegularInitialFibreMeasure a b c x h
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc
  (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "K" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => ((μ).prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
local notation "BL" => B ∘ Sum.inr
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "XB" => (fun (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) => B (.inl i) t ω.2)
local notation "defaultPair" => twoRegularStrictFibrePair x (StrictUnequalInitialFibre.midpoint x)

section ProductFiniteHorizons

variable (μ₀ : Measure (StrictUnequalInitialFibre x)) [IsProbabilityMeasure μ₀]

local notation "Pj₁" => (μ₀.prod P).completion
local notation "Ξ₁" => InitialProductSpace μ₀ P
local notation "ℱj₁" => initialProductCompleteFiltration μ₀ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl₁" => initialProductCompleteFiltration μ₀ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "XB₁" => (fun (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ₁) => B (.inl i) t ω.2)

include hB hBi Dₗ Dᵤ in
/-- The actual two-wall Doob tilts on any probability law of the strict
initial fibre are consistent and retain the original drivers and pushes. -/
theorem actualTwoRegularUnequalDoobFiniteHorizons_of_product_reference
    (z₀ : Live)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (C : letI : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
         TwoRegularUnequalCouplingBasis Pj₁ ℱj₁ ℱl₁ XB₁ a b l u x (fun ω => ω.1.val) K) :
    letI : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
    let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj₁ z₀ C.observation C.lifetime hf η T
    (∀ s T : ℝ≥0, s ≤ T → ∀ A, MeasurableSet[ℱj₁ s] A → Q T A = Q s A) ∧
    ∀ T : ℝ≥0,
      ∃ (hQ : IsProbabilityMeasure (Q T))
        (tilt : BrownianVectorTilt Pj₁ (Q T) XB₁ (initialDriverInput BL) ℱj₁),
        letI := hQ
        (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < C.lifetime ω) ∧
        iIndepFun (fun i ω t => XB₁ i t ω) (Q T) ∧
        IndepFun (fun ω t i => XB₁ i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
        ∃ A : ReflectedContactHorizon (Q T) tilt.brownian ℱj₁ tilt.adapted
          tilt.coordinate_increment_indep a b
          (twoRegularLowerContactGap (InterlacingWallIndices.unequal (n+1)) l)
          (twoRegularUpperContactGap (InterlacingWallIndices.unequal (n+1)) u)
          C.observation T, A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
  let _ : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
  let Z := C.observation
  let τ := C.lifetime
  let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj₁ z₀ Z τ hf η T
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const C.lifetime_isStoppingTime.measurable'
  have hCar : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hAdapt (t : ℝ≥0) : Measurable[ℱj₁ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ₁ _ (ℱj₁ t) _ _ hCar z₀ Z t (C.adapted t).measurable
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    F₀.actualTwoRegularUnequalSemigroupKernel_isFinite hlu hNull₀ Lb hb R G hc t
  have hPairEigen (t : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂K t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (K t) (Kdual t)
      (F₀.actualTwoRegularUnequalSemigroupKernel_project_y hlu hNull₀ Lb hb R G hc t)
      hh (hEigen t) z
  have hK₀ : K 0 = Kernel.id :=
    F₀.actualTwoRegularUnequalSemigroupKernel_zero hlu hNull₀ Lb hb R G hc
  have hKadd := TwoRegularJointStage.actualTwoRegularUnequalSemigroupKernel_add (n := n)
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
  have hHm : Measurable hf := hh.comp measurable_liveYProjection
  have hHf (z : Live) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  have hCoherent := nnrealKilledRandomInitialDoobMeasure_consistent Pj₁ z₀ Z τ ℱj₁ hτ hAdapt
    K hf hHm hHf η (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
    hPairEigen (C.killed z₀)
  refine ⟨hCoherent,?_⟩
  intro T
  have hProb : IsProbabilityMeasure (Q T) :=
    (nnrealKilledRandomInitialDoobMeasure_finite_laws Pj₁ z₀ Z τ ℱj₁ hτ hAdapt K hK₀ hKadd
      hf hHm hHf η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos T).1
  let _ : IsProbabilityMeasure (Q T) := hProb
  have hTilt := initialProductComplete_driverTilt_randomInitialKilledDoob μ₀ P B hB hBm hBi
    (nx := n+2) (ny := n+1) (I := Icc l u) (J := Ioo l u) (weak := unequalInitialWeak (n+1))
    R.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
    C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
    (Eventually.of_forall fun _ _ _ => rfl) h hh η T hProb
  have hUpperIndependent := hTilt.iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ₀ P (B ∘ Sum.inl)
      (fun i => hBm (.inl i)) (hBi.precomp Sum.inl_injective))
  have hLowerIndependent := hTilt.indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable)
    (initialProductComplete_driverFiltration_le_input μ₀ P BL (fun i => hBm (.inr i)))
  have hSurv : ∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj₁ z₀ Z τ hf η T (hτ T)).mono
      fun _ h => h T le_rfl
  exact ⟨hProb,hTilt,hSurv,hUpperIndependent,hLowerIndependent,
    C.reflected (Q T) hTilt.brownian hTilt.adapted hTilt.coordinate_increment_indep
      hTilt.absolutelyContinuous T hSurv⟩

end ProductFiniteHorizons

include hB hBi Dₗ Dᵤ in
/-- The original random-start SDER gives coherent Doob tilts on every
finite horizon. They preserve the independent upper Brownian drivers
and both individual physical or moving-wall regulators. -/
theorem actualTwoRegularUnequalDoobFiniteHorizons_of_reference
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞)
    (C : letI : IsProbabilityMeasure μ := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
         letI : IsProbabilityMeasure Pj := completion_probability ((μ).prod P)
         TwoRegularUnequalCouplingBasis Pj ℱj ℱl XB a b l u x (fun ω => ω.1.val) K) :
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
    letI : IsProbabilityMeasure Pj := completion_probability ((μ).prod P)
    let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj defaultPair C.observation C.lifetime hf η T
    (Pj).map (liveCarrierPath defaultPair C.observation 0) = Λ x ∧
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
          (twoRegularLowerContactGap (InterlacingWallIndices.unequal (n+1)) l)
          (twoRegularUpperContactGap (InterlacingWallIndices.unequal (n+1)) u)
          C.observation T, A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
  let _ : IsProbabilityMeasure Pj := completion_probability ((μ).prod P)
  refine ⟨twoRegularFibreProduct_initialMap x R hc h hh P defaultPair C.observation C.initial,?_⟩
  exact actualTwoRegularUnequalDoobFiniteHorizons_of_product_reference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    P B hB hBm hBi x rate h μ defaultPair hh hPosFin hEigen C

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
