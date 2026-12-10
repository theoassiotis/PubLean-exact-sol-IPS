module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalProductBasis
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreProduct
public import InterlacingDiffusions.Stochastic.ActualFellerUpperMarkov
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! The normalized random-initial unequal coupling for the nonregular
case. All processes are constructed on the completed independent product
and the change of law uses the actual autonomous lower death clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

set_option quotPrecheck false
set_option Elab.async false
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (x : interiorStrictChamber I (n+2)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate

include hD hDi in
set_option maxHeartbeats 1700000 in
/-- The standard unequal coupling on the independent normalized product
for nonregular primal endpoints. Its finite-horizon changes of measure
agree on earlier events and preserve the original reflected equation. -/
theorem actualFellerUnequalCoupling_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hH : ∀ x', 0 < H x' ∧ H x' < ∞) :
    let μ := StrictUnequalInitialFibre.measure (x := x) R.isOpen R.ordConnected hfSpeed hPair
    let Ξ := InitialProductSpace μ P
    let Pj := (Measure.prod μ P).completion
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
    let DL := D ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration DL (fun i => hDm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
    let z₀ := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    letI : IsProbabilityMeasure μ := StrictUnequalInitialFibre.isProbabilityMeasure_measure
      (x := x) R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
      hPair (hh.comp measurable_liveYProjection) (hH x)
    letI : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    ∃ C : UnequalCouplingBasis Pj ℱj ℱL XB a b x (fun ω => ω.1.val) pKilled,
      let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime hPair η T
      (∀ s T : ℝ≥0, s ≤ T → ∀ A, MeasurableSet[ℱj s] A → Q T A = Q s A) ∧
      ∀ T : ℝ≥0,
        let Xobs (t : ℝ≥0) (ω : Ξ) :=
          physicalUpperProjection x (liveCarrierPath z₀ C.observation (min t T : ℝ≥0) ω)
        let Yobs (t : ℝ≥0) (ω : Ξ) :=
          liveYProjection (liveCarrierPath z₀ C.observation (min t T : ℝ≥0) ω)
        ∃ (hQ : IsProbabilityMeasure (Q T))
          (tilt : BrownianVectorTilt Pj (Q T) XB (initialDriverInput DL) ℱj),
        (∀ t : ℝ≥0, ∀ᵐ ω ∂Q T, (Xobs t ω).val = (C.observation (min t T) ω).1) ∧
        (∀ᵐ ω ∂Q T, ∀ t : ℝ≥0, (Yobs t ω).val = (C.observation (min t T) ω).2) ∧
        (Q T).map (Xobs 0) = Measure.dirac x ∧
        (Q T).map (Yobs 0) = Pj.map (liveYProjection ∘ liveCarrierPath z₀ C.observation 0) ∧
        iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
        IndepFun (fun ω t i => XB i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
        (letI := hQ
         ∃ A : ReflectedCouplingHorizon (Q T) tilt.brownian ℱj tilt.adapted
           tilt.coordinate_increment_indep a b (InterlacingWallIndices.unequal (n+1)) C.observation T,
           A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush) ∧
        (∃ (M : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
          (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (min t T-min s T)
            (η (min t T-min s T)) H) ∧ HasNaturalMarkovProperty (Q T) Xobs hX M) ∧
        (∃ (M : MarkovTransitionFamily Yset) (hY : ∀ t, StronglyMeasurable (Yobs t)),
          (∀ s t, M.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc
            (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (min t T-min s T)
            (η (min t T-min s T)) h) ∧ HasNaturalMarkovProperty (Q T) Yobs hY M) := by
  intro μ Ξ Pj ℱj DL ℱL XB z₀
  let _ : IsProbabilityMeasure μ := StrictUnequalInitialFibre.isProbabilityMeasure_measure
    (x := x) R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
    hPair (hh.comp measurable_liveYProjection) (hH x)
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  obtain ⟨C⟩ := exists_unequalProductCouplingBasis_nonregular_BC F₀ G₀ R hNull hc hk P D hD hDm hDi x μ
    hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  let Z := C.observation
  let τ := C.lifetime
  let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η T
  have hCar := interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have hm := (ℱj.le t _ (C.lifetime_isStoppingTime t)).compl
    simpa only [Set.compl_ofPred, not_le] using hm
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) := by
    have hMeas : @Measurable Ξ _ (ℱj t) _ (Z t) := (C.adapted t).measurable
    let U := fun _ : ℝ≥0 => Z t
    have h := @liveCarrierPath_measurable Ξ _ (ℱj t) _ _ hCar z₀ U (fun _ => hMeas) t
    have he : liveCarrierPath z₀ U t = liveCarrierPath z₀ Z t := by
      funext ω
      by_cases hm : Z t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I
      · have hm' : Z (t:ℝ).toNNReal ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
          simpa only [Real.toNNReal_coe] using hm
        exact Subtype.ext ((liveCarrierPath_coe_of_mem z₀ U t ω hm).trans
          (by rw [liveCarrierPath_coe_of_mem z₀ Z t ω hm', Real.toNNReal_coe]))
      · have hm' : Z (t:ℝ).toNNReal ω ∉ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
          simpa only [Real.toNNReal_coe] using hm
        unfold liveCarrierPath
        rw [dite_eq_right hm,dite_eq_right hm']
    exact he ▸ h
  let hPairMeas : Measurable hPair := hh.comp measurable_liveYProjection
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  have hInitial := StrictUnequalInitialFibre.product_liveCarrierPath_initial_map_eq_comp_dirac
    R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed hPair P z₀ Z C.initial
  let _ (t : ℝ≥0) : IsFiniteKernel (pKilled t) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper t
  have hPairEigen (t : ℝ≥0) (z : S) : ∫⁻ z', hPair z' ∂pKilled t z = η t * hPair z :=
    eigen_comp_projection measurable_liveYProjection (pKilled t) (yKilled t)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper t) hh (hEigen t) z
  refine ⟨C,?_,?_⟩
  · intro s T hs A hA
    exact nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt pKilled
      hPair hPairMeas (fun z => hPosFin (liveYProjection z)) η (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) s T hs A hA
  intro T
  obtain ⟨hProb,hUpperInit,hMUpper⟩ := actualFellerUnequalUpperMarkov_of_killed_random_start
    F₀ G₀ R hNull hc hk Pj ℱj z₀ x (Measure.dirac x) Z τ hτ hAdapt hv hLower hUpper
    C.kernel_add rate h hh hPosFin hEigen hH (C.killed z₀) C.lifetime_pos hInitial T
  obtain ⟨_,hLowerInit,hMLower⟩ := actualFellerUnequalLowerMarkov_of_killed_random_start
    F₀ G₀ R hNull hc hk Pj ℱj z₀ Z τ hτ hAdapt hv hLower hUpper
    rate h hh hPosFin hEigen (C.killed z₀) C.lifetime_pos T
  have hTilt := initialProductComplete_driverTilt_randomInitialKilledDoob μ P D hD hDm hDi
    R.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
    C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
    (Eventually.of_forall fun _ _ _ => rfl) h hh η T hProb
  have hUpperIndependent := hTilt.iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ P (D ∘ Sum.inl)
      (fun i => hDm (.inl i)) (hDi.precomp Sum.inl_injective))
  have hLowerIndependent := hTilt.indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable)
    (initialProductComplete_driverFiltration_le_input μ P DL (fun i => hDm (.inr i)))
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η T (hτ T)
  have hXPhysical (t : ℝ≥0) : ∀ᵐ ω ∂Q T,
      (physicalUpperProjection x (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)).val =
        (Z (min t T) ω).1 := by
    filter_upwards [hSurv,hTilt.absolutelyContinuous.ae_le C.live,
      hTilt.absolutelyContinuous.ae_le (C.upper_strict (min t T))] with ω hs hl hx
    have hs' := hs (min t T) (min_le_right _ _)
    have hMem : Z ((min t T : ℝ≥0) : ℝ).toNNReal ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
      rw [Real.toNNReal_coe]
      exact hl _ hs'
    have he := liveCarrierPath_coe_of_mem z₀ Z ((min t T : ℝ≥0) : ℝ) ω hMem
    have hhx : (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω).val.1 ∈ Xset := by
      rw [he,Real.toNNReal_coe]
      exact hx hs'
    rw [physicalUpperProjection_eq_of_mem x _ hhx,he,Real.toNNReal_coe]
  have hYPhysical : ∀ᵐ ω ∂Q T, ∀ t : ℝ≥0,
      (liveYProjection (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω)).val = (Z (min t T) ω).2 := by
    filter_upwards [hSurv,hTilt.absolutelyContinuous.ae_le C.live] with ω hs hl t
    have hMem : Z ((min t T : ℝ≥0) : ℝ).toNNReal ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
      rw [Real.toNNReal_coe]
      exact hl _ (hs _ (min_le_right _ _))
    change (liveCarrierPath z₀ Z (min t T : ℝ≥0) ω).val.2 = _
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_coe]
  letI : IsProbabilityMeasure (Q T) := hProb
  have hReflect := C.reflected (Q T) hTilt.brownian hTilt.adapted hTilt.coordinate_increment_indep
    hTilt.absolutelyContinuous T (hSurv.mono fun _ hS => hS T le_rfl)
  exact ⟨hProb,hTilt,hXPhysical,hYPhysical,hUpperInit,hLowerInit,hUpperIndependent,hLowerIndependent,
    hReflect,hMUpper,hMLower⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
