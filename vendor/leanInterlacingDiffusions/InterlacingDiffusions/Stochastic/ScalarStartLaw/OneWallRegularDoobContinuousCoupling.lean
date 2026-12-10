module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFiniteHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! The unequal-size coupling of Theorem 2.19 at one regular reflecting
endpoint, on a single continuous law of positions, pushes and drivers. -/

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

local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "XA" => Fin (n+2) → ℝ
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

include hB hBm hBi q₀ huv hSigma in
/-- The source coupling and its conditional lower-fibre law for a single
regular reflecting primal endpoint. The upper equation is in the actual
canonical joint filtration and uses the original Brownian drivers,
original coefficients and original two regulators. Both coordinate rows
have the actual displayed Doob laws in their own position filtrations. -/
theorem actualOneWallUnequalContinuousCoupling
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞) :
    let z₀ : Live := regularStrictFibrePair (wall := wall) x R.ordConnected (StrictUnequalInitialFibre.midpoint x)
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      let X (t : ℝ≥0) (f : C(ℝ≥0,V)) := (raw t f).1
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := liveYProjection (J t f)
      let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
        (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
      HasCanonicalOneWallReflectedSDER ν a b I w isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t, raw t f ∈ Live ∧ StrictMono (X t f) ∧
        (Yobs t f).val = (raw t f).2) ∧
      (∀ t, ∀ᵐ f ∂ν, X t f ∈ (Xi : Set XA)) ∧
      ν.map (X 0) = Measure.dirac x.val ∧
      ν.map (Yobs 0) = (Λ x).map (liveYProjection : Live → Y) ∧
      (∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν J (Λ x) M) ∧
      (∃ (P : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, P.kernel s t = Pd (t-s) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY P) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : Live → Y)) := by
  intro z₀
  let μ := μf
  let Pj := (μ.prod P).completion
  let Ξ := InitialProductSpace μ P
  let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_oneWallInitialFibreMeasure
    (W := W) x R D hc hk h hh hH
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
  obtain ⟨C,hOriginalInit,hCoherent,hHorizon⟩ :=
    actualOneWallUnequalDoobFiniteHorizons X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma P B hB hBm hBi x rate h Ly hyb hh hPosFin hEigen hH
  let Z := C.observation
  let τ := C.lifetime
  let Q (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := hProb j
  have hAC (j : ℕ) : Q j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hBc (i : Fin (n+2)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration B hBm)
      (B (.inl i)) (hB (.inl i)) (driverVectorNaturalFiltration_adapted B hBm (.inl i))).1).cont
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hPhysical : IsLocallyClosed (insert wall I) := isLocallyClosed_oneWall_physicalSpace W hSide
  have hCarrier : IsLocallyClosed (Live : Set (XA × (Fin (n+1) → ℝ))) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1)) hPhysical R.isOpen.isLocallyClosed
  have hX (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t ≤ (j : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I := by
    filter_upwards [(hAC j).ae_le C.live,hSurv j] with ω hL hs t ht
    exact (hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)).2.2.1
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_oneWallCanonicalReflectedLaw_of_horizons R w D hPhysical Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc Q hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower A
      (fun j => ⟨(hPush j).1,(hPush j).2⟩) hX
  let _ : IsProbabilityMeasure ν := hν
  let Wref := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0), F j ω t = Wref t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    X₀.actualOneWallUnequalSemigroupKernel_isFinite Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma t
  let _ : IsMarkovKernel Λ := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂K d z = η d * hf z :=
    eigen_comp_projection measurable_liveYProjection (K d) (Kdual d)
      (X₀.actualOneWallUnequalSemigroupKernel_project_y Y₀ R D hNull₀ hc hk
        L hb hρ hNoise u v q₀ huv hSigma d) hh (hEigen d) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma
  obtain ⟨hState,hInit,M,hJ,hM,hNatural⟩ := canonicalJointDoobMarkov_of_horizons
    hCarrier z₀ (fun z : V => z.1) continuous_fst Pj ℱj Wref Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live K hK₀ hKadd hf (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos Q (fun _ => rfl)
    ν F hFm hLaw hEq
  let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
  let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
  have hFDD : HasMarkovFiniteDimensionalLaws ν J (Λ x) M := by
    have h := markovFDD_of_natural_markov ν J hJ M hNatural
    rwa [hInit,hOriginalInit] at h
  have hLive : ∀ᵐ f ∂ν, ∀ t, raw t f ∈ Live := by
    filter_upwards [hState] with f hs t
    have he : (J t f).val = raw t f := hs t
    rw [← he]
    exact (J t f).property
  have hPair (t : ℝ≥0) : (fun f => (J t f).val) =ᵐ[ν] raw t :=
    hState.mono fun _ hs => hs t
  have hRaw (t : ℝ≥0) : Measurable (raw t) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hCont : ∀ᵐ f ∂ν, Continuous (fun t => (raw t f).1) :=
    Eventually.of_forall fun f => continuous_fst.comp (continuous_fst.comp f.continuous)
  have hM' (s t : ℝ≥0) : M.kernel s t = Qh (t-s) (η (t-s)) h := hM s t
  obtain ⟨hFull,_,hXi,hXInit,hYInit,hYMark,hXMark,hPosterior⟩ :=
    actualOneWallUnequalDoobCoupling_readout X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma ν x rate h hh hPosFin hEigen hH raw hRaw J hJ M hM' hFDD hLive hPair hCont
  refine ⟨ν,hν,hSDER,hVInd,hDInd,hYInd,?_,hXi,hXInit,hYInit,⟨M,hM',hFDD⟩,hYMark,hXMark,hPosterior⟩
  filter_upwards [hState,hFull] with f hs hf' t
  exact ⟨(hf' t).1,(hf' t).2,congrArg Prod.snd (hs t)⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
