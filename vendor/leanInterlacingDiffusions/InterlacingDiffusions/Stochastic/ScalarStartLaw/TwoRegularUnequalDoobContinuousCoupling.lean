module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobFiniteHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobCouplingPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! The unequal two-wall coupling on one continuous law of physical
positions, both original regulators, and the independent upper drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily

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
  (hc : c ∈ Ioo l u)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (rate : ℝ)
  (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Pair" => (XA × (Fin (n+1) → ℝ))
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n h
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n h
local notation "η" => fellerDoobEigenvalue rate
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "K" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "hpair" => (h ∘ (liveYProjection : Live → Y))
local notation "μf" => twoRegularInitialFibreMeasure a b c x h
local notation "Pj₀" => ((μf).prod P).completion
local notation "Ξ₀" => InitialProductSpace μf P
local notation "ℱj₀" => initialProductCompleteFiltration μf P (driverVectorNaturalFiltration B hBm)
local notation "BL₀" => B ∘ Sum.inr
local notation "ℱl₀" => initialProductCompleteFiltration μf P
  (driverVectorNaturalFiltration BL₀ (fun i => hBm (.inr i)))
local notation "XB₀" => (fun (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ₀) => B (.inl i) t ω.2)
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun t : ℝ≥0 =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η t) H)
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- The actual two-wall coupling law. Its joint canonical filtration
retains both original reflections and the independent upper drivers.
The two coordinate rows have their respective Doob laws in their own
position filtrations, with the normalized lower posterior. -/
def ActualTwoRegularUnequalContinuousCoupling : Prop :=
  let z₀ : Live := twoRegularStrictFibrePair x (StrictUnequalInitialFibre.midpoint x)
  ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
    letI := hν
    let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
    let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun e : V => e.1) (f t)
    let X (t : ℝ≥0) (f : C(ℝ≥0,V)) := (raw t f).1
    let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := liveYProjection (J t f)
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
      (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
    HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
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
    (∃ (M : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
      (∀ s t, M.kernel s t = Pd (t-s) (η (t-s)) h) ∧
      HasNaturalMarkovProperty ν Yobs hY M) ∧
    (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
        fun ω => ∫ a, f a.val ∂Ph (t-s) (observationIn x id (X s ω))) ∧
    (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
      ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
        fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : Live → Y))

section ProductFullLaw

variable (μ₀ : Measure (StrictUnequalInitialFibre x)) [IsProbabilityMeasure μ₀]

local notation "Pj₁" => (μ₀.prod P).completion
local notation "Ξ₁" => InitialProductSpace μ₀ P
local notation "ℱj₁" => initialProductCompleteFiltration μ₀ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl₁" => initialProductCompleteFiltration μ₀ P
  (driverVectorNaturalFiltration BL₀ (fun i => hBm (.inr i)))
local notation "XB₁" => (fun (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ₁) => B (.inl i) t ω.2)

include hB hBi Dₗ Dᵤ in
/-- Glue the original finite Doob horizons for a probability law on the
strict fibre, retaining each push and the same original Brownian paths. -/
theorem exists_actualTwoRegularUnequalDoobFullLaw_of_product_reference
    (z₀ : Live)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (C : letI : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
      TwoRegularUnequalCouplingBasis Pj₁ ℱj₁ ℱl₁ XB₁ a b l u x (fun ω => ω.1.val) K) :
    letI : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
    ∃ (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ₁ → Segment V m) (hν : IsProbabilityMeasure ν),
      letI := hν
      let J (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z₀ (fun q : V => q.1) (p t)
      let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj₁ z₀ C.observation C.lifetime hpair η t
      let Wref := reflectedPathValues C.observation C.lowerPush C.upperPush XB₁
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ p ∂ν, ∀ t : ℝ≥0, (J t p).val = (p t).1) ∧
      (∀ m : ℕ, Measurable[ℱj₁ (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj₁, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = Wref t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ (t : ℝ≥0), IsProbabilityMeasure (Q t) ∧
        BrownianVectorTilt Pj₁ (Q t) XB₁ (initialDriverInput BL₀) ℱj₁ ∧
        (∀ᵐ ω ∂Q t, (t : WithTop ℝ≥0) < C.lifetime ω)) ∧
      ∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν J ((Pj₁).map (liveCarrierPath z₀ C.observation 0)) M := by
  let _ : IsProbabilityMeasure Pj₁ := completion_probability (μ₀.prod P)
  obtain ⟨hCoherent,hHorizon⟩ :=
    actualTwoRegularUnequalDoobFiniteHorizons_of_product_reference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      P B hB hBm hBi x rate h μ₀ z₀ hh hPosFin hEigen C
  let Z := C.observation
  let τ := C.lifetime
  let Q (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj₁ z₀ Z τ hpair η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := hProb j
  have hAC (j : ℕ) : Q j ≪ Pj₁ := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ₁) (_ : MeasurableSet N) (hN : Pj₁ N = 0) : MeasurableSet[ℱj₁ 0] N :=
    initialProductCompleteFiltration_null_initial μ₀ P _ N hN
  have hBc (i : Fin (n+2)) : ∀ᵐ ω ∂Pj₁, Continuous (fun t => XB₁ i t ω) :=
    ((initialProductComplete_brownian μ₀ P (driverVectorNaturalFiltration B hBm)
      (B (.inl i)) (hB (.inl i)) (driverVectorNaturalFiltration_adapted B hBm (.inl i))).1).cont
  have hCarrier : IsLocallyClosed (Live : Set Pair) :=
    isLocallyClosed_twoRegularUnequalBlockLiveSet l u (n+1)
  have hX (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t ≤ (j : ℝ≥0), ∀ i, (Z t ω).1 i ∈ Icc l u := by
    filter_upwards [(hAC j).ae_le C.live,hSurv j] with ω hL hs t ht
    exact (hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)).2.2.1
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_twoRegularCanonicalReflectedLaw_of_horizons E w Pj₁ ℱj₁ Z
      C.lowerPush C.upperPush XB₁ τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc Q hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower A
      (fun j => ⟨(hPush j).1,(hPush j).2⟩) hX
  let _ : IsProbabilityMeasure ν := hν
  let Wref := reflectedPathValues Z C.lowerPush C.upperPush XB₁
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono ((ℱj₁).le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0), F j ω t = Wref t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    F₀.actualTwoRegularUnequalSemigroupKernel_isFinite (n := n+1) hlu hNull₀ Lb hb R G hc t
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hpair z' ∂K d z = η d * hpair z :=
    eigen_comp_projection measurable_liveYProjection (K d) (Kdual d)
      (F₀.actualTwoRegularUnequalSemigroupKernel_project_y hlu hNull₀ Lb hb R G hc d) hh (hEigen d) z
  have hK₀ := F₀.actualTwoRegularUnequalSemigroupKernel_zero (n := n+1) hlu hNull₀ Lb hb R G hc
  have hKAdd := actualTwoRegularUnequalSemigroupKernel_add (n := n) F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
  obtain ⟨hState,hInit,M,hJ,hM,hNatural⟩ := canonicalJointDoobMarkov_of_horizons
    hCarrier z₀ (fun e : V => e.1) continuous_fst Pj₁ ℱj₁ Wref Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live K hK₀ hKAdd hpair (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos Q (fun _ => rfl)
    ν F hFm hLaw hEq
  have hFDD := markovFDD_of_natural_markov ν _ hJ M hNatural
  rw [hInit] at hFDD
  have hAll (t : ℝ≥0) := hHorizon t
  refine ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hState,hF,hWindow,hLaw,?_,M,hM,hFDD⟩
  intro t
  obtain ⟨hp,ht,hs,_,_,_⟩ := hAll t
  exact ⟨hp,ht,hs⟩

end ProductFullLaw

include hB hBi Dₗ Dᵤ in
/-- Glue the genuine random-start reflected reference under its finite
Doob tilts, retaining both original regulating pushes. -/
theorem actualTwoRegularUnequalContinuousCoupling_of_reference
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (hH : ∀ x' : Xi, 0 < H x' ∧ H x' < ∞)
    (C : letI : IsProbabilityMeasure μf := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
      letI : IsProbabilityMeasure Pj₀ := completion_probability ((μf).prod P)
      TwoRegularUnequalCouplingBasis Pj₀ ℱj₀ ℱl₀ XB₀ a b l u x (fun ω => ω.1.val) K) :
    ActualTwoRegularUnequalContinuousCoupling F₀ hlu hNull₀ Lb hb R G hc x rate h := by
  let _ : IsProbabilityMeasure μf := isProbabilityMeasure_twoRegularInitialFibreMeasure x R hc h hh hH
  let _ : IsProbabilityMeasure Pj₀ := completion_probability ((μf).prod P)
  let z₀ : Live := twoRegularStrictFibrePair x (StrictUnequalInitialFibre.midpoint x)
  obtain ⟨ν,_,hν,hSDER,hVInd,hDInd,hYInd,hState,_,_,_,_,M,hM,hFDD⟩ :=
    exists_actualTwoRegularUnequalDoobFullLaw_of_product_reference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
      P B hB hBm hBi x rate h μf z₀ hh hPosFin hEigen C
  let _ : IsProbabilityMeasure ν := hν
  let _ : IsMarkovKernel Λ := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let raw (t : ℝ≥0) (f : C(ℝ≥0,V)) := (f t).1
  let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun e : V => e.1) (f t)
  have hCar : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hJ (t : ℝ≥0) : StronglyMeasurable (J t) :=
    ((measurable_observationIn hCar z₀ continuous_fst.measurable).comp
      (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hOrig := twoRegularFibreProduct_initialMap x R hc h hh P z₀ C.observation C.initial
  rw [hOrig] at hFDD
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
    actualTwoRegularUnequalDoobCoupling_readout F₀ hlu hNull₀ Lb hb R G hc
      ν x rate h hh hPosFin hEigen hH raw hRaw J hJ M hM' hFDD hLive hPair hCont
  refine ⟨ν,hν,hSDER,hVInd,hDInd,hYInd,?_,hXi,hXInit,hYInit,⟨M,hM',hFDD⟩,hYMark,hXMark,hPosterior⟩
  filter_upwards [hState,hFull] with f hs hf t
  exact ⟨(hf t).1,(hf t).2,congrArg Prod.snd (hs t)⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
