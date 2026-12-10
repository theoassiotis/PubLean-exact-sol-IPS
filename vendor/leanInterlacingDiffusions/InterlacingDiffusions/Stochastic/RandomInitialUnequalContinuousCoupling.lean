module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalCoupling
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUpperStrictHorizons

/-! The common continuous path law for the unequal nonregular coupling. -/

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

open ContinuousPathHorizon
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

include hD hDi in
set_option maxHeartbeats 1800000 in
/-- One probability on continuous paired positions, pushes and drivers
realizes every tilted horizon of the actual unequal system. It carries
both Doob Markov processes and the original reflected equations. -/
theorem actualFellerUnequalContinuousCoupling_nonregular_BC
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
    ∃ (C : UnequalCouplingBasis Pj ℱj ℱL XB a b x (fun ω => ω.1.val) pKilled)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → ContinuousPathHorizon.Segment V m),
      let W := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀
        C.observation C.lifetime hPair η (m : ℝ≥0)
      let Xobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn x (fun z : V => z.1.1) (f t)
      let Yobs (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (liveYProjection z₀) (fun z : V => z.1.2) (f t)
      let Jobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      letI := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
      letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
        actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
      HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) => (f t).2.2.2 - (f s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) ν) ∧
      iIndepFun (fun (i : Fin (n+2)) (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, unequalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Xobs t f).val = (f t).1.1) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Yobs t f).val = (f t).1.2 ∧ (Jobs t f).val = (f t).1) ∧
      ν.map (Xobs 0) = Measure.dirac x ∧
      ν.map (Yobs 0) = Pj.map (liveYProjection ∘ liveCarrierPath z₀ C.observation 0) ∧
      ν.map (Jobs 0) = normalizedLink L hPair ∘ₘ Measure.dirac x ∧
      (∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
        (∀ s t, M.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
        HasNaturalMarkovProperty ν Jobs hJ M) ∧
      (∃ (M : MarkovTransitionFamily Xset) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel F₀ R hNull hc hk (t-s) (η (t-s)) H) ∧
        HasNaturalMarkovProperty ν Xobs hX M) ∧
      (∃ (M : MarkovTransitionFamily Yset) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, M.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc
          (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (t-s) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY M) := by
  intro μ Ξ Pj ℱj DL ℱL XB z₀
  let _ : IsProbabilityMeasure μ := StrictUnequalInitialFibre.isProbabilityMeasure_measure
    (x := x) R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed
    hPair (hh.comp measurable_liveYProjection) (hH x)
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  obtain ⟨C,hCoherent,hHorizon⟩ := actualFellerUnequalCoupling_nonregular_BC
    F₀ G₀ R hNull hc hk P D hD hDm hDi x rate h hv hLower hUpper Lb Ly K hb hyb hρ hnoise
    hh hPosFin hEigen hH
  let Z := C.observation
  let τ := C.lifetime
  let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η (m : ℝ≥0)
  have horizonData (m : ℕ) := hHorizon (m : ℝ≥0)
  choose hProb tilt hXPhys hYPhys hXInit hYInit hXInd hIndY hReflected hXMarkov hYMarkov using horizonData
  let _ (m : ℕ) : IsProbabilityMeasure (Q m) := hProb m
  have hAlive (m : ℕ) : ∀ᵐ ω ∂Q m, ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
    have hτ : MeasurableSet {ω | ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω} := by
      have hm := (ℱj.le _ _ (C.lifetime_isStoppingTime (m : ℝ≥0))).compl
      simpa only [Set.compl_ofPred, not_le] using hm
    exact (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η (m : ℝ≥0) hτ).mono
      fun _ hs => hs _ le_rfl
  have hAC (m : ℕ) : Q m ≪ Pj := (tilt m).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hBc (i : Fin (n+2)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration D hDm)
      (D (.inl i)) (hD (.inl i)) (driverVectorNaturalFiltration_adapted D hDm (.inl i))).1).cont
  obtain ⟨ν,F,hν,hF,hFPath,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons Pj ℱj Z
    C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
    C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
    C.regulator_continuous_live hBc Q hAC hAlive
    (fun m l hml => hCoherent m l (Nat.cast_le.mpr hml))
  let _ : IsProbabilityMeasure ν := hν
  let W := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (m : ℕ) : Measurable (F m) := (hF m).mono (ℱj.le _) le_rfl
  have hEq (m : ℕ) : ∀ᵐ ω ∂Q m, ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω := by
    filter_upwards [(hAC m).ae_le hFPath, hAlive m] with ω he hl t
    exact he m hl t
  have hInside (m : ℕ) : ∀ᵐ ω ∂Q m, ∀ t ≤ (m : ℝ≥0), ∀ i, (Z t ω).1 i ∈ I := by
    filter_upwards [(hAC m).ae_le C.live, hAlive m] with ω hl ha t ht i
    exact (hl t ((WithTop.coe_le_coe.mpr ht).trans_lt ha)).2.2.1 i
  choose Rf hLf hUf using hReflected
  have hSDER := hasCanonicalReflectedSDER_of_horizons R (InterlacingWallIndices.unequal (n+1))
    ν Q F hFm hLaw Z C.lowerPush C.upperPush XB hEq C.adapted C.lowerPush_adapted
    C.upperPush_adapted (tilt 0).adapted (fun m => (tilt m).brownian)
    (fun m => (tilt m).coordinate_increment_indep) Rf (fun m => ⟨hLf m,hUf m⟩) hInside
  have hBB := iIndepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq canonicalReflectedDriver hXInd
  have hBY := indepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq
    canonicalReflectedDriverVector canonicalReflectedLowerRow hIndY
  have hDist (m : ℕ) : IdentDistrib (F m) (ContinuousPathHorizon.restrict m) (Q m) ν :=
    ⟨(hFm m).aemeasurable, (measurable_restrict m).aemeasurable, (hLaw m).symm⟩
  have hVInd := vector_increment_indep_canonicalFiltration_of_windows Q W F hEq hDist
    canonicalReflectedDriverVector ℱj
    (reflectedPathValues_adapted C.adapted C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted)
    (fun m => (tilt m).vector_increment_indep)
  let _ (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
  have hKZero : pKilled 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull hc hk _ _ _
  have hPairEigen (d : ℝ≥0) (z : S) : ∫⁻ z', hPair z' ∂pKilled d z = η d * hPair z :=
    eigen_comp_projection measurable_liveYProjection (pKilled d) (yKilled d)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper d) hh (hEigen d) z
  obtain ⟨hJPhys,hInitJ,hMJ⟩ := canonicalJointDoobMarkov_of_horizons
    (interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    z₀ (fun z : V => z.1) continuous_fst Pj ℱj W Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live pKilled hKZero C.kernel_add hPair
    (hh.comp measurable_liveYProjection) (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos Q (fun _ => rfl)
    ν F hFm hLaw hEq
  have hLivePath : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
    filter_upwards [hJPhys] with f hf t
    exact hf t ▸ (observationIn z₀ (fun z : V => z.1) (f t)).property
  have hInterlacing : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, unequalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2 :=
    hLivePath.mono fun _ hf t => ⟨(hf t).1,(hf t).2.1⟩
  have hYJ : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (observationIn (liveYProjection z₀) (fun z : V => z.1.2) (f t)).val = (f t).1.2 ∧
      (observationIn z₀ (fun z : V => z.1) (f t)).val = (f t).1 := by
    filter_upwards [hLivePath,hJPhys] with f hl hj t
    exact ⟨observationIn_coe_of_mem (liveYProjection z₀) _ _ ⟨(hl t).2.1,(hl t).2.2.2⟩,hj t⟩
  have hNormalized := StrictUnequalInitialFibre.product_liveCarrierPath_initial_map_eq_comp_dirac
    R.isOpen R.ordConnected (measurable_actualPhysicalDualSpeed R hc k) hfSpeed hPair P z₀ Z C.initial
  let X₀ (m : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    physicalUpperProjection x (liveCarrierPath z₀ Z (min t (m:ℝ≥0) : ℝ≥0) ω)
  let Y₀ (m : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    liveYProjection (liveCarrierPath z₀ Z (min t (m:ℝ≥0) : ℝ≥0) ω)
  have hXEq (m : ℕ) (t : ℝ≥0) (ht : t ≤ (m : ℝ≥0)) :
      ∀ᵐ ω ∂Q m, (X₀ m t ω).val = (F m ω ⟨t,ht⟩).1.1 := by
    filter_upwards [hXPhys m t, hEq m] with ω hx he
    have hx' : (X₀ m t ω).val = (Z (min t (m:ℝ≥0)) ω).1 := hx
    simpa only [X₀,he ⟨t,ht⟩,W,reflectedPathValues,min_eq_left ht] using hx'
  have hYEq (m : ℕ) (t : ℝ≥0) (ht : t ≤ (m : ℝ≥0)) :
      ∀ᵐ ω ∂Q m, (Y₀ m t ω).val = (F m ω ⟨t,ht⟩).1.2 := by
    filter_upwards [hYPhys m, hEq m] with ω hy he
    simpa only [Y₀,he ⟨t,ht⟩,W,reflectedPathValues,min_eq_left ht] using hy t
  let _ := physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed
  have hUpperEigen := (actualFellerUnequalUpperNormalizer_semigroup F₀ G₀ R hNull hc hk
    hv hLower hUpper rate h hh hEigen hH).1
  have hUpperStrict := ae_canonical_upperStrict_of_actualFellerKMDoob_horizons F₀ R hNull hc hk
    μ P (D ∘ Sum.inl) (fun i => hD (.inl i)) (fun i => hDm (.inl i))
    (hDi.precomp Sum.inl_injective) x H (measurable_kernelNormalizer L (hh.comp measurable_liveYProjection)) hH
    η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hUpperEigen ν Q F hFm hLaw W hEq
    ⟨fun z : V => z.1.1,continuous_fst.comp continuous_fst⟩ X₀ hXEq hXInit hXMarkov
  have hX : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (observationIn x (fun z : V => z.1.1) (f t)).val = (f t).1.1 :=
    hUpperStrict.mono fun _ hStrict t => observationIn_coe_of_mem x _ _ (hStrict t)
  obtain ⟨_,hInitX,hMX⟩ := naturalMarkov_physicalObservation_of_horizons ν Q F hFm hLaw
    (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet x (fun z : V => z.1.1)
    (measurable_fst.comp measurable_fst) X₀ hXEq
    (fun d => actualFellerKMDoobKernel F₀ R hNull hc hk d (η d) H) hXMarkov
  obtain ⟨_,hInitY,hMY⟩ := naturalMarkov_physicalObservation_of_horizons ν Q F hFm hLaw
    (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet (liveYProjection z₀) (fun z : V => z.1.2)
    (measurable_snd.comp measurable_fst) Y₀ hYEq
    (fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h) hYMarkov
  exact ⟨C,ν,F,hν,hSDER,hVInd,hBB,hBY,hInterlacing,hF,hFPath,hLaw,hX,hYJ,
    hInitX.trans (hXInit 0),hInitY.trans (hYInit 0),hInitJ.trans hNormalized,hMJ,hMX,hMY⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
