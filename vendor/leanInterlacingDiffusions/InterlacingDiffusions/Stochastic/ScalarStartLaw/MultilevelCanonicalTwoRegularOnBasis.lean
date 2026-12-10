module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelIdentifiedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentCanonicalInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalTwoRegular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFromGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularTransitions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFixedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The actual two-regular ordinary unequal pair law for an arbitrary
strict-interior upper initial distribution, retaining physical wall visits. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily InterlacingDiffusions.Multilevel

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

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Pair" => (XA × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η rate t) (H h))
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xi) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : Live) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "MActual" => actualTwoRegularLowerDoobTransition (hNull₀ := hNull₀) (G := G) (hc := hc)
local notation "JActual" => actualTwoRegularJointDoobTransition (F₀ := F₀) (hlu := hlu)
  (hNull₀ := hNull₀) (Lb := Lb) (hb := hb) (R := R) (G := G) (hc := hc) Dₗ Dᵤ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) μ}

include Dₗ Dᵤ in
/-- Identify the actual constructed upper row on its original Brownian
basis. The pair law is obtained from its original SDER and Gibbs input. -/
theorem gtIdentifiedUpper_twoRegular_of_original
    (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (z : ∀ j, GTInteriorRow (Ioo l u) j)
    (ξ : ∀ j, Ω → GTInteriorRow (Ioo l u) j)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (Ioo l u) j))
    (link : ∀ j, Kernel (GTInteriorRow (Ioo l u) (j+1)) (GTInteriorRow (Ioo l u) j))
    [∀ j, IsMarkovKernel (link j)]
    (noise : ∀ j, Ω → GTPhysicalPath j)
    (L : GTLiveReferenceRow μ ℱ n)
    (Hinput : GTAdjacentInput R.isOpen z ξ K link noise n L)
    (C : MultilevelUpperCoefficients)
    (U : GTConstructedUpper (B := B) (hB := hB) (hBa := hBa) (hind := hind) C (ξ (n+1)) L)
    (hσ : C.σ = fun r => Real.sqrt (2*a r)) (hbC : C.b=b)
    (hEL : C.eL=some l) (hEU : C.eU=some u) (hDomain : C.domain ⊆ Icc l u)
    (hLower : ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (Y : Set _))
    (hDrivers : iIndepFun (fun i ω t => B i t ω) μ)
    (hDriverRead : ∀ᵐ ω ∂μ, ∀ t, noise (n+1) ω t=fun i => B i t ω)
    (hLowerK : ∀ s t, s≤t → (K n).kernel s t=Pd (t-s) (η rate (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=Ph (t-s) rate h)
    (hLink : link n=(Λ h).map (liveYProjection : Live → Y)) :
    GTIdentifiedUpper z R.isOpen L U.ref (K (n+1)) (link n) := by
  classical
  have hS : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w (some l) (some u)
      U.ref.path L.path U.ref.lowerPush U.ref.upperPush (fun _ => T)) := by
    intro T
    simpa only [hσ,hbC,hEL,hEU] using U.equation (fun _ => T)
  have hPhysical : ∀ᵐ ω ∂μ, ∀ t i, U.ref.path t ω i ∈ Icc l u :=
    U.domain.mono fun _ he t i => hDomain (he t i)
  obtain ⟨F,hF,hRead,hSDER⟩ := exists_canonicalTwoRegularReflectedSDER_of_originalRow E hS
    U.ref.adapted L.adapted U.lowerPush_adapted U.upperPush_adapted U.ref.continuous L.continuous
    U.lowerPush_continuous U.upperPush_continuous hPhysical
  letI : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hCI := gtCanonicalAdjacentInput_of_original R.isOpen z ξ K link noise L Hinput
    U.ref.path U.ref.lowerPush U.ref.upperPush B F hF hRead U.initial hDriverRead hDrivers
  have hInit := ae_canonicalOriginalRow_initial_interior hF hRead R.isOpen
    (U.initial.mono fun ω he => he.symm ▸ (ξ (n+1) ω).property)
  have hY := ae_canonicalOriginalRow_lower_interior hF hRead R.isOpen hLower
  have hInc := ae_canonicalOriginalRow_incidence hF hRead (ae_originalRow_unequalInterlaces hS)
  let z₀ : Live := TwoRegularJointRandomStage.twoRegularStrictFibrePair (z (n+1)) (StrictUnequalInitialFibre.midpoint (z (n+1)))
  let J := JActual rate h hh hPosFin hEigen
  have hfwd := hCI.forward
  rw [hLink] at hfwd
  obtain ⟨hFD,hGeom⟩ := canonicalTwoRegularDoob_randomUpper_markovFDD_of_gibbs
    F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc rate h hρ hNoise Ly hyb hh hPosFin hEigen hH
    (μ.map F) hSDER (z (n+1)) (z n) z₀ hInit hY hInc hCI.fresh hCI.independent
    (K n) J hLowerK (fun _ _ => rfl) hCI.lower_markov
    (gtAdjacentReverse (μ := μ) R.isOpen z ξ link n) hfwd hCI.reverse
  let raw (t : ℝ≥0) (ω : Ω) : Pair := (U.ref.path t ω,L.path t ω)
  have hRaw (t : ℝ≥0) : Measurable (raw t) :=
    (((U.ref.adapted t).mono (ℱ.le t)).measurable).prodMk (((L.adapted t).mono (ℱ.le t)).measurable)
  let Obs (t : ℝ≥0) (f : Path) : Live := Z z₀ t f
  have hmObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn (measurableSet_twoRegularBlockLiveCarrier _
      (isClosed_unequalInterlacing (n+1))) z₀ measurable_id).comp
        (measurable_fst.comp (ContinuousMap.measurable_eval t))
  let obs (t : ℝ≥0) := Obs t ∘ F
  have hObs (t : ℝ≥0) : StronglyMeasurable (obs t) := ((hmObs t).comp hF).stronglyMeasurable
  have hGeo := ae_of_ae_map hF.aemeasurable hGeom
  have hLive : ∀ᵐ ω ∂μ, ∀ t, raw t ω ∈ Live := by
    filter_upwards [hGeo,hRead] with ω hg hr t
    simpa only [hr t,reflectedPathValues] using (hg t).1
  have hPair (t : ℝ≥0) : (fun ω => (obs t ω).val) =ᵐ[μ] raw t := by
    filter_upwards [hLive,hRead] with ω hl hr
    change (observationIn z₀ id (F ω t).1).val=raw t ω
    rw [hr t]
    exact observationIn_coe_of_mem z₀ id _ (hl t)
  let Xarr := (gtPairOverlay z L U.ref).observe z
  have hXarr := (gtPairOverlay z L U.ref).observe_stronglyMeasurable R.isOpen z
  have hUpperObs : Xarr (n+1)=U.ref.observe (z (n+1)) := by
    funext t ω
    change observationIn (z (n+1)) id ((gtPairOverlay z L U.ref (n+1)).path t ω)=_
    rw [gtPairOverlay_upper]
    rfl
  have hLowerObs : Xarr n=L.observe (z n) := by
    funext t ω
    change observationIn (z n) id ((gtPairOverlay z L U.ref n).path t ω)=_
    rw [gtPairOverlay_lower]
    rfl
  have hInitialLaw : (μ.map F).map (label (z (n+1)))=μ.map (Xarr (n+1) 0) := by
    change (μ.map F).map (gtCanonicalUpperInitial (z (n+1)))=_
    rw [Measure.map_map (measurable_gtCanonicalUpperInitial R.isOpen _) hF]
    apply Measure.map_congr
    exact hCI.label.trans (by rw [hUpperObs]; exact (U.ref.observe_initial (z (n+1)) (ξ (n+1)) U.initial).symm)
  have hFDD := hFD.comp_measurable hF hmObs
  rw [hInitialLaw] at hFDD
  obtain ⟨_,hXi,_,_,_,_,_⟩ := actualTwoRegularUnequalDoob_randomUpper_readout
    F₀ hlu hNull₀ Lb hb R G hc μ (μ.map (Xarr (n+1) 0)) (z (n+1)) rate h hh hPosFin hEigen hH
    raw hRaw obs hObs J (fun _ _ => rfl) hFDD hLive hPair
  have hUpper (t : ℝ≥0) : (fun ω => (raw t ω).1) =ᵐ[μ] fun ω => (Xarr (n+1) t ω).val := by
    rw [hUpperObs]
    exact (hXi t).mono fun ω hh => (observationIn_coe_of_mem (z (n+1)) id _ hh).symm
  have hLowerEq (t : ℝ≥0) : (fun ω => (raw t ω).2) =ᵐ[μ] fun ω => (Xarr n t ω).val := by
    rw [hLowerObs]
    exact hLower.mono fun ω hh => (observationIn_coe_of_mem (z n) id _ (hh t)).symm
  let Dpair := actualTwoRegular_adjacentPairData_of_markovFDD F₀ hlu hNull₀ Lb hb R G hc
    μ Xarr hXarr K (z (n+1)) rate h hh hPosFin hEigen hH raw hRaw obs hObs J
    (fun _ _ => rfl) hUpperK hFDD hLive hPair hUpper hLowerEq
  apply GTIdentifiedUpper.of_pairData z R.isOpen L U.ref K (link n)
    (hLink.symm ▸ Dpair)
  exact hXi

end InterlacingDiffusions.Stochastic.ScalarStartLaw
