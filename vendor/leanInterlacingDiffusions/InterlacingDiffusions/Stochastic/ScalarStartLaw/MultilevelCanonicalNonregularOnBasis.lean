module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalNonregularAdjacent
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelIdentifiedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelAdjacentCanonicalInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalNonregular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinkSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureUnequal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity

/-! The actual nonregular ordinary unequal pair for arbitrary upper starts,
using genuine elapsed transition families and actual Gibbs lower-path input. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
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

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
local notation "Xset" => interiorStrictChamber I (n+2)
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "Fibre" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

open ContinuousPathHorizon

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "weightPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer Fibre weightPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xset) S _ _ Fibre
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) weightPair
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xset) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : S) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1


local notation "Ph" => fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) μ}

/-- The actual original unequal row has the exact nonregular Markov
and full upper-history Gibbs law on its supplied Brownian basis. -/
theorem gtIdentifiedUpper_nonregular_of_original
    {v : ℝ} (hv : v ∈ I)
    (hLowerSigma : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpperSigma : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly Kn : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kn : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (z : ∀ j, GTInteriorRow (I) j)
    (ξ : ∀ j, Ω → GTInteriorRow (I) j)
    (K : ∀ j, MarkovTransitionFamily (GTInteriorRow (I) j))
    (link : ∀ j, Kernel (GTInteriorRow (I) (j+1)) (GTInteriorRow (I) j))
    [∀ j, IsMarkovKernel (link j)]
    (noise : ∀ j, Ω → GTPhysicalPath j)
    (L : GTLiveReferenceRow μ ℱ n)
    (Hinput : GTAdjacentInput R.isOpen z ξ K link noise n L)
    (C : MultilevelUpperCoefficients)
    (U : GTConstructedUpper (B := B) (hB := hB) (hBa := hBa) (hind := hind) C (ξ (n+1)) L)
    (hσ : C.σ = fun r => Real.sqrt (2*a r)) (hbC : C.b=b)
    (hEL : C.eL=none) (hEU : C.eU=none) (hDomain : C.domain ⊆ I)
    (hLower : ∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (Yset : Set _))
    (hDrivers : iIndepFun (fun i ω t => B i t ω) μ)
    (hDriverRead : ∀ᵐ ω ∂μ, ∀ t, noise (n+1) ω t=fun i => B i t ω)
    (hLowerK : ∀ s t, s≤t → (K n).kernel s t=yDoob (t-s))
    (hUpperK : ∀ s t, s≤t → (K (n+1)).kernel s t=Ph (t-s))
    (hLink : link n=(Λ).map (liveYProjection : S → Yset)) :
    GTIdentifiedUpper z R.isOpen L U.ref (K (n+1)) (link n) := by
  classical
  have hS : ∀ T : ℝ≥0, Nonempty (MultilevelOriginalRowPrefix μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w none none
      U.ref.path L.path U.ref.lowerPush U.ref.upperPush (fun _ => T)) := by
    intro T
    simpa only [hσ,hbC,hEL,hEU] using U.equation (fun _ => T)
  have hPhysical : ∀ᵐ ω ∂μ, ∀ t i, U.ref.path t ω i ∈ I :=
    U.domain.mono fun _ he t i => hDomain (he t i)
  obtain ⟨F,hF,hRead,hSDER⟩ := exists_canonicalReflectedSDER_of_originalRow R hS
    U.ref.adapted L.adapted U.lowerPush_adapted U.upperPush_adapted U.ref.continuous L.continuous
    U.lowerPush_continuous U.upperPush_continuous hPhysical
  letI : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hCI := gtCanonicalAdjacentInput_of_original R.isOpen z ξ K link noise L Hinput
    U.ref.path U.ref.lowerPush U.ref.upperPush B F hF hRead U.initial hDriverRead hDrivers
  have hInit := ae_canonicalOriginalRow_initial_interior hF hRead R.isOpen
    (U.initial.mono fun ω he => he.symm ▸ (ξ (n+1) ω).property)
  have hY := ae_canonicalOriginalRow_lower_interior hF hRead R.isOpen hLower
  have hInc := ae_canonicalOriginalRow_incidence hF hRead (ae_originalRow_unequalInterlaces hS)
  let z₀ : S := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint (z (n+1)))
  let J := actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLowerSigma hUpperSigma
    Lb Kn hb hρ hNoise hh hPos hEigen
  have hfwd := hCI.forward
  rw [hLink] at hfwd
  have hm : Measurable (fun f : Path => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := ℝ≥0)).measurable
  obtain ⟨κ,hκ,hPath,hLowerFDD⟩ := normalizedUnequal_lowerPath_markovFDD_of_gibbs R hc h (μ.map F)
    (fun f : Path => canonicalReflectedLowerRow.comp f) hm (label (z (n+1))) (z n) (K n) hh hNorm
    hCI.lower_markov (gtAdjacentReverse (μ := μ) R.isOpen z ξ link n) hfwd hCI.reverse
  letI := hκ
  obtain ⟨hFD,hXiCan⟩ := canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    F₀ G₀ R hNull hc hk rate h hv hLowerSigma hUpperSigma Lb Ly Kn hb hyb hρ hNoise hh hPos hEigen hNorm
    (μ.map F) hSDER (z (n+1)) (z n) z₀ hInit hY hInc κ hPath hCI.fresh hCI.independent
    (K n) J hLowerK (fun _ _ => rfl) hLowerFDD
  have hGeom : ∀ᵐ f ∂μ.map F, ∀ t, (f t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
    filter_upwards [hXiCan,hY,hInc] with f hx hy hi t
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ (hi t).1 (hi t).2,
      (hy t).1,(hx t).2,(hy t).2⟩
  let raw (t : ℝ≥0) (ω : Ω) : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) := (U.ref.path t ω,L.path t ω)
  have hRaw (t : ℝ≥0) : Measurable (raw t) :=
    (((U.ref.adapted t).mono (ℱ.le t)).measurable).prodMk (((L.adapted t).mono (ℱ.le t)).measurable)
  let Obs (t : ℝ≥0) (f : Path) : S := Z z₀ t f
  have hmObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn (measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet R.isOpen.measurableSet
      (isClosed_unequalInterlacing (n+1)).measurableSet)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  let obs (t : ℝ≥0) := Obs t ∘ F
  have hObs (t : ℝ≥0) : StronglyMeasurable (obs t) := ((hmObs t).comp hF).stronglyMeasurable
  have hGeo := ae_of_ae_map hF.aemeasurable hGeom
  have hLive : ∀ᵐ ω ∂μ, ∀ t, raw t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
    filter_upwards [hGeo,hRead] with ω hg hr t
    simpa only [hr t,reflectedPathValues] using hg t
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
  have hXi (t : ℝ≥0) : ∀ᵐ ω ∂μ, U.ref.path t ω ∈ (Xset : Set _) := by
    filter_upwards [ae_of_ae_map hF.aemeasurable (hXiCan.mono fun _ he => he t),hRead] with ω hx hr
    simpa only [hr t,reflectedPathValues] using hx
  have hUpper (t : ℝ≥0) : (fun ω => (raw t ω).1) =ᵐ[μ] fun ω => (Xarr (n+1) t ω).val := by
    rw [hUpperObs]
    exact (hXi t).mono fun ω hh => (observationIn_coe_of_mem (z (n+1)) id _ hh).symm
  have hLowerEq (t : ℝ≥0) : (fun ω => (raw t ω).2) =ᵐ[μ] fun ω => (Xarr n t ω).val := by
    rw [hLowerObs]
    exact hLower.mono fun ω hh => (observationIn_coe_of_mem (z n) id _ (hh t)).symm
  let Dpair := actualNonregular_adjacentPairData_of_markovFDD F₀ G₀ R hNull hc hk rate h hv hLowerSigma hUpperSigma
    μ Xarr hXarr K (z (n+1)) hh hPos hEigen hNorm raw obs hObs J
    (fun _ _ => rfl) hUpperK hFDD hPair hUpper hLowerEq
  apply GTIdentifiedUpper.of_pairData z R.isOpen L U.ref K (link n)
    (hLink.symm ▸ Dpair)
  exact hXi

end InterlacingDiffusions.Stochastic.ScalarStartLaw
