module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFibres
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFixedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw

/-! The actual canonical one-regular unequal pair law for an arbitrary initial
upper distribution, obtained by disintegration and the supplied fixed-start
Theorem 2.19. Both physical regular-wall orientations are retained. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallRegularTwoLevelStage ContinuousPathHorizon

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

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : A | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

local notation "XA" => (Fin (n+2) → ℝ)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Ph" => X₀.actualOneWallUnequalUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xi) (f : Path) => observationIn x₀ Prod.fst (f 0).1
local notation "Z" => fun (z₀ : Live) (t : ℝ≥0) (f : Path) => observationIn z₀ id (f t).1

/-- The actual canonical one-regular pair law for an arbitrary initial upper
law. Both physical orientations are covered. The all-time pair readout keeps
the reflecting wall, and fixed-time upper observations are interior almost surely. -/
theorem canonicalOneRegularDoob_randomUpper_markovFDD
    (rate : ℝ) (h : Y → ℝ≥0∞)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hNorm : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalOneWallReflectedSDER μ a b I w isLower wall)
    (x₀ : Xi) (y₀ : Y) (z₀ : Live)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ (Xi : Set XA))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ (Y : Set _))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (κ : Kernel Xi YP) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f) (label x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (eff rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (eff rate (t-s)) h)
    (hLowerFDD : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((Λ h x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) ((Λ h) ∘ₘ μ.map (label x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1 ∧ (Z z₀ t f).val = (f t).1) ∧
      (∀ t, ∀ᵐ f ∂μ, (f t).1.1 ∈ (Xi : Set XA)) := by
  let C := condDistrib id (label x₀) μ
  have hm : Measurable (label x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  have hC : HasCondDistrib id (label x₀) C μ :=
    ⟨(hm.prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib hm.aemeasurable measurable_id.aemeasurable).symm⟩
  have hν := measure_eq_comp_of_condDistrib_id μ (label x₀) C hC
  have hYP (x : Xi) : (((Λ h).map liveYProjection) x) = (Λ h x).map liveYProjection :=
    Kernel.map_apply _ measurable_liveYProjection x
  have hLowerFDD' : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        (((Λ h).map liveYProjection) x) M := by
    simpa only [hYP] using hLowerFDD
  have hSys := exists_canonicalOneRegular_transformed_system_on_fibres μ R W D hSDER x₀ y₀ hInitial hY
    hInc κ ((Λ h).map liveYProjection) M C hC hPath hFresh hIndependent hLowerFDD'
  have hYFib := Measure.ae_ae_of_ae_comp (hν ▸ hY)
  have hOut : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (C x) (Z z₀) (Λ h x) J ∧
      (∀ᵐ f ∂C x, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1) ∧
      (∀ t, ∀ᵐ f ∂C x, (f t).1.1 ∈ (Xi : Set XA)) := by
    filter_upwards [hSys,hYFib] with x hx hy
    obtain ⟨hB,hInd,U,hU,hL,hFDD⟩ := hx
    have hFDD' : HasMarkovFiniteDimensionalLaws (C x) U.lower ((Λ h x).map liveYProjection) M := by
      simpa only [hYP] using hFDD
    obtain ⟨hD,hGeom,hInt⟩ := suppliedOneRegularDoob_fibre_markovFDD
      X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma x z₀ rate h Ly hyb
      hh hPos hEigen hNorm U M J hLowerK hJointK hFDD'
    have hp : ∀ᵐ f ∂C x, ∀ t, (U.lower t f).val = (f t).1.2 := by
      filter_upwards [hy] with f hf t
      rw [hL]
      exact observationIn_coe_of_mem _ _ _ (hf t)
    have hObs : ∀ᵐ f ∂C x, ∀ t, U.observation t f = (f t).1 := by
      filter_upwards [hp] with f hf t
      exact Prod.ext (congrFun (congrFun hU t) f) (hf t)
    refine ⟨hD.congr_observations (fun t => ?_),?_,?_⟩
    · filter_upwards [hObs] with f he
      rw [he t]
    · filter_upwards [hGeom,hObs] with f hf he t
      exact ⟨he t ▸ (hf t).1,by rw [← show U.upper t f = (f t).1.1 from congrFun (congrFun hU t) f]; exact (hf t).2⟩
    · intro t
      simpa only [hU] using hInt t
  have hZ (t : ℝ≥0) : Measurable (Z z₀ t) :=
    (measurable_observationIn
      (OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak
        R.isOpen (isClosed_unequalInterlacing (n+1))) z₀ measurable_id).comp
      (measurable_fst.comp (ContinuousMap.measurable_eval t))
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hLC : IsLocallyClosed (Live : Set A) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      (isLocallyClosed_oneWall_physicalSpace W hSide) R.isOpen.isLocallyClosed
  have hPair := ((canonicalReflectedPair : C(Val,A)).continuous_postcomp (X := ℝ≥0)).measurable
  have hX := (⟨fun e : Val => e.1.1,continuous_fst.comp continuous_fst⟩ :
    C(Val,XA)).continuous_postcomp (X := ℝ≥0)
  have hMeasLive : MeasurableSet {f : Path | ∀ t, (f t).1 ∈ Live} :=
    hPair (measurableSet_continuousPath_all_time_mem hLC)
  have hMeasStrict : MeasurableSet {f : Path | ∀ t, StrictMono (f t).1.1} :=
    hX.measurable (measurableSet_continuousPath_all_time_mem (isOpen_strictChamber (n+2)).isLocallyClosed)
  have hMeas : MeasurableSet {f : Path | ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1} := by
    have he : {f : Path | ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1} =
        {f : Path | ∀ t, (f t).1 ∈ Live} ∩ {f : Path | ∀ t, StrictMono (f t).1.1} := by
      ext f
      simp only [mem_inter_iff,mem_ofPred_eq,forall_and]
    rw [he]
    exact hMeasLive.inter hMeasStrict
  have hGeom := Measure.ae_comp_of_ae_ae hMeas (hOut.mono fun _ hx => hx.2.1)
  have hGeom' : ∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1 := by
    simpa only [← hν] using hGeom
  refine ⟨?_,?_,?_⟩
  · nth_rewrite 1 [hν]
    exact hasMarkovFiniteDimensionalLaws_initialMixture (μ.map (label x₀)) C (Λ h)
      (Z z₀) hZ J (hOut.mono fun _ hx => hx.1)
  · exact hGeom'.mono fun f hf t => ⟨(hf t).1,(hf t).2,observationIn_coe_of_mem z₀ id _ (hf t).1⟩
  · intro t
    have htM : MeasurableSet {f : Path | (f t).1.1 ∈ (Xi : Set XA)} :=
      (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet.preimage
        (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
    have ht := Measure.ae_comp_of_ae_ae htM (hOut.mono fun _ hx => hx.2.2 t)
    simpa only [← hν] using ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
