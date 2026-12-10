module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFromGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularGibbs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalOneRegularFixedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw

/-! Actual physical upper Markov and full-upper-history lower posterior
readouts for the canonical one-regular pair with arbitrary initial upper law. -/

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

/-- The actual random-upper one-regular pair law follows from the lower
Markov law and the forward/reverse Gibbs readouts. There is no supplied
conditional pair law or conditional lower-FDD premise. Both regular-wall
orientations and the literal physical readout are retained. -/
theorem canonicalOneRegularDoob_randomUpper_physical_readout_of_gibbs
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
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (eff rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (eff rate (t-s)) h)
    (hLowerMarkov : HasNaturalMarkovProperty (μ.map (fun f => canonicalReflectedLowerRow.comp f))
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) M)
    (rev : Kernel Y Xi) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun f : Path => observationIn y₀ id (f 0).1.2) (label x₀)
      ((Λ h).map liveYProjection) μ)
    (hReverse : HasCondDistrib (label x₀) (fun f => canonicalReflectedLowerRow.comp f)
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    let X (t : ℝ≥0) (f : Path) := (f t).1.1
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
      (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
    let K : Kernel XA Y := ((Λ h).map (liveYProjection : Live → Y)).comap
      (observationIn x₀ id) (measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet x₀ measurable_id)
    HasMarkovFiniteDimensionalLaws μ (Z z₀) ((Λ h) ∘ₘ μ.map (label x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (X t f) ∧ (Z z₀ t f).val = (f t).1) ∧
      (∀ t, ∀ᵐ f ∂μ, X t f ∈ (Xi : Set XA)) ∧
      μ.map (X 0) = (μ.map (label x₀)).map (Subtype.val : Xi → XA) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ z, ‖f z‖ ≤ (C : ℝ)) →
        μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
          fun ω => ∫ z, f z.val ∂Ph (t-s) rate h (observationIn x₀ id (X s ω))) ∧
      (∀ t : ℝ≥0, HasCondDistrib (fun f => liveYProjection (Z z₀ t f))
        (fun f (s : Iic t) => X s.val f)
        (K.comap (fun p : Iic t → XA => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ) := by
  intro X hX K
  obtain ⟨hFDD,hGeom,hInt⟩ := canonicalOneRegularDoob_randomUpper_markovFDD_of_gibbs
    X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma rate h Ly hyb hh hPos
    hEigen hNorm μ hSDER x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent M J hLowerK hJointK
    hLowerMarkov rev hLink hReverse
  have hLabel : Measurable (label x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  letI : IsProbabilityMeasure (μ.map (label x₀)) :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  let raw (t : ℝ≥0) (f : Path) := (f t).1
  have hRaw (t : ℝ≥0) : Measurable (raw t) := measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z z₀ t) :=
    ((measurable_observationIn
      (OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall) weak
        R.isOpen (isClosed_unequalInterlacing (n+1))) z₀ measurable_id).comp (hRaw t)).stronglyMeasurable
  have hPhys : ∀ᵐ f ∂μ, ∀ t, raw t f ∈ Live := hGeom.mono fun _ hf t => (hf t).1
  have hPair (t : ℝ≥0) : (fun f => (Z z₀ t f).val) =ᵐ[μ] raw t :=
    hGeom.mono fun _ hf => (hf t).2.2
  have hStrict : ∀ᵐ f ∂μ, ∀ t, StrictMono (raw t f).1 :=
    hGeom.mono fun _ hf t => (hf t).2.1
  obtain ⟨_,_,_,hInitialUpper,_,_,hUpper,_⟩ := actualOneWallUnequalDoobCoupling_readout_initialMixture
    X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma μ x₀ (μ.map (label x₀)) rate h hh hPos
    hEigen hNorm raw hRaw (Z z₀) hZ J hJointK hFDD hPhys hPair hStrict hInt
  have hPost := actualOneWallUnequalDoobCoupling_historyPosterior_initialMixture
    X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma μ x₀ (μ.map (label x₀)) rate h hh hPos
    hEigen hNorm raw hRaw (Z z₀) hZ J hJointK hFDD hPhys hPair hStrict hInt
  exact ⟨hFDD,hGeom,hInt,hInitialUpper,hUpper,hPost⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
