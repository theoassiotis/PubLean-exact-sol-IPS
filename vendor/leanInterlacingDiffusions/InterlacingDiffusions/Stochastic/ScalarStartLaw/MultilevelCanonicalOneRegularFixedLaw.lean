module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedDoobReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobPairLaw
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedLaw

/-! Read the supplied fixed-start one-wall Theorem 2.19 as exact joint
chronological finite-dimensional laws on the original physical carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option Elab.async false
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "Z0" => fun x => regularStrictFibrePair (wall := wall) x R.ordConnected
  (StrictUnequalInitialFibre.midpoint x)

include hSigma huv q₀ in
/-- The supplied fixed-start one-wall theorem gives the exact physical joint
FDD for any receiving transition family with the same literal kernels.
The endpoint is retained in the all-time physical readout. -/
theorem suppliedOneRegularDoob_fibre_markovFDD
    (x : Xi) (z₀ : Live) (rate : ℝ) (h : Y → ℝ≥0∞)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w isLower wall x.val)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (eff rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (eff rate (t-s)) h)
    (hLowerFDD : HasMarkovFiniteDimensionalLaws P S.lower ((Λ h x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws P (fun t ω => observationIn z₀ id (S.observation t ω)) (Λ h x) J ∧
      (∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ Live ∧ StrictMono (S.upper t ω)) ∧
      (∀ t, ∀ᵐ ω ∂P, S.upper t ω ∈ (Xi : Set XA)) := by
  letI : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  have hY (t : ℝ≥0) : StronglyMeasurable (S.lower t) :=
    (S.lower_adapted t).mono (ℱ.le t)
  have hLowerMarkov := hasNaturalMarkovProperty_of_markovFDD P _ M S.lower hY hLowerFDD
  have hLaw := suppliedOneWallUnequalDoob_markov X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma x rate h Ly hyb hh hPosFin hEigen hH S M hY
    hLowerMarkov hLowerK hLowerFDD.initial
  obtain ⟨hPhysical,hInterior,_,hInitial,⟨MJ,hObs,hKJ,hNatur⟩,_,_⟩ := hLaw
  let Obs (t : ℝ≥0) (ω : Ω) := observationIn (Z0 x) id (S.observation t ω)
  have hNatur' : HasNaturalMarkovProperty P Obs hObs J := by
    intro s t hst f hf N hN
    have he := hNatur s t hst f hf N hN
    rw [hKJ s t,← hJointK s t] at he
    exact he
  have hFDD : HasMarkovFiniteDimensionalLaws P Obs (Λ h x) J :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event P _ J
      (Filtration.natural Obs hObs) Obs
      (fun t => (Filtration.stronglyAdapted_natural hObs t).measurable) hInitial
      (fun s t hst Cev hCev => natural_markov_future_law P J Obs hObs hNatur' s t hst Cev hCev)
  have he (t : ℝ≥0) : Obs t =ᵐ[P] (fun ω => observationIn z₀ id (S.observation t ω)) := by
    filter_upwards [hPhysical] with ω hf
    exact Subtype.ext ((hf t).2.2.trans (observationIn_coe_of_mem z₀ id _ (hf t).1).symm)
  exact ⟨hFDD.congr_observations he,hPhysical.mono fun ω hf t => ⟨(hf t).1,(hf t).2.1⟩,hInterior⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
