module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvivalMixture
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
import Mathlib.Tactic

/-! Genuine nonregular lower reference laws, constructed from the checked
fixed-upper-start continuous Doob couplings and mixed through their actual
normalized initial fibre kernel. No supplied barrier survival is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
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
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

open ContinuousPathHorizon

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xset) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair
local notation "yDoob" => fun d => actualFellerKMDoobKernel G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) d (η d) h
local notation "w" => InterlacingWallIndices.unequal (n+1)

local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,Val)
local notation "YP" => C(ℝ≥0,Fin (n+1) → ℝ)
local notation "label" => fun (x₀ : Xset) (f : Path) => observationIn x₀ Prod.fst (f 0).1

include F₀ in
/-- The actual normalized fixed-upper-start coupling constructs a surviving
continuous lower reference with precisely the linked initial law. -/
theorem exists_nonregularFixedLowerBarrierReference
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (x : Xset) (y₀ : Yset)
    (M : MarkovTransitionFamily Yset)
    (hM : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s)) :
    ∃ Q : Measure YP, IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (Yset : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t))
        ((Λ x).map liveYProjection) M := by
  let Idx := Fin (n+2) ⊕ Fin (n+1)
  let P := constructedBrownianDriverMeasure Idx
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Idx
  let B := constructedBrownianDriver Idx
  have hbasis := constructedBrownianDrivers_contract Idx
  have hBm (i : Idx) (t : ℝ≥0) : Measurable (B i t) :=
    ((hbasis.2.1 i t).mono ((constructedBrownianDriverFiltration Idx).le t)).measurable
  obtain ⟨C,ν,F,hν,_hSDER,_hVInd,_hBB,_hBY,_hInter,_hF,_hWindow,_hLaw,
      _hX,hYJ,_hInitX,_hInitY,hInitJ,_hJoint,_hUpper,ML,hY,hKY,hNatural⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC F₀ G₀ R hNull hc hk P B hbasis.1 hBm
      (constructedBrownianDrivers_iIndepFun_paths Idx) x rate h hv hLower hUpper
      Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
  let : IsProbabilityMeasure ν := hν
  let z₀ : S := StrictUnequalInitialFibre.pair R.ordConnected (StrictUnequalInitialFibre.midpoint x)
  let Yobs (t : ℝ≥0) (f : Path) := observationIn (liveYProjection z₀) (fun z : Val => z.1.2) (f t)
  let Jobs (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : Val => z.1) (f t)
  have hJM (t : ℝ≥0) : Measurable (Jobs t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_unequalInterlacing (n+1)) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
      z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hInitial : ν.map (Yobs 0) = (Λ x).map liveYProjection := by
    have he : Yobs 0 =ᵐ[ν] liveYProjection ∘ Jobs 0 := by
      filter_upwards [hYJ] with f hf
      exact Subtype.ext ((hf 0).1.trans (congrArg Prod.snd (hf 0).2).symm)
    rw [Measure.map_congr he,← Measure.map_map measurable_liveYProjection (hJM 0),hInitJ,
      Measure.dirac_bind (Λ).measurable x]
  have hTarget : HasNaturalMarkovProperty ν Yobs hY M := by
    intro s t hst f hf N hN
    have he := hNatural s t hst f hf N hN
    have hKM : ML.kernel s t = M.kernel s t := (hKY s t).trans (hM s t hst).symm
    rw [hKM] at he
    exact he
  have hFDD := markovFDD_of_natural_markov ν Yobs hY M hTarget
  rw [hInitial] at hFDD
  exact exists_lowerContinuousReference_of_readout R.isOpen y₀
    (fun z : Val => z.1.2) (continuous_snd.comp continuous_fst) ν Yobs hY
    (hYJ.mono fun f hf t => (hf t).1) ((Λ x).map liveYProjection) M hFDD

include F₀ in
/-- Mix the actual fixed-upper-start references through the actual linked
initial laws. The resulting lower reference is constructed for every upper
initial probability, without a measurable solution-selection premise. -/
theorem exists_nonregularLowerBarrierReference
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (y₀ : Yset) (μ₀ : Measure Xset) [IsProbabilityMeasure μ₀]
    (M : MarkovTransitionFamily Yset)
    (hM : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s)) :
    ∃ Q : Measure YP, IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t : ℝ≥0, f t ∈ (Yset : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn y₀ id (f t))
        (((Λ).map liveYProjection) ∘ₘ μ₀) M := by
  choose ν hν hSurv hFDD using fun x =>
    exists_nonregularFixedLowerBarrierReference F₀ G₀ R hNull hc hk rate h hv hLower hUpper
      Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm x y₀ M hM
  let _ (x : Xset) : IsProbabilityMeasure (ν x) := hν x
  apply exists_lowerContinuousReference_initialMixture R.isOpen y₀ ν
    ((Λ).map liveYProjection) M hSurv _ μ₀
  intro x
  rw [Kernel.map_apply _ measurable_liveYProjection]
  exact hFDD x

include F₀ in
/-- The nonregular compatibility case has an actual all-time surviving
reference with the mixed Gibbs lower initial distribution. -/
theorem ae_barrier_interior_nonregular_of_compatible_law
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hNorm : ∀ x' : Xset, 0 < H x' ∧ H x' < ∞)
    (y₀ : Yset) (μ₀ : Measure Xset) [IsProbabilityMeasure μ₀]
    (M : MarkovTransitionFamily Yset)
    (hM : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → YP) (hF : Measurable F) (Z : ℝ≥0 → Ω → Yset)
    (hPhysical : ∀ t, Subtype.val ∘ Z t =ᵐ[μ] fun ω => F ω t)
    (hActual : HasMarkovFiniteDimensionalLaws μ Z (((Λ).map liveYProjection) ∘ₘ μ₀) M) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, F ω t ∈ (Yset : Set _) := by
  obtain ⟨Q,hQ,hSurv,hRef⟩ := exists_nonregularLowerBarrierReference F₀ G₀ R hNull hc hk rate h
    hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm y₀ μ₀ M hM
  let : IsProbabilityMeasure Q := hQ
  exact ae_barrier_interior_of_compatible_markov_laws R.isOpen μ F hF Q y₀ Z hPhysical
    (((Λ).map liveYProjection) ∘ₘ μ₀) M hActual hRef hSurv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
