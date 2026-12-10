module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCompatibleBarrier
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvivalNonregularLinked
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvivalOneRegularLinked
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierSurvivalTwoRegularLinked
import Mathlib.Tactic

/-! The actual endpoint constructions supply the compatible continuous
barrier laws used in the source-facing triangular induction. Each initial
law is the literal normalized link mixed against an arbitrary upper law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option quotPrecheck false
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon OneWallRegularTwoLevelStage TwoRegularJointStage ScalarTwoRegularSiegmundFamily

section Nonregular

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
/-- The actual surviving lower Doob reference for the literal normalized
source link, mixed against any upper initial probability. -/
theorem nonempty_gtCompatibleBarrierLaw_nonregular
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
    (link : Kernel Xset Yset) (hLink : link = (Λ).map liveYProjection) :
    Nonempty (GTCompatibleBarrierLaw y₀ M (link ∘ₘ μ₀)) := by
  obtain ⟨Q,hQ,hSurv,hFDD⟩ := exists_nonregularLowerBarrierReference F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm y₀ μ₀ M hM
  rw [hLink]
  exact ⟨⟨Q,hQ,hFDD,hSurv⟩⟩

end Nonregular

section OneRegular

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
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
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))


local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Λ" => actualOneWallUnequalNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "H" => actualOneWallUnequalNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen


include X₀ D L hb hρ hNoise q₀ huv hSigma in
/-- The actual surviving lower Doob reference for the literal normalized
source link, mixed against any upper initial probability. -/
theorem nonempty_gtCompatibleBarrierLaw_oneRegular
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hNorm : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : Measure Xi) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (link : Kernel Xi Y) (hLink : link = (Λ h).map liveYProjection) :
    Nonempty (GTCompatibleBarrierLaw y₀ M (link ∘ₘ ν)) := by
  obtain ⟨Q,hQ,hSurv,hFDD⟩ := exists_oneRegularLinkedLowerBarrierReference X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma z₀ y₀ rate h hh hPos hEigen hNorm ν M hM
  rw [hLink]
  exact ⟨⟨Q,hQ,hFDD,hSurv⟩⟩

end OneRegular

section TwoRegular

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
  (hc : c ∈ Ioo l u) {n : ℕ}

local notation "A" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Rd" => dualInteriorRegular (E := E)
local notation "kd" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc kd
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc kd


local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n


include F₀ hlu Lb hb R Dₗ Dᵤ in
/-- The actual surviving lower Doob reference for the literal normalized
source link, mixed against any upper initial probability. -/
theorem nonempty_gtCompatibleBarrierLaw_twoRegular
    (z₀ : Live) (y₀ : Y) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hNorm : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : Measure Xi) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Y)
    (hM : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (link : Kernel Xi Y) (hLink : link = (Λ h).map liveYProjection) :
    Nonempty (GTCompatibleBarrierLaw y₀ M (link ∘ₘ ν)) := by
  obtain ⟨Q,hQ,hSurv,hFDD⟩ := exists_twoRegularLinkedLowerBarrierReference F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc z₀ y₀ rate h hh hPos hEigen hNorm ν M hM
  rw [hLink]
  exact ⟨⟨Q,hQ,hFDD,hSurv⟩⟩

end TwoRegular

end InterlacingDiffusions.Stochastic.ScalarStartLaw
