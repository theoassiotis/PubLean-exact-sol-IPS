module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularGibbs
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
open ContinuousPathHorizon TwoRegularJointStage ScalarTwoRegularSiegmundFamily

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

include Dₗ Dᵤ in
/-- Disintegrate the genuine two-wall original SDER by its initial upper
row, apply supplied fixed-start Theorem 2.19 on every eligible fibre, then
mix the exact joint FDD. Both physical walls remain in the live carrier. -/
theorem canonicalTwoRegularDoob_randomUpper_markovFDD_of_gibbs
    (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalTwoRegularReflectedSDER μ a b l u w)
    (x₀ : Xi) (y₀ : Y) (z₀ : Live)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ (Xi : Set _))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ (Y : Set _))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (η rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hMarkov : HasNaturalMarkovProperty (μ.map (fun f : Path => canonicalReflectedLowerRow.comp f))
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) M)
    (rev : Kernel Y Xi) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun f : Path => observationIn y₀ id (f 0).1.2) (label x₀)
      ((Λ h).map liveYProjection) μ)
    (hReverse : HasCondDistrib (label x₀) (fun f : Path => canonicalReflectedLowerRow.comp f)
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) (Λ h ∘ₘ μ.map (label x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1) := by
  have hp : Measurable (fun f : Path => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := ℝ≥0)).measurable
  obtain ⟨κ,hκ,hPath,hFDD⟩ := normalizedTwoRegular_lowerPath_markovFDD_of_gibbs μ R hc
    (fun f : Path => canonicalReflectedLowerRow.comp f) hp (label x₀) y₀ M h hh hH hMarkov
    rev hLink hReverse
  letI := hκ
  exact canonicalTwoRegularDoob_randomUpper_markovFDD F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    rate h hρ hNoise Ly hyb hh hPosFin hEigen hH μ hSDER x₀ y₀ z₀ hInitial hY hInc
    κ hPath hFresh hIndependent M J hLowerK hJointK hFDD

include Dₗ Dᵤ in
/-- The joint and lower transition families are constructed from the checked
actual semigroups, so no transition-family existence is an input here. -/
theorem canonicalTwoRegularDoob_randomUpper_markovFDD_of_gibbs_actual
    (rate : ℝ) (h : Y → ℝ≥0∞)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ Ioo l u, ∀ r ∈ Ioo l u, s ≠ r →
      (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalTwoRegularReflectedSDER μ a b l u w)
    (x₀ : Xi) (y₀ : Y) (z₀ : Live)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ (Xi : Set _))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ (Y : Set _))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hMarkov : HasNaturalMarkovProperty (μ.map (fun f : Path => canonicalReflectedLowerRow.comp f))
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
        (ContinuousMap.measurable_eval t)).stronglyMeasurable) (MActual rate h hh hPosFin hEigen))
    (rev : Kernel Y Xi) [IsSFiniteKernel rev]
    (hLink : HasCondDistrib (fun f : Path => observationIn y₀ id (f 0).1.2) (label x₀)
      ((Λ h).map liveYProjection) μ)
    (hReverse : HasCondDistrib (label x₀) (fun f : Path => canonicalReflectedLowerRow.comp f)
      (rev.comap (fun f : YP => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval 0))) μ) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) (Λ h ∘ₘ μ.map (label x₀)) (JActual rate h hh hPosFin hEigen) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1) := by
  exact canonicalTwoRegularDoob_randomUpper_markovFDD_of_gibbs F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    rate h hρ hNoise Ly hyb hh hPosFin hEigen hH μ hSDER x₀ y₀ z₀ hInitial hY hInc
    hFresh hIndependent (MActual rate h hh hPosFin hEigen) (JActual rate h hh hPosFin hEigen)
    (fun _ _ _ => rfl) (fun _ _ => rfl) hMarkov rev hLink hReverse

end InterlacingDiffusions.Stochastic.ScalarStartLaw
