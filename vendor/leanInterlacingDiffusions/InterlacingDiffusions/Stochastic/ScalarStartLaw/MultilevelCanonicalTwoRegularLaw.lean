module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularFibres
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

include Dₗ Dᵤ in
/-- Disintegrate the genuine two-wall original SDER by its initial upper
row, apply supplied fixed-start Theorem 2.19 on every eligible fibre, then
mix the exact joint FDD. Both physical walls remain in the live carrier. -/
theorem canonicalTwoRegularDoob_randomUpper_markovFDD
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
    (κ : Kernel Xi YP) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f) (label x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : Path => (label x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily Y) (J : MarkovTransitionFamily Live)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (η rate (t-s)) h)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hLowerFDD : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((Λ h x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (Z z₀) (Λ h ∘ₘ μ.map (label x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1 ∈ Live ∧ StrictMono (f t).1.1) := by
  letI : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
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
        (((Λ h).map liveYProjection) x) M := by simpa only [hYP] using hLowerFDD
  have hSys := exists_canonicalTwoRegular_transformed_system_on_fibres μ E R hSDER x₀ y₀ hInitial hY
    hInc κ ((Λ h).map liveYProjection) M C hC hPath hFresh hIndependent hLowerFDD'
  have hYFib := Measure.ae_ae_of_ae_comp (hν ▸ hY)
  have hOut : ∀ᵐ x ∂μ.map (label x₀),
      HasMarkovFiniteDimensionalLaws (C x) (Z z₀) (Λ h x) J ∧
      (∀ᵐ f ∂C x, ∀ t, StrictMono (f t).1.1) := by
    filter_upwards [hSys,hYFib] with x hx hy
    obtain ⟨hB,hInd,U,hU,hL,hFDD⟩ := hx
    have hFDD' : HasMarkovFiniteDimensionalLaws (C x) U.lower ((Λ h x).map liveYProjection) M := by
      simpa only [hYP] using hFDD
    obtain ⟨hD,hGeom⟩ := suppliedTwoRegularUnequalDoob_fibre_markovFDD
      F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc x z₀ rate h hρ hNoise Ly hyb hh hPosFin hEigen hH
      U M J hLowerK hJointK hFDD'
    have hp : ∀ᵐ f ∂C x, ∀ t, (U.lower t f).val = (f t).1.2 := by
      filter_upwards [hy] with f hf t
      rw [hL]
      exact observationIn_coe_of_mem _ _ _ (hf t)
    refine ⟨hD.congr_observations (fun t => ?_),hGeom.mono (fun f hf t => ?_)⟩
    · filter_upwards [hp] with f he
      simp only [SuppliedTwoRegularTransformedSystem.observation,hU,he]
    · rw [← show U.upper t f = (f t).1.1 from congrFun (congrFun hU t) f]
      exact (hf t).2
  have hZ (t : ℝ≥0) : Measurable (Z z₀ t) :=
    (measurable_observationIn (measurableSet_twoRegularBlockLiveCarrier _
      (isClosed_unequalInterlacing (n+1))) z₀ measurable_id).comp
      (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨?_,?_⟩
  · nth_rewrite 1 [hν]
    exact hasMarkovFiniteDimensionalLaws_initialMixture (μ.map (label x₀)) C (Λ h)
      (Z z₀) hZ J (hOut.mono fun _ hx => hx.1)
  · have he := (⟨fun v : Val => v.1.1,continuous_fst.comp continuous_fst⟩ :
        C(Val,Fin (n+2) → ℝ)).continuous_postcomp (X := ℝ≥0)
    have hp : MeasurableSet {f : Path | ∀ t, StrictMono (f t).1.1} :=
      he.measurable (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_strictChamber (n+2)).isLocallyClosed)
    have hStrict := Measure.ae_comp_of_ae_ae hp (hOut.mono fun _ hx => hx.2)
    rw [← hν] at hStrict
    have hClosed (i : Fin (n+2)) : ∀ᵐ f ∂μ, ∀ t, (f t).1.1 i ∈ Icc l u := by
      obtain ⟨_,_,_,_,hXi,_⟩ := hSDER i
      exact hXi.mono fun _ h t => (h t).1
    filter_upwards [hStrict,hY,hInc,ae_all_iff.mpr hClosed] with f hS hy hi hcl t
    exact ⟨⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ (hi t).1 (hi t).2,
      (hy t).1,fun i => hcl i t,(hy t).2⟩,hS t⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
