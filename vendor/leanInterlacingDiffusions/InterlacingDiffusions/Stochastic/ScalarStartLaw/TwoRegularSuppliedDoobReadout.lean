module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobCouplingPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedTransformedSystem

/-! Transfer of the literal two-wall Doob laws and fibre posterior to a
supplied physical pair with the same joint position law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon ScalarTwoRegularSiegmundFamily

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "Z0" => twoRegularDoobPositionFallback
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

/-- The supplied pair has the literal initial link and its joint Doob law.
The upper transition and lower posterior hold in the natural filtration
of the literal upper trajectories, including regular-wall visits. -/
def HasSuppliedTwoRegularUnequalDoobLaw (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞)
    (S : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x.val) : Prop :=
  let z₀ : Live := Z0 x
  let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (S.observation t ω)
  let X := S.upper
  let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (S.upper_adapted t).mono (ℱ.le t)
  (∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ Live ∧ StrictMono (X t ω) ∧ (J t ω).val = S.observation t ω) ∧
    (∀ t, ∀ᵐ ω ∂P, X t ω ∈ (Xi : Set XA)) ∧
    P.map (X 0) = Measure.dirac x.val ∧
    P.map (J 0) = Λ h x ∧
    (∃ (M : MarkovTransitionFamily Live) (hJ : ∀ t, StronglyMeasurable (J t)),
      (∀ s t, M.kernel s t = Qh (t-s) (η rate (t-s)) h) ∧
      HasNaturalMarkovProperty P J hJ M) ∧
    (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      P[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[P]
        fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
    (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
      P[(fun ω => f (S.lower t ω)) | Filtration.natural X hX t] =ᵐ[P]
        fun ω => ∫ y, f y ∂(Λ h (observationIn x id (X t ω))).map (liveYProjection : Live → Y))

/-- Equal full physical pair laws transfer the two-wall Doob conclusion to
the original supplied processes and their natural observation histories. -/
theorem hasSuppliedTwoRegularUnequalDoobLaw_of_identDistrib
    (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedTwoRegularTransformedSystem P B hB ℱ hBa hind a b l u w x.val)
    (ν : Measure C(ℝ≥0,V)) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Live)
    (hM : ∀ s t, M.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hFDD : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn (Z0 x) (fun z : V => z.1) (f t)) (Λ h x) M)
    (hLaw : IdentDistrib (fun ω t => S.observation t ω)
      (fun f : C(ℝ≥0,V) => fun t => (f t).1) P ν) :
    HasSuppliedTwoRegularUnequalDoobLaw F₀ hlu hNull₀ Lb hb R G hc
      x rate h S := by
  let _ : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let _ : IsProbabilityMeasure (Λ h x) := inferInstanceAs (IsProbabilityMeasure (Λ h x))
  let z₀ : Live := Z0 x
  let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (S.observation t ω)
  let E (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier _ (isClosed_unequalInterlacing (n+1))
  have hBorel : Measurable (observationIn z₀ id) := measurable_observationIn hS z₀ measurable_id
  have hJ (t : ℝ≥0) : StronglyMeasurable (J t) := (hBorel.comp (S.observation_measurable t)).stronglyMeasurable
  have hE (t : ℝ≥0) : Measurable (E t) :=
    (hBorel.comp measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hSame : IdentDistrib (fun ω t => J t ω) (fun f t => E t f) P ν :=
    hLaw.comp (Measurable.of_eval fun t => hBorel.comp (measurable_pi_apply t))
  have hJoint : HasMarkovFiniteDimensionalLaws P J (Λ h x) M :=
    hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hJ t).measurable) hE hSame hFDD
  have hPhysical : ∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ Live :=
    S.actual_geometry.mono fun _ ho t => by
      obtain ⟨hY,hYI,hX,hLo,hUp⟩ := ho t
      exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ hLo hUp,hY,hX,hYI⟩
  have hPair : ∀ᵐ ω ∂P, ∀ t, (J t ω).val = S.observation t ω :=
    hPhysical.mono fun ω hω t => observationIn_coe_of_mem z₀ id _ (hω t)
  have hLower (t : ℝ≥0) : (fun ω => liveYProjection (J t ω)) =ᵐ[P] S.lower t :=
    hPair.mono fun _ ho => Subtype.ext (congrArg Prod.snd (ho t))
  obtain ⟨hRank,_,hInterior,hUpperInit,_,_,hUpper,hPosterior⟩ :=
    actualTwoRegularUnequalDoobCoupling_readout F₀ hlu hNull₀ Lb hb R G hc
      P x rate h hh hPosFin hEigen hH S.observation S.observation_measurable
      J hJ M hM hJoint hPhysical (fun t => hPair.mono fun _ ho => ho t) S.upper_continuous
  refine ⟨?_,hInterior,hUpperInit,hJoint.initial,
    ⟨M,hJ,hM,hasNaturalMarkovProperty_of_markovFDD P (Λ h x) M J hJ hJoint⟩,hUpper,?_⟩
  · filter_upwards [hRank,hPair] with ω ho hv t
    exact ⟨(ho t).1,(ho t).2,hv t⟩
  · intro t f hf C hC
    have hTest : (fun ω => f (S.lower t ω)) =ᵐ[P] fun ω => f (liveYProjection (J t ω)) :=
      (hLower t).symm.mono fun _ ho => congrArg f ho
    exact (condExp_congr_ae hTest).trans (hPosterior t f hf C hC)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
