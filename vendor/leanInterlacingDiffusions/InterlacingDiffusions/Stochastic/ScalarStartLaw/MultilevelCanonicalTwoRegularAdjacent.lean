module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelArrayLaw

/-! The actual two-regular ordinary unequal law plugs into the uniform
adjacent-pair array interface with the literal source intertwining. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory Function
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
local notation "Lw" => actualTwoRegularInteriorWeightedFibreKernel a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull₀ hc hkhat
local notation "Qh" => F₀.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Ph" => (fun (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) =>
  letI := F₀.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull₀ Lb hb R t
  hTransform (F₀.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull₀ Lb hb R t) (η rate t) (H h))
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) G Rd hNull₀ hc hkhat

local notation "Rows" => fun m : ℕ => interiorStrictChamber (Ioo l u) (m+1)

/-- The two-wall physical pair law supplies AdjacentPairData. The physical
upper row may visit a regular wall; only each deterministic-time typed
observation is used to identify the array row and its entire history. -/
def actualTwoRegular_adjacentPairData_of_markovFDD
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ m, ℝ≥0 → Ω → Rows m) (hX : ∀ m t, StronglyMeasurable (X m t))
    (P : ∀ m, MarkovTransitionFamily (Rows m))
    (x₀ : Xi) (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t*h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (raw : ℝ≥0 → Ω → Pair) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (J : MarkovTransitionFamily Live)
    (hJointK : ∀ s t, J.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hUpperK : ∀ s t, s≤t → (P (n+1)).kernel s t = Ph (t-s) rate h)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ h ∘ₘ μ.map (X (n+1) 0)) J)
    (hPhysical : ∀ᵐ ω ∂μ, ∀ t, raw t ω ∈ Live)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[μ] raw t)
    (hUpper : ∀ t, (fun ω => (raw t ω).1) =ᵐ[μ] fun ω => (X (n+1) t ω).val)
    (hLower : ∀ t, (fun ω => (raw t ω).2) =ᵐ[μ] fun ω => (X n t ω).val) :
    Multilevel.AdjacentPairData μ X P n ((Λ h).map (liveYProjection : Live → Y)) Live := by
  letI : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  letI : IsProbabilityMeasure (μ.map (X (n+1) 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX (n+1) 0).aemeasurable).mpr inferInstance
  obtain ⟨_,hXi,_,_,_,_,_⟩ := actualTwoRegularUnequalDoob_randomUpper_readout
    F₀ hlu hNull₀ Lb hb R G hc μ (μ.map (X (n+1) 0)) x₀ rate h hh hPosFin hEigen hH
    raw hRaw Z hZ J hJointK hFDD hPhysical hPair
  refine {
    obs := Z
    obs_measurable := fun t => (hZ t).measurable
    upper := twoRegularInteriorUpperObservation x₀
    upper_measurable := measurable_twoRegularInteriorUpperObservation x₀
    upper_eq := ?_
    lower := liveYProjection
    lower_measurable := measurable_liveYProjection
    lower_eq := ?_
    transition := J
    jointLink := Λ h
    link_markov := inferInstance
    lower_link := rfl
    support := fun x => ae_actualTwoRegularUnequalNormalizedLink_projection R hc h hh x₀ x
    intertwining := ?_
    law := hFDD }
  · intro t
    filter_upwards [hXi t,hPair t,hUpper t] with ω hx hp hu
    apply Subtype.ext
    have hz : (Z t ω).val.1 ∈ (Xi : Set XA) := (congrArg Prod.fst hp).symm ▸ hx
    exact (twoRegularInteriorUpperObservation_eq_of_mem x₀ (Z t ω) hz).trans
      ((congrArg Prod.fst hp).trans hu)
  · intro t
    filter_upwards [hPair t,hLower t] with ω hp hl
    exact Subtype.ext ((congrArg Prod.snd hp).trans hl)
  · intro s t hst
    rw [hUpperK s t hst,hJointK s t]
    exact (F₀.actualTwoRegularUnequalWeightedDoob_intertwining hlu hNull₀ Lb hb R G hc
      rate h hh hPosFin hEigen hH (t-s)).2.2.2

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
