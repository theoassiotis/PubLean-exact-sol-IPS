module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalTwoRegularLaw
public import InterlacingDiffusions.Kernel.HistoryConditionalLaw

/-! Physical row readouts for the two-regular joint FDD under an arbitrary
upper initial law, including the complete actual upper observation history. -/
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

private def elapsedTransitionFamily {T : Type*} [MeasurableSpace T]
    (U : ℝ≥0 → Kernel T T)
    (hU : U 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (U t)) ∧
      ∀ s t, U (s+t) = U t ∘ₖ U s) : MarkovTransitionFamily T where
  kernel s t := U (t-s)
  markov s t := hU.2.1 _
  identity s := by rw [tsub_self,hU.1]
  composition s t r hst htr := by
    rw [← hU.2.2,add_comm,tsub_add_tsub_cancel htr hst]

/-! The initial upper law is arbitrary; physical walls remain in Live. -/
theorem actualTwoRegularUnequalDoob_randomUpper_readout
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ν₀ : Measure Xi) [IsProbabilityMeasure ν₀] (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (raw : ℝ≥0 → Ω → Pair) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ ν₀) M)
    (hPhysical : ∀ᵐ ω ∂ν, ∀ t, raw t ω ∈ Live)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[ν] raw t)
    :
    let X (t : ℝ≥0) (ω : Ω) := (raw t ω).1
    let Yobs (t : ℝ≥0) (ω : Ω) := liveYProjection (Z t ω)
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hRaw t)).stronglyMeasurable
    (∀ t, ∀ᵐ ω ∂ν, (Yobs t ω).val = (raw t ω).2) ∧
      (∀ t, ∀ᵐ ω ∂ν, X t ω ∈ (Xi : Set XA)) ∧
      ν.map (X 0) = ν₀.map (Subtype.val : Xi → XA) ∧
      ν.map (Yobs 0) = (Λ h ∘ₘ ν₀).map (liveYProjection : Live → Y) ∧
      (∃ (U : MarkovTransitionFamily Y) (hY : ∀ t, StronglyMeasurable (Yobs t)),
        (∀ s t, U.kernel s t = Pd (t-s) (η rate (t-s)) h) ∧
        HasNaturalMarkovProperty ν Yobs hY U) ∧
      (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
        ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
          fun ω => ∫ a, f a.val ∂Ph (t-s) rate h (observationIn x id (X s ω))) ∧
      (∀ (t : ℝ≥0) (f : Y → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
        ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
          fun ω => ∫ y, f y ∂(Λ h (observationIn x id (X t ω))).map (liveYProjection : Live → Y)) := by
  intro X Yobs hX
  let μ : Measure Live := Λ h ∘ₘ ν₀
  let _ : IsMarkovKernel (Λ h) :=
    actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let _ : IsProbabilityMeasure μ := inferInstance
  let i : Xi → XA := Subtype.val
  let r : XA → Xi := observationIn x id
  let φ : Live → Xi := twoRegularInteriorUpperObservation x
  have hXi : MeasurableSet (Xi : Set XA) := (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet
  have hY (t : ℝ≥0) : StronglyMeasurable (Yobs t) :=
    (measurable_liveYProjection.comp (hZ t).measurable).stronglyMeasurable
  have hr : Measurable r := measurable_observationIn hXi x measurable_id
  have hi : Measurable i := measurable_subtype_coe
  have hLeft : Function.LeftInverse r i := fun v =>
    Subtype.ext (observationIn_coe_of_mem x id v.val v.property)
  have hφ : Measurable φ := measurable_twoRegularInteriorUpperObservation x
  have hSupport (v : Xi) : ∀ᵐ z ∂Λ h v, φ z = v :=
    ae_actualTwoRegularUnequalNormalizedLink_projection R hc h hh x v
  have hLawAt (t : ℝ≥0) : ν.map (Z t) = Qh t (η rate t) h ∘ₘ μ := by
    have h := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
    simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
      observedChain,hMK] using h
  have hXiAt (t : ℝ≥0) : ∀ᵐ ω ∂ν, (Z t ω).val.1 ∈ (Xi : Set XA) := by
    have hEvent : MeasurableSet {z : Live | z.val.1 ∈ (Xi : Set XA)} :=
      (measurable_fst.comp measurable_subtype_coe) hXi
    rw [← ae_map_iff (hZ t).measurable.aemeasurable hEvent]
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hFDD.initial]
      exact Measure.ae_comp_of_ae_ae hEvent (Eventually.of_forall fun v =>
        (ae_actualTwoRegularUnequalNormalizedLink_upper R hc h hh v).mono fun z hz => hz ▸ v.property)
    · rw [hLawAt,ae_iff]
      change (μ.bind (Qh t (η rate t) h)) {z : Live | z.val.1 ∈ (Xi : Set XA)}ᶜ = 0
      rw [Measure.bind_apply hEvent.compl (Qh t (η rate t) h).aemeasurable]
      exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z => ae_iff.mp
        (F₀.actualTwoRegularUnequalYDoobKernel_ae_upper_strictInterior hlu hNull₀ Lb hb R G hc ht rate h hh z))
  have hEq (t : ℝ≥0) : i ∘ φ ∘ Z t =ᵐ[ν] X t := by
    filter_upwards [hXiAt t,hPair t] with ω hxt hft
    exact (twoRegularInteriorUpperObservation_eq_of_mem x (Z t ω) hxt).trans (congrArg Prod.fst hft)
  let P := elapsedTransitionFamily (fun t => Ph t rate h)
    (F₀.actualTwoRegularUnequalUpperDoobKernel_semigroup (n := n) hlu hNull₀ Lb hb R G hc
      rate h hh hEigen hH)
  let U := elapsedTransitionFamily (fun t => Pd t (η rate t) h)
    (actualFellerKMDoobKernel_semigroup G Rd hNull₀ hc hkhat (η rate) h hh hPosFin
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_add rate) hEigen)
  have hInter (s t : ℝ≥0) (_ : s ≤ t) : Λ h ∘ₖ P.kernel s t = M.kernel s t ∘ₖ Λ h := by
    change Λ h ∘ₖ Ph (t-s) rate h = M.kernel s t ∘ₖ Λ h
    rw [hMK]
    exact (F₀.actualTwoRegularUnequalWeightedDoob_intertwining hlu hNull₀ Lb hb R G hc
      rate h hh hPosFin hEigen hH (t-s)).2.2.2
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ ν₀) M := hFDD
  have hUpperMeas (t : ℝ≥0) : StronglyMeasurable (φ ∘ Z t) :=
    (hφ.comp (hZ t).measurable).stronglyMeasurable
  have ⟨hUpperInit,hUpperMarkov⟩ := markovFunctions_process ν ν₀ P M (Λ h) φ
    hφ hSupport hInter Z (fun t => (hZ t).measurable) hUpperMeas hInitialFDD
  have hJoint := hasNaturalMarkovProperty_of_markovFDD ν μ M Z hZ hFDD
  have hLower := hJoint.project ν Z hZ M liveYProjection measurable_liveYProjection hY U
    (fun s t _ => by
      rw [hMK]
      exact (F₀.actualTwoRegularUnequalYDoobKernel_projection hlu hNull₀ Lb hb R G hc
        (t-s) rate h hh hPosFin (hEigen (t-s))).2.2)
  have hLowerLiteral (t : ℝ≥0) : ∀ᵐ ω ∂ν, (Yobs t ω).val = (raw t ω).2 :=
    (hPair t).mono fun _ hω => congrArg Prod.snd hω
  have hXiLiteral (t : ℝ≥0) : ∀ᵐ ω ∂ν, X t ω ∈ (Xi : Set XA) :=
    by
      filter_upwards [hXiAt t,hPair t] with ω hx hp
      change (raw t ω).1 ∈ (Xi : Set XA)
      rwa [← congrArg Prod.fst hp]
  refine ⟨hLowerLiteral,hXiLiteral,?_,?_,⟨U,hY,fun _ _ => rfl,hLower⟩,?_,?_⟩
  · change ν.map (φ ∘ Z 0) = ν₀ at hUpperInit
    rw [← Measure.map_congr (hEq 0),← Measure.map_map hi (hUpperMeas 0).measurable,hUpperInit]
  · change ν.map (liveYProjection ∘ Z 0) = μ.map liveYProjection
    rw [← Measure.map_map measurable_liveYProjection (hZ 0).measurable,hFDD.initial]
  · intro s t hst f hf C hC
    exact ambient_markov_condExp_of_ae_observation ν X hX
      (fun t => φ ∘ Z t) hUpperMeas i hi r hr hLeft hEq P hUpperMarkov s t hst f hf C hC
  · intro t f hf C hC
    have hp := ambient_fibre_posterior_of_ae_observation ν ν₀ X
      hX Z (fun t => (hZ t).measurable)
      φ hφ i hi r hr hLeft hEq P M (Λ h) hSupport hInter hInitialFDD
      t (f ∘ liveYProjection) (hf.comp measurable_liveYProjection) C
      (fun z => hC (liveYProjection z))
    change ν[(fun ω => f (Yobs t ω)) | Filtration.natural X hX t] =ᵐ[ν]
      fun ω => ∫ y, f y ∂(Λ h (r (X t ω))).map (liveYProjection : Live → Y)
    simp only [integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable]
    dsimp only [Yobs,Function.comp_apply] at hp ⊢
    exact hp


/-- The posterior is the literal physical lower row conditional on the
whole actual upper history, including every physical wall visit. -/
theorem actualTwoRegularUnequalDoob_randomUpper_physical_history_posterior
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ν₀ : Measure Xi) [IsProbabilityMeasure ν₀] (x : Xi) (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (raw : ℝ≥0 → Ω → Pair) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ ν₀) M)
    (hPhysical : ∀ᵐ ω ∂ν, ∀ t, raw t ω ∈ Live)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[ν] raw t)
    : ∀ t : ℝ≥0, HasCondDistrib (fun ω => (raw t ω).2)
      (fun ω (s : Iic t) => (raw s.val ω).1)
      ((((Λ h).map (fun z : Live => z.val.2)).comap (observationIn x id)
        (measurable_observationIn (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet x measurable_id)).comap
          (fun p : Iic t → XA => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) ν := by
  letI : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  obtain ⟨hYEq,_,_,_,_,_,hPost⟩ := actualTwoRegularUnequalDoob_randomUpper_readout
    F₀ hlu hNull₀ Lb hb R G hc ν ν₀ x rate h hh hPosFin hEigen hH
    raw hRaw Z hZ M hMK hFDD hPhysical hPair
  let X (t : ℝ≥0) (ω : Ω) := (raw t ω).1
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hRaw t)).stronglyMeasurable
  let r : XA → Xi := observationIn x id
  have hr : Measurable r := measurable_observationIn
    (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet x measurable_id
  have hy : Measurable (fun z : Live => z.val.2) := measurable_snd.comp measurable_subtype_coe
  let K : Kernel XA (Fin (n+1) → ℝ) := ((Λ h).map (fun z : Live => z.val.2)).comap r hr
  letI : IsMarkovKernel ((Λ h).map (fun z : Live => z.val.2)) := Kernel.IsMarkovKernel.map (Λ h) hy
  letI : IsMarkovKernel K := inferInstance
  intro t
  apply hasCondDistrib_of_natural_posterior ν X hX t (fun ω => (raw t ω).2)
    (measurable_snd.comp (hRaw t)) K
  intro f hf C hC
  have hp := hPost t (fun y : Y => f y.val) (hf.comp measurable_subtype_coe) C (fun y => hC y.val)
  have he : (fun ω => f ((liveYProjection (Z t ω)).val)) =ᵐ[ν] fun ω => f (raw t ω).2 :=
    (hYEq t).mono fun ω he => congrArg f he
  have hCond := condExp_congr_ae (m := Filtration.natural X hX t) he
  have hread : (fun ω => ∫ y : Y, f y.val ∂(Λ h (r (X t ω))).map (liveYProjection : Live → Y)) =
      (fun ω => ∫ y, f y ∂K (X t ω)) := by
    funext ω
    rw [show K (X t ω) = (Λ h (r (X t ω))).map (fun z : Live => z.val.2) from
      (Kernel.comap_apply _ hr (X t ω)).trans (Kernel.map_apply _ hy _)]
    have hmap : (((Λ h (r (X t ω))).map (liveYProjection : Live → Y)).map (Subtype.val : Y → Fin (n+1) → ℝ)) =
        (Λ h (r (X t ω))).map (fun z : Live => z.val.2) := by
      rw [Measure.map_map (show Measurable (Subtype.val : Y → Fin (n+1) → ℝ) from measurable_subtype_coe)
        (show Measurable (liveYProjection : Live → Y) from measurable_liveYProjection)]
      rfl
    have hmi := integral_map_of_stronglyMeasurable
      (show Measurable (Subtype.val : Y → Fin (n+1) → ℝ) from measurable_subtype_coe) hf.stronglyMeasurable
      (μ := (Λ h (r (X t ω))).map (liveYProjection : Live → Y))
    rw [hmap] at hmi
    exact hmi.symm
  rw [hread] at hp
  exact hCond.symm.trans hp


end InterlacingDiffusions.Stochastic.TwoRegularJointStage
