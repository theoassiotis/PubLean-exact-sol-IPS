module

public import InterlacingDiffusions.Stochastic.CanonicalEqualInteriorCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks

/-! Canonical observations and their upper-history conditional laws for the
opposite unequal carrier. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  {I : Set ℝ} {n : ℕ} (hI : IsOpen I)

local notation "Row" => (Fin n → ℝ)
local notation "LowerRow" => (Fin (n+1) → ℝ)
local notation "Pair" => Row × LowerRow
local notation "Weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet Weak I I
local notation "Chamber" => interiorStrictChamber I n
local notation "Lower" => interiorStrictChamber I (n+1)

include hI in
/-- The normalized link gives the upper-history transition and lower
posterior of the same physical observations. -/
theorem greaterYInteriorCoupling_readout
    (x : Chamber) (Λ : Kernel Chamber Live) [IsMarkovKernel Λ]
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, physicalUpperProjection x z = a)
    (M : MarkovTransitionFamily Live) (U : MarkovTransitionFamily Chamber) (V : MarkovTransitionFamily Lower)
    (hInter : ∀ s t, s ≤ t → Λ ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ)
    (hLower : ∀ s t, s ≤ t →
      liveYProjectionKernel Weak I I ∘ₖ M.kernel s t =
        V.kernel s t ∘ₖ liveYProjectionKernel Weak I I)
    (raw : ℝ≥0 → Ω → Pair) (hRaw : ∀ t, Measurable (raw t))
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ x) M)
    (hPair : ∀ t, (fun ω => (Z t ω).val) =ᵐ[ν] raw t)
    (hInterior : ∀ t, ∀ᵐ ω ∂ν, (Z t ω).val.1 ∈ (Chamber : Set Row)) :
    let X (t : ℝ≥0) (ω : Ω) := (raw t ω).1
    let Y (t : ℝ≥0) (ω : Ω) := liveYProjection (Z t ω)
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hRaw t)).stronglyMeasurable
    (∀ t, ∀ᵐ ω ∂ν, (Y t ω).val = (raw t ω).2) ∧
    (∀ t, ∀ᵐ ω ∂ν, X t ω ∈ (Chamber : Set Row)) ∧
    ν.map (X 0) = Measure.dirac x.val ∧
    ν.map (Y 0) = (Λ x).map liveYProjection ∧
    (∃ hY : ∀ t, StronglyMeasurable (Y t), HasNaturalMarkovProperty ν Y hY V) ∧
    (∀ s t, s ≤ t → ∀ f : Row → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
        fun ω => ∫ a, f a.val ∂U.kernel s t (observationIn x id (X s ω))) ∧
    (∀ t, ∀ f : Lower → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (Y t ω)) | Filtration.natural X hX t] =ᵐ[ν]
        fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map liveYProjection) := by
  intro X Y hX
  let φ : Live → Chamber := physicalUpperProjection x
  let r : Row → Chamber := observationIn x id
  let ι : Chamber → Row := Subtype.val
  have hφ : Measurable φ := measurable_physicalUpperProjection hI x
  have hr : Measurable r := measurable_observationIn
    (isOpen_interiorStrictChamber hI n).measurableSet x measurable_id
  have hι : Measurable ι := measurable_subtype_coe
  have hLeft : Function.LeftInverse r ι := fun z =>
    Subtype.ext (observationIn_coe_of_mem x id z.val z.property)
  have hEq (t : ℝ≥0) : ι ∘ φ ∘ Z t =ᵐ[ν] X t := by
    filter_upwards [hInterior t,hPair t] with ω hi hp
    exact (physicalUpperProjection_eq_of_mem x (Z t ω) hi).trans (congrArg Prod.fst hp)
  have hXInterior (t : ℝ≥0) : ∀ᵐ ω ∂ν, X t ω ∈ (Chamber : Set Row) := by
    filter_upwards [hEq t] with ω hω
    exact hω ▸ (φ (Z t ω)).property
  have hUpper (t : ℝ≥0) : StronglyMeasurable (φ ∘ Z t) :=
    (hφ.comp (hZ t).measurable).stronglyMeasurable
  have hY (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    (measurable_liveYProjection.comp (hZ t).measurable).stronglyMeasurable
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind Λ.measurable]
    exact hFDD
  obtain ⟨hInit,hMarkov⟩ := markovFunctions_process ν (Measure.dirac x) U M Λ φ
    hφ hSupport hInter Z (fun t => (hZ t).measurable) hUpper hInitialFDD
  have hJoint := hasNaturalMarkovProperty_of_markovFDD ν (Λ x) M Z hZ hFDD
  have hLowerMarkov := hJoint.project ν Z hZ M liveYProjection measurable_liveYProjection hY V hLower
  refine ⟨fun t => (hPair t).mono fun _ hp => congrArg Prod.snd hp,
    hXInterior,?_,?_,⟨hY,hLowerMarkov⟩,?_,?_⟩
  · change ν.map (φ ∘ Z 0) = Measure.dirac x at hInit
    rw [← Measure.map_congr (hEq 0),← Measure.map_map hι (hUpper 0).measurable,hInit]
    exact Measure.map_dirac x
  · change ν.map (liveYProjection ∘ Z 0) = (Λ x).map liveYProjection
    rw [← Measure.map_map measurable_liveYProjection (hZ 0).measurable,hFDD.initial]
  · intro s t hst f hf c hc
    exact ambient_markov_condExp_of_ae_observation ν X hX (fun t => φ ∘ Z t) hUpper
      ι hι r hr hLeft hEq U hMarkov s t hst f hf c hc
  · intro t f hf c hc
    have hp := ambient_fibre_posterior_of_ae_observation ν (Measure.dirac x) X hX Z
      (fun t => (hZ t).measurable) φ hφ ι hι r hr hLeft hEq U M Λ hSupport hInter hInitialFDD
      t (f ∘ liveYProjection) (hf.comp measurable_liveYProjection) c (fun z => hc (liveYProjection z))
    simpa only [integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable,
      Y,Function.comp_apply] using hp

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {I : Set ℝ} {m : ℕ}
local notation "Row" => (Fin m → ℝ)
local notation "LowerRow" => (Fin (m+1) → ℝ)
local notation "Pair" => (Row × LowerRow)
local notation "Weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet Weak I I
local notation "Chamber" => interiorStrictChamber I m
local notation "Lower" => interiorStrictChamber I (m+1)
local notation "V" => ReflectedPathValues (Fin m) (Fin (m+1))
local notation "Path" => C(ℝ≥0,V)

/-- The observations and conditional laws of the same continuous
opposite unequal-size path, with interior values at each fixed time. -/
structure HasCanonicalGreaterYInteriorCouplingLaws
    (ν : Measure Path) (z₀ : Live) (x : Chamber) (Λ : Kernel Chamber Live)
    (joint : ℝ≥0 → Kernel Live Live) (upper : ℝ≥0 → Kernel Chamber Chamber) (lower : ℝ≥0 → Kernel Lower Lower) : Prop where
  lower_observation : ∀ t : ℝ≥0, ∀ᵐ f ∂ν,
    (liveYProjection (observationIn z₀ (fun z : V => z.1) (f t))).val = (f t).1.2
  upper_fixedTime : ∀ t : ℝ≥0, ∀ᵐ f ∂ν, (f t).1.1 ∈ Chamber
  upper_initial : ν.map (fun f : Path => (f 0).1.1) = Measure.dirac x.val
  lower_initial : ν.map (fun f : Path => liveYProjection (observationIn z₀ (fun z : V => z.1) (f 0))) =
    (Λ x).map (liveYProjection : Live → Lower)
  joint_markov : ∃ M : MarkovTransitionFamily Live,
    (∀ s t, M.kernel s t = joint (t-s)) ∧
    HasMarkovFiniteDimensionalLaws ν (fun t f => observationIn z₀ (fun z : V => z.1) (f t)) (Λ x) M
  lower_markov : ∃ (M : MarkovTransitionFamily Lower)
    (hY : ∀ t : ℝ≥0, StronglyMeasurable (fun f : Path =>
      liveYProjection (observationIn z₀ (fun z : V => z.1) (f t)))),
    (∀ s t, M.kernel s t = lower (t-s)) ∧
    HasNaturalMarkovProperty ν (fun t f => liveYProjection
      (observationIn z₀ (fun z : V => z.1) (f t))) hY M
  upper_markov :
    let X (t : ℝ≥0) (f : Path) := physicalUpperProjection x
      (observationIn z₀ (fun z : V => z.1) (f t))
    ∃ (M : MarkovTransitionFamily Chamber) (hX : ∀ t, StronglyMeasurable (X t)),
      (∀ s t, M.kernel s t = upper (t-s)) ∧ ν.map (X 0) = Measure.dirac x ∧
      HasNaturalMarkovProperty ν X hX M ∧ ∀ t, ∀ᵐ f ∂ν, (X t f).val = (f t).1.1
  upper_condExp :
    let X (t : ℝ≥0) (f : Path) := (f t).1.1
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
      (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
    ∀ s t, s ≤ t → ∀ f : Row → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[ν]
        fun ω => ∫ a, f a.val ∂upper (t-s) (observationIn x id (X s ω))
  posterior :
    let X (t : ℝ≥0) (f : Path) := (f t).1.1
    let hX (t : ℝ≥0) : StronglyMeasurable (X t) :=
      (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
    let Y (t : ℝ≥0) (f : Path) := liveYProjection (observationIn z₀ (fun z : V => z.1) (f t))
    ∀ t, ∀ f : Lower → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ a, ‖f a‖ ≤ (c : ℝ)) →
      ν[(fun ω => f (Y t ω)) | Filtration.natural X hX t] =ᵐ[ν]
        fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map liveYProjection

theorem hasCanonicalGreaterYInteriorCouplingLaws_of_horizons
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {a b : ℝ → ℝ} {gapLo gapHi : Fin m → C(Pair,ℝ)}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱY : Filtration ℝ≥0 mΩ}
    {XB : Fin m → ℝ≥0 → Ω → ℝ} {y : Ω → LowerRow}
    (x : Chamber) (hI : IsOpen I) (z₀ : Live)
    (K : ℝ≥0 → Kernel Live Live) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (C : ReflectedFixedTimeKernelBasis P ℱ ℱY XB a b gapLo gapHi x.val y K)
    (h : Lower → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z = η d * h (liveYProjection z))
    (Λ : Kernel Chamber Live) [IsMarkovKernel Λ]
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, physicalUpperProjection x z = a)
    (hInitial : P.map (liveCarrierPath z₀ C.observation 0) = Λ x)
    (KU : ℝ≥0 → Kernel Chamber Chamber) (KV : ℝ≥0 → Kernel Lower Lower)
    (hU : KU 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KU t)) ∧
      ∀ s t, KU (s+t) = KU t ∘ₖ KU s)
    (hV : KV 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (KV t)) ∧
      ∀ s t, KV (s+t) = KV t ∘ₖ KV s)
    (hInter : ∀ d, Λ ∘ₖ KU d = hTransform (K d) (η d) (h ∘ liveYProjection) ∘ₖ Λ)
    (hProjection : ∀ d, liveYProjectionKernel Weak I I ∘ₖ hTransform (K d) (η d) (h ∘ liveYProjection) =
      KV d ∘ₖ liveYProjectionKernel Weak I I)
    (hFixed : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      (t : WithTop ℝ≥0) < C.lifetime ω → (C.observation t ω).1 ∈ Chamber)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (F : ∀ n, Ω → Segment V n) (hF : ∀ n, Measurable (F n)) :
    let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
    let Q (n : ℕ) := nnrealKilledRandomInitialDoobMeasure P z₀ C.observation C.lifetime hf η (n : ℝ≥0)
    let W := reflectedPathValues C.observation C.lowerPush C.upperPush XB
    (∀ n : ℕ, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n)) →
    (∀ n : ℕ, ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) →
    HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ
      (fun d => hTransform (K d) (η d) hf) KU KV := by
  intro hf Q W hLaw hEq
  let raw (t : ℝ≥0) (f : Path) := (f t).1
  let J (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
  have hS := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing m)
    hI.isLocallyClosed hI.isLocallyClosed
  obtain ⟨hPair,hInit,M,hJ,hK,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun z : V => z.1) measurable_fst P ℱ W C.observation (fun _ _ => rfl)
    C.lifetime C.lifetime_isStoppingTime C.adapted C.fixedTime_live K hK₀ hKAdd hf
    (hh.comp measurable_liveYProjection) (fun z => hPosFin (liveYProjection z))
    η hη₀ hη hηAdd heigen (C.killed z₀) C.lifetime_pos ν F hF hLaw hEq
  have hFDD : HasMarkovFiniteDimensionalLaws ν J (Λ x) M := by
    have hData := markovFDD_of_natural_markov ν J hJ M hMarkov
    rwa [hInit,hInitial] at hData
  have hPhysical (t : ℝ≥0) : ∀ᵐ f ∂ν, (raw t f).1 ∈ Chamber := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    have hτ : MeasurableSet {ω | (n : ℝ≥0) < C.lifetime ω} :=
      ℱ.le _ _ (C.lifetime_isStoppingTime.measurableSet_gt _)
    have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ C.observation
      C.lifetime hf η (n : ℝ≥0) hτ
    have hAC : Q n ≪ P := withDensity_absolutelyContinuous _ _
    have hEval : ∀ᵐ ω ∂Q n, (F n ω ⟨t,hn⟩).1.1 ∈ Chamber := by
      filter_upwards [hEq n,hAC.ae_le (hFixed t),hSurv] with ω he hx hs
      rw [he ⟨t,hn⟩]
      exact hx (hs t hn)
    have hEvent : MeasurableSet {g : Segment V n | (g ⟨t,hn⟩).1.1 ∈ Chamber} := by
      have hEvalM : Measurable (fun g : Segment V n => (g (⟨t,hn⟩ : Iic (n : ℝ≥0))).1.1) :=
        measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval (⟨t,hn⟩ : Iic (n : ℝ≥0))))
      exact hEvalM (isOpen_interiorStrictChamber hI m).measurableSet
    have hMap := (ae_map_iff (hF n).aemeasurable hEvent).2 hEval
    rw [← hLaw n] at hMap
    exact (ae_map_iff (measurable_restrict n).aemeasurable hEvent).1 hMap
  have hInterior (t : ℝ≥0) : ∀ᵐ f ∂ν, (J t f).val.1 ∈ Chamber := by
    filter_upwards [hPair t,hPhysical t] with f hp hx
    exact (congrArg Prod.fst hp).symm ▸ hx
  let U := OneWallRegularTwoLevelStage.elapsedTransitionFamily KU hU
  let L := OneWallRegularTwoLevelStage.elapsedTransitionFamily KV hV
  have hInter' (s t : ℝ≥0) (_ : s ≤ t) : Λ ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ := by
    rw [hK]
    exact hInter (t-s)
  have hProjection' (s t : ℝ≥0) (_ : s ≤ t) :
      liveYProjectionKernel Weak I I ∘ₖ M.kernel s t = L.kernel s t ∘ₖ liveYProjectionKernel Weak I I := by
    rw [hK]
    exact hProjection (t-s)
  obtain ⟨hPairY,hFixedX,hInitX,hInitY,⟨hY,hMarkovY⟩,hMarkovX,hPost⟩ :=
    greaterYInteriorCoupling_readout ν hI x Λ hSupport M U L hInter' hProjection'
      raw (fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)) J hJ hFDD hPair hInterior
  let φ : Live → Chamber := physicalUpperProjection x
  have hφ : Measurable φ := measurable_physicalUpperProjection hI x
  have hObs (t : ℝ≥0) : StronglyMeasurable (φ ∘ J t) :=
    (hφ.comp (hJ t).measurable).stronglyMeasurable
  have hFDD' : HasMarkovFiniteDimensionalLaws ν J (Λ ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind Λ.measurable]
    exact hFDD
  obtain ⟨hInitTyped,hMarkovTyped⟩ := markovFunctions_process ν (Measure.dirac x) U M Λ φ
    hφ hSupport hInter' J (fun t => (hJ t).measurable) hObs hFDD'
  have hLiteral (t : ℝ≥0) : ∀ᵐ f ∂ν, (φ (J t f)).val = (f t).1.1 := by
    filter_upwards [hPair t,hInterior t] with f hp hi
    exact (physicalUpperProjection_eq_of_mem x (J t f) hi).trans (congrArg Prod.fst hp)
  exact ⟨hPairY,hFixedX,hInitX,hInitY,⟨M,hK,hFDD⟩,
    ⟨L,hY,fun _ _ => rfl,hMarkovY⟩,
    ⟨U,hObs,fun _ _ => rfl,hInitTyped,hMarkovTyped,hLiteral⟩,hMarkovX,hPost⟩

end InterlacingDiffusions.Stochastic
