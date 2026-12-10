module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRankedCompactFellerIdentification

/-! The genuine patched state has the literal equal- or unequal-size
block density at each positive time, conditional on its actual stopped
compact test identity. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

set_option maxHeartbeats 1500000 in
set_option quotPrecheck false in
/-- The literal unequal-size fixed-time killed law on the full live
carrier under the nonregular endpoint cases of (6) and (7). -/
theorem nnrealKilledCarrierMeasure_eq_actualUnequalFellerBlock_of_stoppedMean
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsFiniteMeasure Q] {n : ℕ}
    (z₀ : interlacingLiveSet {z : (Fin (n+1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2} I I)
    (Z : ℝ≥0 → Ξ → (Fin (n+1) → ℝ) × (Fin n → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ s, Measurable (Z s))
    (hZc : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) s)
    (hLive : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Z s ω ∈ interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I)
    (hStrict : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂Q,
      (t.toNNReal : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z t.toNNReal ω).1 (Z t.toNNReal ω).2 ∘ unequalFlowRankEquiv n))
    (hBack : actualRankedCompactFellerStoppedMean F G R hNull hc hk Q (unequalFlowRankEquiv n)
      z₀.val Z τ)
    (hv : v ∈ I) (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤) {t : ℝ} (ht : 0 < t) :
    nnrealKilledCarrierMeasure Q z₀ Z τ t =
      (interlacingLiveVolume {z | unequalInterlaces z.1 z.2} I I).withDensity (fun w =>
        ENNReal.ofReal (BlockFormula.unequalDensity (p t.toNNReal) (F.absorbedRealCDF t.toNNReal)
          (phat t.toNNReal) mhat z₀.val.1 w.val.1 z₀.val.2 w.val.2)) := by
  let weak : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z | unequalInterlaces z.1 z.2}
  let r := unequalFlowRankEquiv n
  let q (w : (Fin (n+1) → ℝ) × (Fin n → ℝ)) := BlockFormula.unequalDensity
    (p t.toNNReal) (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat z₀.val.1 w.1 z₀.val.2 w.2
  let ν := nnrealKilledCarrierMeasure Q z₀ Z τ t
  let _ : IsFiniteMeasure ν := by unfold ν nnrealKilledCarrierMeasure; infer_instance
  obtain ⟨_,hInt,hn,_,_⟩ :=
    actual_absorbedUnequalDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hLower hUpper
      (Real.toNNReal_pos.mpr ht) z₀.val.1 z₀.val.2 z₀.property.2.2.1 z₀.property.2.2.2 z₀.property.1
  apply measure_eq_withDensity_of_liveRankedCompactTests r (isClosed_unequalInterlacing n) R.isOpen ν q
    hInt hn
  intro f hfI
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  obtain ⟨hInit,hQright,hBound⟩ := actualFellerRankedCompactUnequalTest_epsilon_hypotheses
    F G R hNull hc hk hK hfI f (Subset.rfl : tsupport f ⊆ K) hv hLower hUpper
  have hLeft := integral_rankedLiveCompactFunction_nnrealKilledCarrierMeasure_eq F G R hNull hc hk r
    (isClosed_unequalInterlacing n) z₀ Z τ hτ hZ hZc hLive hStrict hBack
    hK hfI f Subset.rfl hInit (hQright z₀) hBound t ht
  refine hLeft.trans ?_
  have hRight := actualRankedCompactFellerBlockTest_eq_pair_integral F G R hNull hc hk r hK hfI
    weak mem_weakChamber_iff_rankedTerminalUnequal (fun _ hw => monotone_unequalInterlaces_Y hw)
    f Subset.rfl t 0 (Sum.elim z₀.val.1 z₀.val.2)
  simpa only [q,r,sub_zero,Sum.elim_inl,Sum.elim_inr,unequalFlowRankEquiv_symm_val,
    unequalFlowRankShift_upperRight,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hRight

set_option maxHeartbeats 1500000 in
set_option quotPrecheck false in
/-- The literal equal-size fixed-time killed law on the full live
carrier under the nonregular endpoint cases of (8) and (9). -/
theorem nnrealKilledCarrierMeasure_eq_actualEqualFellerBlock_of_stoppedMean
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsFiniteMeasure Q] {n : ℕ}
    (z₀ : interlacingLiveSet {z : (Fin n → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2} I I)
    (Z : ℝ≥0 → Ξ → (Fin n → ℝ) × (Fin n → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ s, Measurable (Z s))
    (hZc : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) s)
    (hLive : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Z s ω ∈ interlacingLiveSet {z | equalInterlaces z.1 z.2} I I)
    (hStrict : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂Q,
      (t.toNNReal : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z t.toNNReal ω).1 (Z t.toNNReal ω).2 ∘ equalFlowRankEquiv n))
    (hBack : actualRankedCompactFellerStoppedMean F G R hNull hc hk Q (equalFlowRankEquiv n)
      z₀.val Z τ)
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤) {t : ℝ} (ht : 0 < t) :
    nnrealKilledCarrierMeasure Q z₀ Z τ t =
      (interlacingLiveVolume {z | equalInterlaces z.1 z.2} I I).withDensity (fun w =>
        ENNReal.ofReal (BlockFormula.equalDensity (p t.toNNReal) (F.absorbedRealCDF t.toNNReal)
          (phat t.toNNReal) mhat z₀.val.1 w.val.1 z₀.val.2 w.val.2)) := by
  let weak : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z | equalInterlaces z.1 z.2}
  let r := equalFlowRankEquiv n
  let q (w : (Fin n → ℝ) × (Fin n → ℝ)) := BlockFormula.equalDensity
    (p t.toNNReal) (F.absorbedRealCDF t.toNNReal) (phat t.toNNReal) mhat z₀.val.1 w.1 z₀.val.2 w.2
  let ν := nnrealKilledCarrierMeasure Q z₀ Z τ t
  let _ : IsFiniteMeasure ν := by unfold ν nnrealKilledCarrierMeasure; infer_instance
  obtain ⟨_,hInt,hn,_,_⟩ :=
    actual_absorbedEqualDensity_terminal_marginal_of_nonregularBC F G R hNull hc hk hv hLower hUpper
      (Real.toNNReal_pos.mpr ht) z₀.val.1 z₀.val.2 z₀.property.2.2.1 z₀.property.2.2.2 z₀.property.1
  apply measure_eq_withDensity_of_liveRankedCompactTests r (isClosed_equalInterlacing n) R.isOpen ν q
    hInt hn
  intro f hfI
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  obtain ⟨hInit,hQright,hBound⟩ := actualFellerRankedCompactEqualTest_epsilon_hypotheses
    F G R hNull hc hk hK hfI f (Subset.rfl : tsupport f ⊆ K) hv hLower hUpper
  have hLeft := integral_rankedLiveCompactFunction_nnrealKilledCarrierMeasure_eq F G R hNull hc hk r
    (isClosed_equalInterlacing n) z₀ Z τ hτ hZ hZc hLive hStrict hBack
    hK hfI f Subset.rfl hInit (hQright z₀) hBound t ht
  refine hLeft.trans ?_
  have hRight := actualRankedCompactFellerBlockTest_eq_pair_integral F G R hNull hc hk r hK hfI
    weak mem_weakChamber_iff_rankedTerminalEqual (fun _ hw => monotone_equalInterlaces_Y hw)
    f Subset.rfl t 0 (Sum.elim z₀.val.1 z₀.val.2)
  simpa only [q,r,sub_zero,Sum.elim_inl,Sum.elim_inr,equalFlowRankEquiv_symm_val,
    equalFlowRankShift_upperRight,BlockFormula.equalDensity_eq_diffusionBlockDensity] using hRight

end InterlacingDiffusions.Stochastic.ScalarStartLaw
