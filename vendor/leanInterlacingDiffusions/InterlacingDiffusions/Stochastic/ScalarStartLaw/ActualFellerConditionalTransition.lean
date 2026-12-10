module

public import InterlacingDiffusions.Kernel.ConditionalKilledBackwardLimit
public import InterlacingDiffusions.Kernel.KilledConditionalTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedKernelAction

/-! Removing the positive remaining time in the actual conditional compact tests. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "mhat" => scalarScaleDensity a b c k

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q₀ : Measure Ξ} [IsFiniteMeasure Q₀]
  {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
  {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
  (z₀ : interlacingLiveSet weak I I)
  (Z : ℝ≥0 → Ξ → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ξ → WithTop ℝ≥0)

local notation "Carrier" => interlacingLiveSet weak I I

/-- The conditional stopped test identity on a fixed earlier event. -/
def ActualRankedCompactConditionalMean
    (s t : ℝ≥0) (A : Set Ξ) : Prop :=
  ∀ (K : Set (Fin m → ℝ)), IsCompact K →
    ∀ (hKI : K ⊆ scalarInteriorProduct I m) (f : C_c((Fin m → ℝ), ℝ)),
    tsupport f ⊆ K → ∀ ε > 0,
    let V (u : ℝ≥0) (ω : Ξ) := if (u : WithTop ℝ≥0) < τ ω then
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f ((t:ℝ)+ε) u
        (Sum.elim (Z u ω).1 (Z u ω).2) else 0
    Integrable (fun ω => V t ω-V s ω) Q₀ ∧ (∫ ω in A, V t ω-V s ω ∂Q₀) = 0

include hw in
set_option maxHeartbeats 2000000 in
/-- Exact conditional compact-test action at the elapsed time. -/
theorem setIntegral_ranked_actualFellerBlockTest_eq_of_conditional_mean
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ u, Measurable (Z u))
    (hLive : ∀ᵐ ω ∂Q₀, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < τ ω → Z u ω ∈ Carrier)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ξ)
    (hStrict : ∀ᵐ ω ∂Q₀, (t : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z t ω).1 (Z t ω).2 ∘ r))
    (hMean : ActualRankedCompactConditionalMean (Q₀ := Q₀) F G R hNull hc hk r Z τ s t A)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K) :
    let g := rankedLiveCompactFunction (S := Carrier) r f
    let Q (d : ℝ) (z : Carrier) := actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f d 0
      (Sum.elim z.val.1 z.val.2)
    (∀ d > 0, Measurable (Q d)) →
    (∀ z : Carrier, StrictMono (Sum.elim z.val.1 z.val.2 ∘ r) →
      Tendsto (fun ε => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (g z))) →
    (∀ z : Carrier, ∀ d > 0, Tendsto (fun r => Q r z) (𝓝[>] d) (𝓝 (Q d z))) →
    (∀ z : Carrier, ∀ d > 0, ‖Q d z‖ ≤ ‖f.toBoundedContinuousFunction‖) →
    (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ g t ω ∂Q₀) =
      ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q ((t:ℝ)-s)) s ω ∂Q₀ := by
  intro g Q hQm hInit hRight hBound
  let good : Set Carrier := {z | StrictMono (Sum.elim z.val.1 z.val.2 ∘ r)}
  let D := ‖f.toBoundedContinuousFunction‖
  have hS := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hcst : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hst
  have hD (d : ℝ) (hd : 0 < d) (u : ℝ≥0) :
      ∀ ω, ‖nnrealKilledCarrierTest z₀ Z τ (Q d) u ω‖ ≤ D := by
    intro ω
    unfold nnrealKilledCarrierTest
    split
    · exact hBound _ _ hd
    · exact norm_zero.trans_le (norm_nonneg _)
  have hM (d : ℝ) (hd : 0 < d) (u : ℝ≥0) :
      AEStronglyMeasurable (nnrealKilledCarrierTest z₀ Z τ (Q d) u) Q₀ :=
    (Measurable.ite (hτ ((u:ℝ).toNNReal)) ((hQm d hd).comp
      (liveCarrierPath_measurable hS z₀ Z hZ u)) measurable_const).aestronglyMeasurable
  have hPos (ε : ℝ) (hε : 0 < ε) : 0 < (t:ℝ)-s+ε :=
    add_pos (sub_pos.mpr hcst) hε
  have hGood : ∀ᵐ ω ∂Q₀, ((t:ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      liveCarrierPath z₀ Z (t:ℝ) ω ∈ good := by
    filter_upwards [hLive,hStrict] with ω hL hSt ht
    have hAlive : (t : WithTop ℝ≥0) < τ ω := by simpa only [Real.toNNReal_coe] using ht
    have he := liveCarrierPath_coe_of_mem z₀ Z (t:ℝ) ω (by simpa only [Real.toNNReal_coe] using hL t hAlive)
    change StrictMono (Sum.elim (liveCarrierPath z₀ Z (t:ℝ) ω).val.1
      (liveCarrierPath z₀ Z (t:ℝ) ω).val.2 ∘ r)
    simp only [he,Real.toNNReal_coe]
    exact hSt hAlive
  have hBack (ε : ℝ) (hε : 0 < ε) :
      (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q ε) t ω ∂Q₀) =
        ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q ((t:ℝ)-s+ε)) s ω ∂Q₀ := by
    let V (u : ℝ≥0) (ω : Ξ) := if (u : WithTop ℝ≥0) < τ ω then
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f ((t:ℝ)+ε) u
        (Sum.elim (Z u ω).1 (Z u ω).2) else 0
    have he (u : ℝ≥0) : V u =ᵐ[Q₀]
        nnrealKilledCarrierTest z₀ Z τ (Q ((t:ℝ)+ε-u)) u := by
      filter_upwards [hLive] with ω hL
      by_cases h : (u : WithTop ℝ≥0) < τ ω
      · have he := liveCarrierPath_coe_of_mem z₀ Z (u:ℝ) ω (by
          simpa only [Real.toNNReal_coe] using hL u h)
        simp only [V,Q,nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left h,he]
        exact actualRankedCompactFellerBlockTest_remainingTime F G R hNull hc hk r hKI f _ _ _
      · simp only [V,nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right h]
    have het : V t =ᵐ[Q₀] nnrealKilledCarrierTest z₀ Z τ (Q ε) t := by
      simpa only [add_sub_cancel_left] using he t
    have hes : V s =ᵐ[Q₀] nnrealKilledCarrierTest z₀ Z τ (Q ((t:ℝ)-s+ε)) s := by
      simpa only [add_sub_right_comm] using he s
    have hInt (d : ℝ) (hd : 0 < d) (u : ℝ≥0) :
        Integrable (nnrealKilledCarrierTest z₀ Z τ (Q d) u) Q₀ :=
      (integrable_const D).mono' (hM d hd u) (Eventually.of_forall (hD d hd u))
    have h := (hMean K hK hKI f hfK ε hε).2
    have heq := integral_congr_ae (ae_restrict_of_ae (het.sub hes) (s := A))
    have hzero := heq.symm.trans h
    change (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q ε) t ω -
      nnrealKilledCarrierTest z₀ Z τ (Q ((t:ℝ)-s+ε)) s ω ∂Q₀) = 0 at hzero
    rw [integral_sub (hInt ε hε t).integrableOn (hInt _ (hPos ε hε) s).integrableOn,sub_eq_zero] at hzero
    exact hzero
  exact (nnrealKilledCarrier_setIntegral_eq_of_conditional_backward_at_good_time A z₀ Z τ g Q good
    (NNReal.coe_nonneg s) hcst (fun z => hRight z _ (sub_pos.mpr hcst)) hBack hInit hGood
    (fun ε hε => ⟨hM ε hε t,hM _ (hPos ε hε) s⟩) (fun _ => D) (integrable_const D)
    (Filter.Eventually.mono (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin) fun ε hε =>
      Eventually.of_forall fun ω =>
      ⟨hD ε hε t ω,hD _ (hPos ε hε) s ω⟩)).2.2

section Unequal
variable {n : ℕ}
local notation "r₀" => unequalFlowRankEquiv n
local notation "live₀" => interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I

theorem nnrealKilledCarrierMeasure_eq_bind_actualUnequalFellerBlock_of_conditional_mean
    (z : live₀)
    (U : ℝ≥0 → Ξ → (Fin (n+1) → ℝ) × (Fin n → ℝ))
    (σ : Ξ → WithTop ℝ≥0)
    (hσ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < σ ω})
    (hU : ∀ u, Measurable (U u))
    (hLive : ∀ᵐ ω ∂Q₀, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < σ ω → U u ω ∈ live₀)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ξ)
    (hStrict : ∀ᵐ ω ∂Q₀, (t : WithTop ℝ≥0) < σ ω →
      StrictMono (Sum.elim (U t ω).1 (U t ω).2 ∘ r₀))
    (hMean : ActualRankedCompactConditionalMean (Q₀ := Q₀) F G R hNull hc hk r₀ U σ s t A)
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerSigma a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) :
    nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ t =
      (nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ s).bind
        (actualUnequalFellerBlockKernel F G R hNull hc hk (t-s)) := by
  let hw := isClosed_unequalInterlacing n
  have := actualUnequalFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu (t-s)
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests Q₀ r₀ R.isOpen hw z U σ hσ hU
  intro f hf
  have hd : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have he : ((t : ℝ)-s).toNNReal = t-s := by
    simpa only [Real.toNNReal_coe] using congrArg Real.toNNReal (NNReal.coe_sub hst.le).symm
  have hK := f.hasCompactSupport
  have hEps := actualFellerRankedCompactUnequalTest_epsilon_hypotheses
    F G R hNull hc hk hK hf f Subset.rfl hv hl hu
  have h := setIntegral_ranked_actualFellerBlockTest_eq_of_conditional_mean F G R hNull hc hk r₀ hw
    z U σ hσ hU hLive hst A hStrict hMean hK hf f Subset.rfl
    (fun d hd => by
      have := actualUnequalFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu d.toNNReal
      have h (u : live₀) := integral_ranked_actualUnequalFellerBlockKernel_eq_test
        F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
      simp_rw [← h]
      exact (rankedLiveCompactFunction (S := live₀) r₀ f).continuous.stronglyMeasurable.integral_kernel.measurable)
    hEps.1 hEps.2.1 hEps.2.2
  have hAct (u : live₀) := integral_ranked_actualUnequalFellerBlockKernel_eq_test
    F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
  simp only [he] at hAct
  simp_rw [hAct]
  exact h

end Unequal

section Equal
variable {n : ℕ}
local notation "r₀" => equalFlowRankEquiv n
local notation "live₀" => interlacingLiveSet {z | equalInterlaces z.1 z.2} I I

theorem nnrealKilledCarrierMeasure_eq_bind_actualEqualFellerBlock_of_conditional_mean
    (z : live₀)
    (U : ℝ≥0 → Ξ → (Fin n → ℝ) × (Fin n → ℝ))
    (σ : Ξ → WithTop ℝ≥0)
    (hσ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < σ ω})
    (hU : ∀ u, Measurable (U u))
    (hLive : ∀ᵐ ω ∂Q₀, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < σ ω → U u ω ∈ live₀)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ξ)
    (hStrict : ∀ᵐ ω ∂Q₀, (t : WithTop ℝ≥0) < σ ω →
      StrictMono (Sum.elim (U t ω).1 (U t ω).2 ∘ r₀))
    (hMean : ActualRankedCompactConditionalMean (Q₀ := Q₀) F G R hNull hc hk r₀ U σ s t A)
    {v : ℝ} (hv : v ∈ I)
    (hl : scalarFellerLowerN a b I c k v = ⊤)
    (hu : scalarFellerUpperSigma a b I c k v = ⊤) :
    nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ t =
      (nnrealKilledCarrierMeasure (Q₀.restrict A) z U σ s).bind
        (actualEqualFellerBlockKernel F G R hNull hc hk (t-s)) := by
  let hw := isClosed_equalInterlacing n
  have := actualEqualFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu (t-s)
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests Q₀ r₀ R.isOpen hw z U σ hσ hU
  intro f hf
  have hd : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have he : ((t : ℝ)-s).toNNReal = t-s := by
    simpa only [Real.toNNReal_coe] using congrArg Real.toNNReal (NNReal.coe_sub hst.le).symm
  have hK := f.hasCompactSupport
  have hEps := actualFellerRankedCompactEqualTest_epsilon_hypotheses
    F G R hNull hc hk hK hf f Subset.rfl hv hl hu
  have h := setIntegral_ranked_actualFellerBlockTest_eq_of_conditional_mean F G R hNull hc hk r₀ hw
    z U σ hσ hU hLive hst A hStrict hMean hK hf f Subset.rfl
    (fun d hd => by
      have := actualEqualFellerBlockKernel_isFinite F G R hNull hc hk (n := n) hv hl hu d.toNNReal
      have h (u : live₀) := integral_ranked_actualEqualFellerBlockKernel_eq_test
        F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
      simp_rw [← h]
      exact (rankedLiveCompactFunction (S := live₀) r₀ f).continuous.stronglyMeasurable.integral_kernel.measurable)
    hEps.1 hEps.2.1 hEps.2.2
  have hAct (u : live₀) := integral_ranked_actualEqualFellerBlockKernel_eq_test
    F G R hNull hc hk hv hl hu hK hf f Subset.rfl hd u
  simp only [he] at hAct
  simp_rw [hAct]
  exact h

end Equal

end InterlacingDiffusions.Stochastic.ScalarStartLaw
