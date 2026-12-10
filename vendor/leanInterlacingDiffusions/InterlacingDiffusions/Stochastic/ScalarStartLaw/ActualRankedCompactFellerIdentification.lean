module

public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification
import Mathlib.Tactic

/-! Fixed-time live law identification from genuine positive-epsilon
stopped means for the literal equal or unequal compact block tests. -/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

/-- Exactly the compact stopped test identity at each positive time plus
positive remaining duration. It has the strict survival event and the
actual ambient coordinate path, as in the compact-stage mean conclusion. -/
def actualRankedCompactFellerStoppedMean
    {Ξ : Type*} [MeasurableSpace Ξ] {nx ny m : ℕ}
    (Q : Measure Ξ) (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (z₀ : (Fin nx → ℝ) × (Fin ny → ℝ))
    (Z : ℝ≥0 → Ξ → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ξ → WithTop ℝ≥0) : Prop :=
  ∀ (K : Set (Fin m → ℝ)), IsCompact K →
    ∀ (hKI : K ⊆ scalarInteriorProduct I m) (f : C_c((Fin m → ℝ), ℝ)),
    tsupport f ⊆ K →
    ∀ (T : ℝ≥0), 0 < T → ∀ (ε : ℝ), 0 < ε →
      let V (ω : Ξ) := if (T : WithTop ℝ≥0) < τ ω then
        actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f
          ((T : ℝ) + ε) T (Sum.elim (Z T ω).1 (Z T ω).2) else 0
      Integrable V Q ∧ (∫ ω, V ω ∂Q) =
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f ((T : ℝ) + ε) 0
        (Sum.elim z₀.1 z₀.2)

/-- Fixed-positive-time strictness of the patched state supplies the
almost-everywhere time input without changing the strict survival clock. -/
theorem ae_rankStrict_of_fixed_positive_times
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (Z : ℝ≥0 → Ξ → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hStrict : ∀ T : ℝ≥0, 0 < T → ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z T ω).1 (Z T ω).2 ∘ r)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂Q,
      (t.toNNReal : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z t.toNNReal ω).1 (Z t.toNNReal ω).2 ∘ r) := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  exact hStrict t.toNNReal (Real.toNNReal_pos.mpr ht)

set_option maxHeartbeats 1500000 in
set_option quotPrecheck false in
/-- The positive-epsilon identity on the actual compact tests gives the
fixed positive-time live test identity. Initial strictness is used only on
surviving terminal observations at Lebesgue-almost every time. -/
theorem integral_rankedLiveCompactFunction_nnrealKilledCarrierMeasure_eq
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsFiniteMeasure Q]
    {nx ny m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    (z₀ : interlacingLiveSet weak I I)
    (Z : ℝ≥0 → Ξ → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ξ → WithTop ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ s, Measurable (Z s))
    (hZc : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) s)
    (hLive : ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      Z s ω ∈ interlacingLiveSet weak I I)
    (hStrict : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂Q,
      (t.toNNReal : WithTop ℝ≥0) < τ ω →
      StrictMono (Sum.elim (Z t.toNNReal ω).1 (Z t.toNNReal ω).2 ∘ r))
    (hBack : actualRankedCompactFellerStoppedMean F G R hNull hc hk Q r z₀.val Z τ)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ)) (hfK : tsupport f ⊆ K) :
    let S := interlacingLiveSet weak I I
    let action (t : ℝ) (w : S) :=
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 (Sum.elim w.val.1 w.val.2)
    (∀ w : S, StrictMono (Sum.elim w.val.1 w.val.2 ∘ r) →
      Tendsto (fun ε => action ε w) (𝓝[>] (0 : ℝ)) (𝓝 (rankedLiveCompactFunction r f w))) →
    (∀ t > 0, Tendsto (fun s => action s z₀) (𝓝[>] t) (𝓝 (action t z₀))) →
    (∀ w : S, ∀ t > 0, ‖action t w‖ ≤ ‖f.toBoundedContinuousFunction‖) →
    ∀ t > 0, (∫ w : S, rankedLiveCompactFunction r f w ∂nnrealKilledCarrierMeasure Q z₀ Z τ t) =
      action t z₀ := by
  intro S action hInit hQright hBound t ht
  let good : Set S := {w | StrictMono (Sum.elim w.val.1 w.val.2 ∘ r)}
  let X := liveCarrierPath z₀ Z
  let σ (ω : Ξ) := nnrealClockToReal (τ ω)
  let fLive : S →ᵇ ℝ := rankedLiveCompactFunction r f
  have hS := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hτReal (s : ℝ) : MeasurableSet {ω | (s : WithTop ℝ) < σ ω} :=
    measurableSet_lt_nnrealClockToReal τ hτ s
  have hXmeas (s : ℝ) : AEStronglyMeasurable (X s) Q :=
    (liveCarrierPath_measurable hS z₀ Z hZ s).aestronglyMeasurable
  have hXcont : ∀ᵐ ω ∂Q, ContinuousOn (fun s => X s ω) {s | (s : WithTop ℝ) < σ ω} :=
    continuousOn_liveCarrierPath_before_killing z₀ Z τ hZc hLive
  have hGood : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂Q,
      (s : WithTop ℝ) < σ ω → X s ω ∈ good := by
    filter_upwards [hStrict, ae_restrict_mem measurableSet_Ioi] with s hs hsPos
    filter_upwards [hs,hLive] with ω hω hlive hsAlive
    have hsA := (lt_nnrealClockToReal_iff (le_of_lt hsPos) (τ ω)).mp hsAlive
    have he : (X s ω).val = Z s.toNNReal ω := liveCarrierPath_coe_of_mem z₀ Z s ω (hlive _ hsA)
    change StrictMono (Sum.elim (X s ω).val.1 (X s ω).val.2 ∘ r)
    rw [he]
    exact hω hsA
  have hPosBack (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
      Integrable (killedTerminalTest σ X (action ε) s) Q ∧
      action (s + ε) z₀ = ∫ ω, killedTerminalTest σ X (action ε) s ω ∂Q := by
    let V (ω : Ξ) := if (s.toNNReal : WithTop ℝ≥0) < τ ω then
      actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f (s + ε) s
        (Sum.elim (Z s.toNNReal ω).1 (Z s.toNNReal ω).2) else 0
    have hRaw := hBack K hK hKI f hfK s.toNNReal (Real.toNNReal_pos.mpr hs) ε hε
    simp only [Real.coe_toNNReal _ hs.le] at hRaw
    have hMean : Integrable V Q ∧ (∫ ω, V ω ∂Q) = action (s+ε) z₀ := hRaw
    have hEq : V =ᵐ[Q] killedTerminalTest σ X (action ε) s := by
      filter_upwards [hLive] with ω hω
      change V ω = killedTerminalTest (fun ω => nnrealClockToReal (τ ω))
        (liveCarrierPath z₀ Z) (action ε) s ω
      rw [killedTerminalTest_nnrealClockToReal z₀ Z τ _ hs.le]
      by_cases he : (s.toNNReal : WithTop ℝ≥0) < τ ω
      · simp only [V, nnrealKilledCarrierTest, ite_eq_left he]
        have hObs : (liveCarrierPath z₀ Z s ω).val = Z s.toNNReal ω :=
          liveCarrierPath_coe_of_mem z₀ Z s ω (hω _ he)
        change actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f (s + ε) s
          (Sum.elim (Z s.toNNReal ω).1 (Z s.toNNReal ω).2) =
          actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f ε 0
            (Sum.elim (liveCarrierPath z₀ Z s ω).val.1 (liveCarrierPath z₀ Z s ω).val.2)
        rw [hObs, actualRankedCompactFellerBlockTest_remainingTime, add_sub_cancel_left]
      · simp only [V, nnrealKilledCarrierTest, ite_eq_right he]
    exact ⟨hMean.1.congr hEq, hMean.2.symm.trans (integral_congr_ae hEq)⟩
  have hB (s : ℝ) (_ : 0 < s) : ∃ bound : Ξ → ℝ, Integrable bound Q ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂Q, ‖killedTerminalTest σ X (action ε) s ω‖ ≤ bound ω :=
    ⟨fun _ => ‖f.toBoundedContinuousFunction‖,
      killedLiveCarrier_epsilon_bound_of_uniform z₀ Z τ action (norm_nonneg _)
        (fun ε hε w => hBound w ε hε) s⟩
  have hTest := killedTerminalExpectation_eq_of_backward σ X fLive action z₀ good
    hτReal hXmeas hXcont hQright (fun s hs ε hε => (hPosBack s hs ε hε).2)
    (fun x hx => hInit x hx) hGood
    (fun s hs ε hε => (hPosBack s hs ε hε).1.aestronglyMeasurable) hB ht
  have hν := integral_killedTerminalMeasure Q σ X t (hτReal t) (hXmeas t).aemeasurable
    fLive fLive.continuous.measurable
  rw [show killedTerminalMeasure Q σ X t = nnrealKilledCarrierMeasure Q z₀ Z τ t from
    killedTerminalMeasure_nnrealClockToReal Q z₀ Z τ ht.le] at hν
  exact hν.trans hTest

end InterlacingDiffusions.Stochastic.ScalarStartLaw
