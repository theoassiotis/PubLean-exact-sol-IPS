module

public import InterlacingDiffusions.Kernel.NNRealKilledCarrier

/-! Carry the actual nonnegative-time killed law into the existing
full-carrier signed backward test identification. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

namespace InterlacingDiffusions

/-- Terminal test of the physical nonnegative-time path with strict survival. -/
def nnrealKilledCarrierTest {Ω E : Type*} {S : Set E} (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) (f : S → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if (t.toNNReal : WithTop ℝ≥0) < τ ω then f (liveCarrierPath z₀ Z t ω) else 0

/-- The pushforward of the original survival restriction to the full live
carrier, using the same actual trajectory on the surviving event. -/
def nnrealKilledCarrierMeasure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ) : Measure S :=
  Measure.map (liveCarrierPath z₀ Z t) (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω})

theorem killedTerminalTest_nnrealClockToReal {Ω E : Type*} {S : Set E} (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (f : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    killedTerminalTest (fun ω => nnrealClockToReal (τ ω)) (liveCarrierPath z₀ Z) f t =
      nnrealKilledCarrierTest z₀ Z τ f t := by
  funext ω
  simp only [killedTerminalTest, nnrealKilledCarrierTest, lt_nnrealClockToReal_iff ht]

theorem killedTerminalMeasure_nnrealClockToReal {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    killedTerminalMeasure P (fun ω => nnrealClockToReal (τ ω)) (liveCarrierPath z₀ Z) t =
      nnrealKilledCarrierMeasure P z₀ Z τ t := by
  simp only [killedTerminalMeasure, nnrealKilledCarrierMeasure, lt_nnrealClockToReal_iff ht]

theorem nnrealKilledCarrierMeasure_map_subtypeVal {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} {P : Measure Ω} (hS : MeasurableSet S) (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (τ : Ω → WithTop ℝ≥0) (hZ : ∀ s, Measurable (Z s))
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZS : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S)
    (t : ℝ) :
    Measure.map Subtype.val (nnrealKilledCarrierMeasure P z₀ Z τ t) =
      Measure.map (Z t.toNNReal) (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}) := by
  unfold nnrealKilledCarrierMeasure
  rw [Measure.map_map measurable_subtype_coe (liveCarrierPath_measurable hS z₀ Z hZ t)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (hτ t.toNNReal), ae_mono Measure.restrict_le_self hZS] with ω hω hm
  exact liveCarrierPath_coe_of_mem z₀ Z t ω (hm _ hω)

/-- The existing full-carrier signed backward theorem applies directly to
the physical nonnegative-time law. The identification consumes only
almost-everywhere time membership in the good carrier. -/
theorem nnrealKilledCarrierMeasure_eq_of_signed_backward {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Set E} [LocallyCompactSpace S]
    (hS : MeasurableSet S) (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → E) (z₀ : S) (good : Set S)
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ s, Measurable (Z s))
    (hZc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) s)
    (hZS : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S)
    (M : Measure S) [IsFiniteMeasureOnCompacts M] (q : ℝ → S → S → ℝ)
    (hq : ContinuousOn (fun p : (ℝ × S) × S => q p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set S)) ×ˢ univ))
    (hqInt : ∀ t > 0, Integrable (q t z₀) M)
    (hBack : ∀ f : C_c(S, ℝ), ∀ t > 0, ∀ ε > 0, signedKernelAction M q f (t + ε) z₀ =
      ∫ ω, nnrealKilledCarrierTest z₀ Z τ (signedKernelAction M q f ε) t ω ∂P)
    (hInit : ∀ f : C_c(S, ℝ), ∀ x ∈ good,
      Tendsto (fun ε => signedKernelAction M q f ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    (hGood : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ ω ∂P, (t.toNNReal : WithTop ℝ≥0) < τ ω → liveCarrierPath z₀ Z t ω ∈ good)
    (hBound : ∀ f : C_c(S, ℝ), ∀ t > 0, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
        ‖nnrealKilledCarrierTest z₀ Z τ (signedKernelAction M q f ε) t ω‖ ≤ bound ω)
    {t : ℝ} (ht : 0 < t) :
    (0 ≤ᵐ[M] q t z₀) ∧ nnrealKilledCarrierMeasure P z₀ Z τ t =
      M.withDensity (fun y => ENNReal.ofReal (q t z₀ y)) := by
  rw [← killedTerminalMeasure_nnrealClockToReal P z₀ Z τ ht.le]
  apply killedTerminalMeasure_eq_of_signed_backward (fun ω => nnrealClockToReal (τ ω))
    (liveCarrierPath z₀ Z) z₀ good (measurableSet_lt_nnrealClockToReal τ hτ)
    (fun s => (liveCarrierPath_measurable hS z₀ Z hZ s).aestronglyMeasurable)
    (continuousOn_liveCarrierPath_before_killing z₀ Z τ hZc hZS) M q hq hqInt _ hInit _ _ ht
  · intro f s hs ε hε
    rw [killedTerminalTest_nnrealClockToReal z₀ Z τ _ hs.le]
    exact hBack f s hs ε hε
  · filter_upwards [hGood, ae_restrict_mem measurableSet_Ioi] with s hs hs'
    exact hs.mono fun ω hω hsAlive => hω ((lt_nnrealClockToReal_iff hs'.le (τ ω)).mp hsAlive)
  · intro f s hs
    simp only [killedTerminalTest_nnrealClockToReal z₀ Z τ _ hs.le]
    exact hBound f s hs

end InterlacingDiffusions
