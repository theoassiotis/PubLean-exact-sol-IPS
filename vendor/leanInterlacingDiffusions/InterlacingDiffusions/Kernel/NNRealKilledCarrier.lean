module

public import InterlacingDiffusions.Kernel.SignedBackwardIdentification
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier

/-! The real-time backward identification consumes a genuine nonnegative-time
trajectory on a full live carrier. A fixed live state fills values outside
the carrier while preserving every surviving observation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace InterlacingDiffusions

/-- View the physical nonnegative extended clock as a real extended clock. -/
def nnrealClockToReal (τ : WithTop ℝ≥0) : WithTop ℝ :=
  WithTop.map (fun s : ℝ≥0 => (s : ℝ)) τ

theorem lt_nnrealClockToReal_iff {t : ℝ} (ht : 0 ≤ t) (τ : WithTop ℝ≥0) :
    (t : WithTop ℝ) < nnrealClockToReal τ ↔ (t.toNNReal : WithTop ℝ≥0) < τ := by
  cases τ using WithTop.recTopCoe with
  | top => simp only [nnrealClockToReal, WithTop.map_top, WithTop.coe_lt_top]
  | coe r =>
    rw [nnrealClockToReal, WithTop.map_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
      ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht]

theorem lt_nnrealClockToReal_of_neg {t : ℝ} (ht : t < 0) (τ : WithTop ℝ≥0) :
    (t : WithTop ℝ) < nnrealClockToReal τ := by
  cases τ using WithTop.recTopCoe with
  | top => simp only [nnrealClockToReal, WithTop.map_top, WithTop.coe_lt_top]
  | coe r =>
    rw [nnrealClockToReal, WithTop.map_coe, WithTop.coe_lt_coe]
    exact ht.trans_le r.coe_nonneg

theorem measurableSet_lt_nnrealClockToReal {Ω : Type*} [MeasurableSpace Ω]
    (τ : Ω → WithTop ℝ≥0)
    (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}) (t : ℝ) :
    MeasurableSet {ω | (t : WithTop ℝ) < nnrealClockToReal (τ ω)} := by
  by_cases ht : 0 ≤ t
  · convert hτ t.toNNReal using 1
    ext ω
    exact lt_nnrealClockToReal_iff ht (τ ω)
  · convert MeasurableSet.univ using 1
    ext ω
    exact iff_true_intro (lt_nnrealClockToReal_of_neg (lt_of_not_ge ht) (τ ω))

/-- A total carrier-valued version. The fixed value is used outside the
carrier. On the live event it retains the original state. -/
def liveCarrierPath {Ω E : Type*} {S : Set E} (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (t : ℝ) (ω : Ω) : S := by
  classical
  exact if hz : Z t.toNNReal ω ∈ S then ⟨Z t.toNNReal ω,hz⟩ else z₀

theorem liveCarrierPath_coe_of_mem {Ω E : Type*} {S : Set E} (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (t : ℝ) (ω : Ω) (h : Z t.toNNReal ω ∈ S) :
    (liveCarrierPath z₀ Z t ω : E) = Z t.toNNReal ω := by
  simp only [liveCarrierPath, dite_eq_left h]

theorem liveCarrierPath_measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S) (Z : ℝ≥0 → Ω → E)
    (hZ : ∀ s, Measurable (Z s)) (t : ℝ) :
    Measurable (liveCarrierPath z₀ Z t) := by
  classical
  apply (MeasurableEmbedding.subtype_coe hS).measurable_comp_iff.mp
  have he : (fun ω => ((liveCarrierPath z₀ Z t ω : S) : E)) =
      fun ω => if Z t.toNNReal ω ∈ S then Z t.toNNReal ω else (z₀ : E) := by
    funext ω
    by_cases hω : Z t.toNNReal ω ∈ S <;> simp [liveCarrierPath,hω]
  change Measurable (fun ω => ((liveCarrierPath z₀ Z t ω : S) : E))
  rw [he]
  exact Measurable.ite (hZ t.toNNReal hS) (hZ t.toNNReal) measurable_const

theorem continuousAt_liveCarrierPath_of_alive {Ω E : Type*} [TopologicalSpace E]
    {S : Set E} (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hZc : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) s)
    (hZS : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S)
    {t : ℝ} (ht : (t : WithTop ℝ) < nnrealClockToReal (τ ω)) :
    ContinuousAt (fun s => liveCarrierPath z₀ Z s ω) t := by
  by_cases htn : 0 ≤ t
  · have ht' := (lt_nnrealClockToReal_iff htn (τ ω)).mp ht
    have ho : IsOpen {s : ℝ | (s.toNNReal : WithTop ℝ≥0) < τ ω} :=
      isOpen_lt (WithTop.continuous_coe.comp continuous_real_toNNReal) continuous_const
    have hE : ∀ᶠ s in 𝓝 t, (s.toNNReal : WithTop ℝ≥0) < τ ω := ho.mem_nhds ht'
    have hC : ContinuousAt (fun s : ℝ => Z s.toNNReal ω) t :=
      (hZc t.toNNReal ht').tendsto.comp continuous_real_toNNReal.continuousAt.tendsto
    apply (IsInducing.subtypeVal.continuousAt_iff).2
    exact hC.congr_of_eventuallyEq (hE.mono fun s hs => liveCarrierPath_coe_of_mem z₀ Z s ω (hZS _ hs))
  · have hE : ∀ᶠ s : ℝ in 𝓝 t, s < 0 := Iio_mem_nhds (lt_of_not_ge htn)
    have hc : ContinuousAt (fun _ : ℝ => liveCarrierPath z₀ Z 0 ω) t := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hE] with s hs
    classical
    have he : s.toNNReal = (0 : ℝ).toNNReal :=
      (Real.toNNReal_of_nonpos hs.le).trans Real.toNNReal_zero.symm
    exact congrArg (fun r : ℝ≥0 => if hr : Z r ω ∈ S then (⟨Z r ω,hr⟩ : S) else z₀) he

theorem continuousOn_liveCarrierPath_before_killing {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω}
    {S : Set E} (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (hZc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) s)
    (hZS : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S) :
    ∀ᵐ ω ∂P, ContinuousOn (fun s => liveCarrierPath z₀ Z s ω)
      {s | (s : WithTop ℝ) < nnrealClockToReal (τ ω)} := by
  filter_upwards [hZc,hZS] with ω hc hm t ht
  exact (continuousAt_liveCarrierPath_of_alive z₀ Z τ ω hc hm ht).continuousWithinAt

/-- On positive time the strict survival expectation of a nonnegative-time
trajectory agrees with its real-clock carrier version and is right continuous. -/
theorem killedLiveCarrierExpectation_rightContinuous {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Set E} (hS : MeasurableSet S)
    (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (f : S →ᵇ ℝ)
    (hτ : ∀ s : ℝ≥0, MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ s, Measurable (Z s))
    (hZc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) s)
    (hZS : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → Z s ω ∈ S)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => ∫ ω, (if (s.toNNReal : WithTop ℝ≥0) < τ ω then
      f (liveCarrierPath z₀ Z s ω) else 0) ∂P) (𝓝[>] t)
      (𝓝 (∫ ω, (if (t.toNNReal : WithTop ℝ≥0) < τ ω then
        f (liveCarrierPath z₀ Z t ω) else 0) ∂P)) := by
  have h := killedTerminalExpectation_rightContinuous (fun ω => nnrealClockToReal (τ ω))
    (liveCarrierPath z₀ Z) f (measurableSet_lt_nnrealClockToReal τ hτ)
    (fun s => (liveCarrierPath_measurable hS z₀ Z hZ s).aestronglyMeasurable)
    (continuousOn_liveCarrierPath_before_killing z₀ Z τ hZc hZS) t
  have he (s : ℝ) (hs : 0 ≤ s) :
      (∫ ω, killedTerminalTest (fun ω => nnrealClockToReal (τ ω)) (liveCarrierPath z₀ Z) f s ω ∂P) =
        ∫ ω, (if (s.toNNReal : WithTop ℝ≥0) < τ ω then f (liveCarrierPath z₀ Z s ω) else 0) ∂P := by
    simp only [killedTerminalTest, lt_nnrealClockToReal_iff hs]
  rw [← he t ht]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact he s (ht.trans (le_of_lt hs))

end InterlacingDiffusions
