module

public import InfiniteDyson.StieltjesCommonMonitor
public import InfiniteDyson.OriginalThresholdStop
public import InfiniteDyson.StieltjesLocalization
public import InfiniteDyson.BurgersLocalMartingale

/-! Original-filtration common stopping times and the two stopped compensator
bounds in Assiotis–Li, Lemma 8.23, arXiv:2609.26386v1. The fixed pair of spectral
arguments is the scope needed by the local-martingale predicates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace InfiniteDyson
noncomputable section

/-- A positive time at or before a closed threshold has value at most the
threshold, even when the initial value may already exceed it. -/
theorem le_level_of_pos_le_originalUpperThresholdTime
    {Ω : Type*} {Y : Time → Ω → ℝ} {ω : Ω} {R : ℝ}
    (hc : Continuous (fun t => Y t ω)) {t : Time} (ht : 0 < t)
    (hle : (t : WithTop Time) ≤ originalUpperThresholdTime Y R ω) : Y t ω ≤ R := by
  rw [originalUpperThresholdTime_eq_of_continuous hc] at hle
  have h0 : Y 0 ω ≤ R := by
    by_contra! h0
    have hτ : upperThresholdTime Y R ω ≤ (0 : WithTop Time) :=
      (upperThresholdTime_le_iff hc).mpr ⟨0, le_rfl, h0.le⟩
    have ht0 : t ≤ 0 := WithTop.coe_le_coe.mp (hle.trans hτ)
    exact (not_le_of_gt ht) ht0
  by_cases hback : upperThresholdTime Y R ω ≤ (t : WithTop Time)
  · exact (upperThresholdTime_value_eq hc h0 (le_antisymm hback hle)).le
  · by_contra! hgt
    exact hback ((upperThresholdTime_le_iff hc).mpr ⟨t, le_rfl, hgt.le⟩)

/-- One original-filtration threshold sequence shared by every finite system. -/
def stieltjesCommonStop {Ω : Type*} (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω)
    (z w : ℂ) (k : ℕ) : Ω → WithTop Time :=
  originalUpperThresholdTime (stieltjesCommonMonitor I XN z w) ((k : ℝ) + 1)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration Time m} {B X : Particles Ω} {β : ℝ}

/-- Stopping is in the original filtration, on all sample paths. -/
theorem stieltjesCommonStop_isStoppingTime
    {I : ℕ → Finset ℤ} {x : ℕ → ℤ → ℝ} {XN : ℕ → Particles Ω}
    (hXN : ∀ N, FiniteDysonSolution P F B β (I N) (x N) (XN N))
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) (k : ℕ) :
    IsStoppingTime F (stieltjesCommonStop I XN z w k) :=
  originalUpperThresholdTime_isStoppingTime
    (stronglyAdapted_stieltjesCommonMonitor hXN hz hw).adapted _

omit m in
/-- Level monotonicity holds on every path, including exceptional ones. -/
theorem stieltjesCommonStop_mono
    (I : ℕ → Finset ℤ) (XN : ℕ → Particles Ω) (z w : ℂ) (ω : Ω) :
    Monotone (fun k => stieltjesCommonStop I XN z w k ω) := by
  intro k l hkl
  apply originalUpperThresholdTime_mono _ ω
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  linarith

/-- Bounded continuous prefixes imply that the actual original-filtration
threshold sequence tends to infinity on the common convergence event. -/
theorem ae_stieltjesCommonStop_tendsto_top
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k => stieltjesCommonStop (fun N => (a N).labels) XN z w k ω) atTop (𝓝 ⊤) := by
  filter_upwards [ae_stieltjesCommonMonitor_of_coupledLimit hXN hlim hz hw,
    ae_stieltjesCommonMonitor_bounded_prefix hXN hlim hz hw] with ω hω hb
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  obtain ⟨C, _, hC⟩ := hb T
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop k₀] with k hk
  apply lt_of_not_ge
  intro hτ
  change originalUpperThresholdTime _ _ _ ≤ (T : WithTop Time) at hτ
  rw [originalUpperThresholdTime_eq_of_continuous hω.1] at hτ
  obtain ⟨s, hs, hlevel⟩ := (upperThresholdTime_le_iff hω.1).mp hτ
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have := (hC s hs).1
  linarith

/-- Both finite fields are capped up to and including the common stop at all
positive times. At time zero the stopping time may be zero. -/
theorem ae_finiteStieltjes_le_commonStop_level
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    ∀ᵐ ω ∂P, ∀ k N (t : Time), 0 < t →
      (t : WithTop Time) ≤ stieltjesCommonStop (fun N => (a N).labels) XN z w k ω →
      ‖finiteStieltjesField (a N).labels (XN N) t ω z‖ ≤ (k : ℝ) + 1 ∧
      ‖finiteStieltjesField (a N).labels (XN N) t ω w‖ ≤ (k : ℝ) + 1 := by
  filter_upwards [ae_stieltjesCommonMonitor_of_coupledLimit hXN hlim hz hw] with ω hω
  intro k N t ht hτ
  have hlevel := le_level_of_pos_le_originalUpperThresholdTime hω.1 ht hτ
  exact ⟨((hω.2.2 N t).1).trans hlevel, ((hω.2.2 N t).2).trans hlevel⟩

omit m in
/-- Integration only uses positive times; hence an initial value above the
threshold creates no endpoint exception in the compensator bound. -/
theorem norm_finiteIntegratedCovariance_le_of_pos_prefix
    (I : Finset ℤ) (Y : Particles Ω) (ω : Ω) {T : Time} {η R : ℝ}
    (hη : 0 < η) {z w : ℂ} (hz : η ≤ z.im) (hw : η ≤ w.im)
    (hcap : ∀ s, 0 < s → s ≤ T →
      ‖finiteStieltjesField I Y s ω z‖ ≤ R ∧ ‖finiteStieltjesField I Y s ω w‖ ≤ R) :
    ‖finiteIntegratedCovariance I Y z w T ω‖ ≤ η⁻¹ ^ 3 * R * (T : ℝ) ∧
    ‖finiteIntegratedCovariance I Y z (star w) T ω‖ ≤ η⁻¹ ^ 3 * R * (T : ℝ) := by
  have hd {s : ℝ} (hs : s ∈ uIoc (0 : ℝ) (T : ℝ)) :
      ‖covarianceDensity (finiteStieltjes I (fun i => Y i s.toNNReal ω)) z w‖ ≤ η⁻¹ ^ 3 * R ∧
      ‖covarianceDensity (finiteStieltjes I (fun i => Y i s.toNNReal ω)) z (star w)‖ ≤ η⁻¹ ^ 3 * R := by
    rw [uIoc_of_le T.coe_nonneg] at hs
    have hpos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hle : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact norm_finite_covarianceDensity_le I _ hη hz hw (hcap _ hpos hle).1 (hcap _ hpos hle).2
  constructor
  · simpa only [finiteIntegratedCovariance, sub_zero, abs_of_nonneg T.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => (hd hs).1)
  · simpa only [finiteIntegratedCovariance, sub_zero, abs_of_nonneg T.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => (hd hs).2)


omit m in
/-- Literal stopped finite compensators are bounded for arbitrary stopping
endpoints. No continuity or measurability of the stopping map is needed here. -/
theorem norm_stopped_finiteIntegratedCovariance_le
    (I : Finset ℤ) (Y : Particles Ω) (τ : Ω → WithTop Time) (ω : Ω)
    {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) {z w : ℂ}
    (hz : η ≤ z.im) (hw : η ≤ w.im)
    (hcap : ∀ s : Time, 0 < s → (s : WithTop Time) ≤ τ ω →
      ‖finiteStieltjesField I Y s ω z‖ ≤ R ∧ ‖finiteStieltjesField I Y s ω w‖ ≤ R)
    (t : Time) :
    ‖stoppedProcess (finiteIntegratedCovariance I Y z w) τ t ω‖ ≤ η⁻¹ ^ 3 * R * (t : ℝ) ∧
    ‖stoppedProcess (finiteIntegratedCovariance I Y z (star w)) τ t ω‖ ≤ η⁻¹ ^ 3 * R * (t : ℝ) := by
  have hlocal (s : Time) (hs : (s : WithTop Time) ≤ τ ω) :=
    norm_finiteIntegratedCovariance_le_of_pos_prefix I Y ω hη hz hw
      (fun r hr hrs => hcap r hr ((WithTop.coe_le_coe.mpr hrs).trans hs))
  by_cases ht : (t : WithTop Time) ≤ τ ω
  · simpa only [stoppedProcess_eq_of_le ht] using hlocal t ht
  · have hτt : τ ω ≤ (t : WithTop Time) := le_of_not_ge ht
    have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτt
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hst : s ≤ t := WithTop.coe_le_coe.mp (hs ▸ hτt)
    have hprefix := hlocal s (le_of_eq hs)
    have hbound : η⁻¹ ^ 3 * R * (s : ℝ) ≤ η⁻¹ ^ 3 * R * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (by positivity)
    simpa only [stoppedProcess_eq_of_ge hτt, ← hs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      And.intro (hprefix.1.trans hbound) (hprefix.2.trans hbound)

/-- Both literal stopped finite compensators have the same deterministic cap,
uniformly over the entire finite sequence. -/
theorem ae_stopped_finiteIntegratedCovariance_le_commonStop
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {η : ℝ} (hη : 0 < η) {z w : ℂ} (hz : η ≤ z.im) (hw : η ≤ w.im) :
    ∀ᵐ ω ∂P, ∀ k N (t : Time),
      ‖stoppedProcess (finiteIntegratedCovariance (a N).labels (XN N) z w)
        (stieltjesCommonStop (fun N => (a N).labels) XN z w k) t ω‖ ≤
          η⁻¹ ^ 3 * ((k : ℝ) + 1) * (t : ℝ) ∧
      ‖stoppedProcess (finiteIntegratedCovariance (a N).labels (XN N) z (star w))
        (stieltjesCommonStop (fun N => (a N).labels) XN z w k) t ω‖ ≤
          η⁻¹ ^ 3 * ((k : ℝ) + 1) * (t : ℝ) := by
  filter_upwards [ae_finiteStieltjes_le_commonStop_level hXN hlim
    (hη.trans_le hz) (hη.trans_le hw)] with ω hω k N t
  exact norm_stopped_finiteIntegratedCovariance_le (a N).labels (XN N) _ ω hη
    (by positivity) hz hw (fun s hs hτ => hω k N s hs hτ) t


/-- The exact stopping and exhaustion input required by
`CommonBurgersLocalization`, for the explicitly constructed common stops. -/
theorem stieltjesCommonStop_localizing
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {z w : ℂ} (hz : z ∈ upperHalfPlane) (hw : w ∈ upperHalfPlane) :
    (∀ k, IsStoppingTime F (stieltjesCommonStop (fun N => (a N).labels) XN z w k)) ∧
    ∀ᵐ ω ∂P,
      Monotone (fun k => stieltjesCommonStop (fun N => (a N).labels) XN z w k ω) ∧
      Tendsto (fun k => stieltjesCommonStop (fun N => (a N).labels) XN z w k ω) atTop (𝓝 ⊤) := by
  refine ⟨stieltjesCommonStop_isStoppingTime hXN hz hw, ?_⟩
  filter_upwards [ae_stieltjesCommonStop_tendsto_top hXN hlim hz hw] with ω hω
  exact ⟨stieltjesCommonStop_mono _ _ _ _ ω, hω⟩

/-- Deterministic nonnegative real caps for the two literal stopped finite
compensators, in the exact quantifier order used by the localization input. -/
theorem stieltjesCommonStop_compensator_caps
    {a : ℕ → FiniteRow} {XN : ℕ → Particles Ω} {γ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hlim : CoupledLimit P a XN X γ)
    {η : ℝ} (hη : 0 < η) {z w : ℂ} (hz : η ≤ z.im) (hw : η ≤ w.im)
    (k : ℕ) (t : Time) :
    ∃ C_A C_D : ℝ≥0,
      (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess
        (finiteIntegratedCovariance (a N).labels (XN N) z w)
        (stieltjesCommonStop (fun N => (a N).labels) XN z w k) t ω‖ ≤ C_A) ∧
      (∀ N, ∀ᵐ ω ∂P, ‖stoppedProcess
        (finiteIntegratedCovariance (a N).labels (XN N) z (star w))
        (stieltjesCommonStop (fun N => (a N).labels) XN z w k) t ω‖ ≤ C_D) := by
  let C : ℝ≥0 := ⟨η⁻¹ ^ 3 * ((k : ℝ) + 1) * (t : ℝ), by positivity⟩
  refine ⟨C, C, ?_, ?_⟩
  · intro N
    filter_upwards [ae_stopped_finiteIntegratedCovariance_le_commonStop hXN hlim hη hz hw]
      with ω hω
    exact (hω k N t).1
  · intro N
    filter_upwards [ae_stopped_finiteIntegratedCovariance_le_commonStop hXN hlim hη hz hw]
      with ω hω
    exact (hω k N t).2

end
end InfiniteDyson
