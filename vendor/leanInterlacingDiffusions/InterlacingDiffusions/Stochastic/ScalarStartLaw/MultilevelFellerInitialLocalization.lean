module

public import InterlacingDiffusions.Stochastic.FellerReflectedCutoffNonarrival
public import LaguerreEvolution.Internal.ClosedExitClockControl
import Mathlib.Tactic

/-! Localize Feller tests on time-zero events so that random initial values
do not need a moment hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A sensor disabled at time zero outside its initial localization event. -/
def multilevelInitialEventSensor (A : Set Ω) (q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Set.indicator A (q t) ω

theorem multilevelInitialEventSensor_adapted
    (ℱ : Filtration ℝ≥0 mΩ) {A : Set Ω} {q : ℝ≥0 → Ω → ℝ}
    (hA : MeasurableSet[ℱ 0] A) (hqa : StronglyAdapted ℱ q) :
    StronglyAdapted ℱ (multilevelInitialEventSensor A q) :=
  fun t => (hqa t).indicator (ℱ.mono bot_le A hA)

theorem multilevelInitialEventSensor_continuous
    {A : Set Ω} {q : ℝ≥0 → Ω → ℝ} {ω : Ω} (hqc : Continuous (fun t => q t ω)) :
    Continuous (fun t => multilevelInitialEventSensor A q t ω) := by
  by_cases h : ω ∈ A
  · simpa only [multilevelInitialEventSensor,indicator_of_mem h] using hqc
  · simpa only [multilevelInitialEventSensor,indicator_of_notMem h] using
      (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))

theorem multilevelInitialEventSensor_exit (A : Set Ω) (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (multilevelInitialEventSensor A q) T ω =
      A.indicator (boundedClosedExitTime q T) ω := by
  classical
  by_cases h : ω ∈ A
  · simp only [multilevelInitialEventSensor,boundedClosedExitTime,indicator_of_mem h]
  · rw [indicator_of_notMem h]
    apply le_antisymm _ bot_le
    exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨bot_le,by
      simp only [multilevelInitialEventSensor,indicator_of_notMem h,le_rfl]⟩)

/-- Localize a mean increment to the initial event when the clock is zero
outside the event, using the original probability and drivers. -/
theorem multilevel_initialEvent_mean_le {A : Set Ω} (hA : MeasurableSet A)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hout : ∀ᵐ ω ∂P, ω ∉ A → f ω = g ω) (C : ℝ)
    (hMean : (∫ ω, f ω ∂P) ≤ (∫ ω, g ω ∂P) + C) :
    Integrable (A.indicator f) P ∧
      (∫ ω, A.indicator f ω ∂P) ≤ (∫ ω, A.indicator g ω ∂P) + C := by
  refine ⟨hf.indicator hA,?_⟩
  have hEq : (∫ ω in Aᶜ, f ω ∂P) = ∫ ω in Aᶜ, g ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hout, ae_restrict_mem hA.compl] with ω he hw
    exact he hw
  rw [← integral_add_compl hA hf,← integral_add_compl hA hg,hEq] at hMean
  rw [integral_indicator hA,integral_indicator hA]
  linarith only [hMean]

/-- The time-zero events can vary with the lower compact clearance index.
Fatou sees the nonnegative tests only on the relevant event. -/
theorem ae_multilevel_lifetime_eq_top_of_localized_feller
    {ι : Type*} [Fintype ι] (A : ℕ → Set Ω)
    (F : ℕ → ι → ℕ → Ω → ℝ) (d : ℕ → ι → ℕ → ℝ)
    (κ υ : ℕ → Ω → ℝ≥0)
    (hCovers : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ j, ω ∈ A j ∧ t < υ j ω)
    (hMean : ∀ j i, ∃ K : ℝ, ∀ n, Integrable (F j i n) P ∧
      (∫ ω, F j i n ω ∂P) ≤ K)
    (hPos : ∀ j i n, 0 ≤ᵐ[P] F j i n) (hDiv : ∀ j i, Tendsto (d j i) atTop atTop)
    (hExit : ∀ j, ∀ᵐ ω ∂P, ω ∈ A j → (∀ n, κ n ω < υ j ω) →
      ∀ᶠ n in atTop, ∃ i, d j i n ≤ F j i n ω) :
    ∀ᵐ ω ∂P, (⨆ n, (κ n ω : WithTop ℝ≥0)) = ⊤ := by
  have hNo (j : ℕ) := ae_not_eventually_one_cutoff_of_bounded_test_means (F j) (d j)
    (hMean j) (hPos j) (hDiv j)
  filter_upwards [ae_all_iff.mpr hNo,ae_all_iff.mpr hExit,hCovers] with ω hN hE hC
  by_contra h
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨j,hj,hjT⟩ := hC t
  refine hN j (hE j hj fun n => ?_)
  exact WithTop.coe_lt_coe.mp ((le_iSup (fun k => (κ k ω : WithTop ℝ≥0)) n).trans_lt
    (ht.symm ▸ WithTop.coe_lt_coe.mpr hjT))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
