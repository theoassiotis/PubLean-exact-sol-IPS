module

public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Conditional epsilon removal for actual strict-survival tests. The
initial trace is used at surviving terminal states in the good set, and
the earlier state uses only a positive-time right limit. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace InterlacingDiffusions

private theorem tendsto_pos_add_nhdsWithin (u : ℝ) :
    Tendsto (fun ε : ℝ => u+ε) (𝓝[>] (0 : ℝ)) (𝓝[>] u) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_ ,?_⟩
  · have hc : ContinuousAt (fun ε : ℝ => u+ε) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lt_add_of_pos_right u hε

/-- Remove the positive offset in a backward identity tested on a fixed
past event. Both survival tests use their own time. The initial trace is
only needed at surviving good terminal states, and the earlier test
uses its positive-time right continuity. -/
theorem killedTerminal_setIntegral_eq_of_conditional_backward_at_good_time
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Set Ω) (τ : Ω → WithTop ℝ) (Z : ℝ → Ω → E)
    (f : E → ℝ) (Q : ℝ → E → ℝ) (good : Set E)
    {s t : ℝ}
    (hQright : ∀ z, Tendsto (fun r => Q r z) (𝓝[>] (t-s)) (𝓝 (Q (t-s) z)))
    (hBack : ∀ ε > 0, (∫ ω in A, killedTerminalTest τ Z (Q ε) t ω ∂P) =
      ∫ ω in A, killedTerminalTest τ Z (Q (t-s+ε)) s ω ∂P)
    (hInit : ∀ z ∈ good, Tendsto (fun ε => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (f z)))
    (hGood : ∀ᵐ ω ∂P, (t : WithTop ℝ) < τ ω → Z t ω ∈ good)
    (hMeas : ∀ ε > 0, AEStronglyMeasurable (killedTerminalTest τ Z (Q ε) t) P ∧
      AEStronglyMeasurable (killedTerminalTest τ Z (Q (t-s+ε)) s) P)
    (bound : Ω → ℝ) (hBoundInt : Integrable bound P)
    (hBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖killedTerminalTest τ Z (Q ε) t ω‖ ≤ bound ω ∧
      ‖killedTerminalTest τ Z (Q (t-s+ε)) s ω‖ ≤ bound ω) :
    Integrable (killedTerminalTest τ Z f t) P ∧
    Integrable (killedTerminalTest τ Z (Q (t-s)) s) P ∧
    (∫ ω in A, killedTerminalTest τ Z f t ω ∂P) =
      ∫ ω in A, killedTerminalTest τ Z (Q (t-s)) s ω ∂P := by
  let δ (n : ℕ) := 1/((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδt : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hδ⟩
  obtain ⟨N,hN⟩ := (hδt.eventually hBound).exists_forall_of_atTop
  let ε (n : ℕ) := δ (n+N)
  have hε (n : ℕ) : 0 < ε n := hδ (n+N)
  have hεt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    hδt.comp (tendsto_add_atTop_nat N)
  let X (n : ℕ) := killedTerminalTest τ Z (Q (ε n)) t
  let Y (n : ℕ) := killedTerminalTest τ Z (Q (t-s+ε n)) s
  let x := killedTerminalTest τ Z f t
  let y := killedTerminalTest τ Z (Q (t-s)) s
  have hXL : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)) := by
    filter_upwards [hGood] with ω hw
    by_cases hτ : (t : WithTop ℝ) < τ ω
    · simpa only [X,x,killedTerminalTest,ite_eq_left hτ,Function.comp_def] using
        (hInit (Z t ω) (hw hτ)).comp hεt
    · simpa only [X,x,killedTerminalTest,ite_eq_right hτ] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hYL : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)) := by
    apply Eventually.of_forall
    intro ω
    by_cases hτ : (s : WithTop ℝ) < τ ω
    · simpa only [Y,y,killedTerminalTest,ite_eq_left hτ,Function.comp_def] using
        (hQright (Z s ω)).comp ((tendsto_pos_add_nhdsWithin (t-s)).comp hεt)
    · simpa only [Y,y,killedTerminalTest,ite_eq_right hτ] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  apply Stochastic.setIntegral_eq_of_dominated_cutoff_limits A X Y x y bound
    (fun n => (hMeas (ε n) (hε n)).1) (fun n => (hMeas (ε n) (hε n)).2) hBoundInt
    (fun n => hN (n+N) (Nat.le_add_left _ _)) hXL hYL
  intro n
  have hmt := hMeas (ε n) (hε n)
  have hbn := hN (n+N) (Nat.le_add_left _ _)
  have hIX : Integrable (X n) P := hBoundInt.mono' hmt.1 (hbn.mono (fun _ h => h.1))
  have hIY : Integrable (Y n) P := hBoundInt.mono' hmt.2 (hbn.mono (fun _ h => h.2))
  rw [integral_sub hIX.integrableOn hIY.integrableOn,sub_eq_zero]
  exact hBack (ε n) (hε n)

/-- The same conditional epsilon limit on the full live subtype of a path
with a nonnegative clock. The source test is evaluated before the exact
strict lifetime gate in both time variables. -/
theorem nnrealKilledCarrier_setIntegral_eq_of_conditional_backward_at_good_time
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Set E}
    (A : Set Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (f : S → ℝ) (Q : ℝ → S → ℝ) (good : Set S)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hQright : ∀ z, Tendsto (fun r => Q r z) (𝓝[>] (t-s)) (𝓝 (Q (t-s) z)))
    (hBack : ∀ ε > 0, (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q ε) t ω ∂P) =
      ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q (t-s+ε)) s ω ∂P)
    (hInit : ∀ z ∈ good, Tendsto (fun ε => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (f z)))
    (hGood : ∀ᵐ ω ∂P, (t.toNNReal : WithTop ℝ≥0) < τ ω →
      liveCarrierPath z₀ Z t ω ∈ good)
    (hMeas : ∀ ε > 0, AEStronglyMeasurable (nnrealKilledCarrierTest z₀ Z τ (Q ε) t) P ∧
      AEStronglyMeasurable (nnrealKilledCarrierTest z₀ Z τ (Q (t-s+ε)) s) P)
    (bound : Ω → ℝ) (hBoundInt : Integrable bound P)
    (hBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖nnrealKilledCarrierTest z₀ Z τ (Q ε) t ω‖ ≤ bound ω ∧
      ‖nnrealKilledCarrierTest z₀ Z τ (Q (t-s+ε)) s ω‖ ≤ bound ω) :
    Integrable (nnrealKilledCarrierTest z₀ Z τ f t) P ∧
    Integrable (nnrealKilledCarrierTest z₀ Z τ (Q (t-s)) s) P ∧
    (∫ ω in A, nnrealKilledCarrierTest z₀ Z τ f t ω ∂P) =
      ∫ ω in A, nnrealKilledCarrierTest z₀ Z τ (Q (t-s)) s ω ∂P := by
  have ht : 0 ≤ t := hs.trans hst.le
  have hG : ∀ᵐ ω ∂P, (t : WithTop ℝ) < nnrealClockToReal (τ ω) →
      liveCarrierPath z₀ Z t ω ∈ good :=
    hGood.mono (fun ω hw htτ => hw ((lt_nnrealClockToReal_iff ht (τ ω)).mp htτ))
  simp only [← killedTerminalTest_nnrealClockToReal z₀ Z τ _ hs,
    ← killedTerminalTest_nnrealClockToReal z₀ Z τ _ ht] at hBack hMeas hBound ⊢
  exact killedTerminal_setIntegral_eq_of_conditional_backward_at_good_time A
    (fun ω => nnrealClockToReal (τ ω)) (liveCarrierPath z₀ Z) f Q good
    hQright hBack hInit hG hMeas bound hBoundInt hBound

end InterlacingDiffusions
