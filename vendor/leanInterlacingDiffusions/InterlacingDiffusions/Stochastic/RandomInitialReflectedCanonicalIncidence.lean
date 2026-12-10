module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalGeometry

/-! The actual moving wall inequalities and autonomy-row ordering hold
simultaneously at every time on the canonical continuous paths. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

variable {Ω E ι κ : Type*} {mΩ : MeasurableSpace Ω} [MetricSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [Fintype κ]
  {Q : Measure C(ℝ≥0,E)}
  (P : ℕ → Measure Ω)
  (Z : ℝ≥0 → Ω → E) (W : (n : ℕ) → Ω → Segment E n)
  (hW : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t : Iic (n : ℝ≥0), W n ω t = Z t.val ω)
  (hLaw : ∀ (n : ℕ), IdentDistrib (W n) (restrict n) (P n) Q)

include W hW hLaw in
/-- Every genuine lower and upper wall bounds the actual reflected
coordinate at all times simultaneously on the canonical law. -/
theorem ae_moving_wall_bounds_of_windows [LT κ]
    (w : InterlacingWallIndices ι κ) (pair : C(E,(ι → ℝ) × (κ → ℝ)))
    (hBounds : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0),
      (∀ i k, w.lower i = some k → (pair (Z t ω)).2 k ≤ (pair (Z t ω)).1 i) ∧
      (∀ i k, w.upper i = some k → (pair (Z t ω)).1 i ≤ (pair (Z t ω)).2 k)) :
    ∀ᵐ f ∂Q, ∀ t : ℝ≥0,
      (∀ i k, w.lower i = some k → (pair (f t)).2 k ≤ (pair (f t)).1 i) ∧
      (∀ i k, w.upper i = some k → (pair (f t)).1 i ≤ (pair (f t)).2 k) := by
  have hLower (i : ι) : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, 0 ≤ w.lowerContactGap i (pair (f t)) := by
    let gap : C(E,ℝ) := ⟨fun e => w.lowerContactGap i (pair e),
      (w.continuous_lowerContactGap i).comp pair.continuous⟩
    apply ae_all_time_in_closed_of_windows P Z W hW hLaw gap (J := Ici 0) isClosed_Ici
    intro n
    filter_upwards [hBounds n] with ω h t ht
    change 0 ≤ w.lowerContactGap i (pair (Z t ω))
    cases hWall : w.lower i with
    | none => simp [InterlacingWallIndices.lowerContactGap,hWall]
    | some k =>
        simpa only [InterlacingWallIndices.lowerContactGap,hWall,sub_nonneg] using
          (h t ht).1 i k hWall
  have hUpper (i : ι) : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, 0 ≤ w.upperContactGap i (pair (f t)) := by
    let gap : C(E,ℝ) := ⟨fun e => w.upperContactGap i (pair e),
      (w.continuous_upperContactGap i).comp pair.continuous⟩
    apply ae_all_time_in_closed_of_windows P Z W hW hLaw gap (J := Ici 0) isClosed_Ici
    intro n
    filter_upwards [hBounds n] with ω h t ht
    change 0 ≤ w.upperContactGap i (pair (Z t ω))
    cases hWall : w.upper i with
    | none => simp [InterlacingWallIndices.upperContactGap,hWall]
    | some k =>
        simpa only [InterlacingWallIndices.upperContactGap,hWall,sub_nonneg] using
          (h t ht).2 i k hWall
  filter_upwards [ae_all_iff.mpr hLower,ae_all_iff.mpr hUpper] with f hl hu t
  constructor
  · intro i k hk
    exact sub_nonneg.mp (by simpa only [InterlacingWallIndices.lowerContactGap,hk] using hl i t)
  · intro i k hk
    exact sub_nonneg.mp (by simpa only [InterlacingWallIndices.upperContactGap,hk] using hu i t)

include W hW hLaw in
/-- A row which is strictly ordered on the whole surviving source
horizon remains strictly ordered at every time on the canonical law. -/
theorem ae_strict_order_of_windows [Preorder κ] (row : C(E,κ → ℝ))
    (hStrict : ∀ (n : ℕ), ∀ᵐ ω ∂P n, ∀ t ≤ (n : ℝ≥0), StrictMono (row (Z t ω))) :
    ∀ᵐ f ∂Q, ∀ t : ℝ≥0, StrictMono (row (f t)) := by
  have hPair (i k : κ) : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, i < k → row (f t) i < row (f t) k := by
    by_cases h : i < k
    · let gap : C(E,ℝ) := ⟨fun e => row e k-row e i,
        ((continuous_apply k).comp row.continuous).sub ((continuous_apply i).comp row.continuous)⟩
      have hg : ∀ᵐ f ∂Q, ∀ t : ℝ≥0, gap (f t) ∈ Ioi 0 := by
        apply ae_all_time_in_open_of_windows P Z W hW hLaw gap isOpen_Ioi
        intro n
        filter_upwards [hStrict n] with ω hs t ht
        exact sub_pos.mpr (hs t ht h)
      exact hg.mono fun _ he t _ => sub_pos.mp (he t)
    · exact Eventually.of_forall fun _ _ hn => (h hn).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hPair i)] with f hf t i k hik
  exact hf i k t hik

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
