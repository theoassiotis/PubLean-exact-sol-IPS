module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomEquations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularKillingFaces

/-! Cofinal actual regular cutoff values retain the literal lower death.
The resulting determinant traces treat the physical regular wall as an
absorbing endpoint for the dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {isLower : Bool} {wall c : ℝ} {x : ι → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "qY" => RandomInitialDualClock.stageSensor F
local notation "κ" => A.clock C

/-- At every finite lifetime the actual joint clocks converge to the
original cutoff. Monotonicity of the upper approximants is unnecessary. -/
theorem clock_tendsto_of_finite_lifetime (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, S.lifetime ω = (u : WithTop ℝ≥0) →
      Tendsto (fun j => κ j ω) atTop (𝓝 u) := by
  filter_upwards [A.clock_eventually_covers C hy,ae_all_iff.mpr (A.clock_lt_lifetime C)]
    with ω hCov hLt u hu
  apply tendsto_order.mpr
  refine ⟨?_,?_⟩
  · intro t ht
    exact hCov t ((WithTop.coe_lt_coe.mpr ht).trans_eq hu.symm)
  · intro t ht
    exact Eventually.of_forall fun j =>
      (WithTop.coe_lt_coe.mp ((hLt j).trans_eq hu)).trans ht

/-- The actual capped lower row has the three death traces needed by
the literal reflected-primal determinant. -/
theorem capped_cutoff_death_faces (R : ScalarDiffusionRegularOn a b I)
    (hy : ∀ ω, StrictMono (y ω)) (T : ℝ≥0) :
    let Y (j : ℕ) (ω : Ω) := RandomInitialDualClock.raw F j (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < S.lifetime ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, Y j ω i ∈ J) ∧
        ∃ i k : Fin (n+1), i ≠ k ∧ Tendsto (fun j => dist (Y j ω i) (Y j ω k)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (wall : EReal))) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop
        (𝓝 (if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I))) := by
  intro Y
  have hEnds := ae_all_iff.mpr fun i => (G i).finite_lifetime_endpoint_boundary R.dual
  filter_upwards [A.clock_tendsto_of_finite_lifetime C hy,A.lifetime_eq,
    RandomInitialDualClock.finite_death_cases G hy,
    RandomInitialDualClock.tendsto_gap_zero_at_interior_death_of_subcutoff G hy,
    RandomInitialDualClock.eventually_compact_range_of_live_coordinate_subcutoff G,
    RandomInitialDualClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff G R.dual,hEnds]
    with ω hClock hLife hCases hColl hCompact hTrace hBoundary hDead
  obtain ⟨u,huT,huEq,hCase⟩ := hCases T (fun h => hDead (h.trans_eq hLife.symm))
  let r (j : ℕ) := min T (κ j ω)
  have hR (j : ℕ) : r j ≤ τY j ω := (min_le_right _ _).trans (A.clock_le_lower C j ω)
  have hTr : Tendsto r atTop (𝓝 u) := by
    have ht := hClock u (hLife.trans huEq)
    simpa only [r,min_eq_right huT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min ht
  rcases hCase with ⟨hPhysical,_⟩ | ⟨i,hAt⟩
  · obtain ⟨J,hJ,hJI,hJY⟩ := hCompact u hPhysical r hR hTr
    exact Or.inl ⟨J,hJ,hJI,hJY,hColl u huEq hPhysical r hR hTr⟩
  · have hCon := hTrace u i hAt r hR hTr
    obtain ⟨hIn,hOut⟩ := hBoundary i u hAt
    rcases eq_endpoint_of_mem_interior_closure R.ordConnected hIn hOut with h | h
    · by_cases hs : isLower = true
      · have hw : scalarAbsorbingLower I = (wall : EReal) := by
          simpa only [ite_eq_left hs] using C.physical_endpoint_eq
        exact Or.inr (Or.inl ⟨i,h.trans hw ▸ hCon⟩)
      · exact Or.inr (Or.inr ⟨i,by simpa only [ite_eq_right hs] using h ▸ hCon⟩)
    · by_cases hs : isLower = true
      · exact Or.inr (Or.inr ⟨i,by simpa only [ite_eq_left hs] using h ▸ hCon⟩)
      · have hw : scalarAbsorbingUpper I = (wall : EReal) := by
          simpa only [ite_eq_right hs] using C.physical_endpoint_eq
        exact Or.inr (Or.inl ⟨i,h.trans hw ▸ hCon⟩)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
