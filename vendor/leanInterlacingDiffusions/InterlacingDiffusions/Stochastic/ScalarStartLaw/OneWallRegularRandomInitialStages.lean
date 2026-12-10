module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomGeometry

/-! Genuine regular-wall compact upper prefixes above an initially random
autonomous lower row. All equations use the original physical coefficients
and the same Brownian drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)), RandomInitialInteriorPrefix
    P (YB i) (hYB i) ℱ (hYBa i) (hindY i) (fun r => Real.sqrt (2*a r))
    (fun r => deriv a r-b r) (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (C : CommonLowerCharts n isLower wall E x)

/-- Genuine ranked walls are unchanged. An exterior slot uses the closed
regular boundary on the selected side and the padded endpoint otherwise. -/
def randomLower (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (C.outer.lower j) w.lower

def randomUpper (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (C.outer.upper j) w.upper

set_option quotPrecheck false
local notation "lo" => randomLower F w C
local notation "hi" => randomUpper F w C
local notation "Ywalls" => RandomInitialDualClock.walls F
local notation "σ" => (fun r => Real.sqrt (2*a r))

variable (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))

include hy hY₀ in
omit [Fintype ι] [Nonempty ι] in
theorem random_wall_mem_inner (j : ℕ) (ω : Ω) (t : ℝ≥0) (k : Fin (n+1)) :
    Ywalls j t ω k ∈ Ioo (C.inner.lower j) (C.inner.upper j) :=
  C.y_mem_inner j k (RandomInitialDualClock.walls_bounds F j ω t (hy ω) (hY₀ j ω) k)

include hy hY₀ in
omit [Fintype ι] [Nonempty ι] in
theorem random_lower_lt_upper
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) : lo j i ω t < hi j i ω t := by
  have hInner (k : Fin (n+1)) := random_wall_mem_inner F C hy hY₀ j ω t k
  have hPad := C.inner_outer_bounds j
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [randomLower,randomUpper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply]
      using C.outer.lower_lt_upper j
  · rename_i k
    simpa only [randomLower,randomUpper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using hPad.1.trans_lt (hInner k).1
  · rename_i k
    simpa only [randomLower,randomUpper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (hInner k).2.trans_le hPad.2
  · rename_i k k'
    simpa only [randomLower,randomUpper,InterlacingWallIndices.wall,hl,hu,RandomInitialDualClock.wallPath_apply]
      using RandomInitialDualClock.walls_strictMono F j ω t (hy ω) (hY₀ j ω) (w.ordered i k k' hl hu)

include hy hY₀ in
omit [Nonempty ι] in
/-- The actual compact upper equations use the source coefficients,
including their continuous (BC+) values at the reflecting end. -/
theorem exists_randomPrefixes
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hInitL : ∀ ω i k, w.lower i = some k → y ω k ≤ x i)
    (hInitU : ∀ ω i k, w.upper i = some k → x i ≤ y ω k) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
      (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j) (lo j) (hi j) (fun i _ => x i)) := by
  have hExists (j : ℕ) := by
    let l := C.outer.lower j
    let u := C.outer.upper j
    have hEnd : (if isLower then l else u) = wall := C.outer.physical_wall j
    have hDOM : Icc l u \ {if isLower then l else u} ⊆ I := by rw [hEnd]; exact C.outer.chart_subset j
    obtain ⟨hB,hσ,hN⟩ := (hEnd.symm ▸ D : ScalarRegularEndpointLimits a b I (if isLower then l else u)).compact_coefficients
      R isLower (C.outer.lower_lt_upper j) hDOM L hb hρ hnoise
    have hYa (k : Fin (n+1)) : Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j k ω t) :=
      fun t => (RandomInitialDualClock.wallPath_adapted F j k t).measurable
    have hInitLo (i : ι) (ω : Ω) : lo j i ω 0 ≤ x i := by
      cases h : w.lower i with
      | none =>
          simpa only [randomLower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            (C.inner_outer_bounds j).1.trans (C.x_mem_inner j i).1
      | some k =>
          simpa only [randomLower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
            RandomInitialDualClock.walls_initial] using hInitL ω i k h
    have hInitHi (i : ι) (ω : Ω) : x i ≤ hi j i ω 0 := by
      cases h : w.upper i with
      | none =>
          simpa only [randomUpper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            (C.x_mem_inner j i).2.trans (C.inner_outer_bounds j).2
      | some k =>
          simpa only [randomUpper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
            RandomInitialDualClock.walls_initial] using hInitU ω i k h
    have hDomain (i : ι) (ω : Ω) (t : ℝ≥0) : l ≤ lo j i ω t ∧ hi j i ω t ≤ u := by
      constructor
      · cases h : w.lower i with
        | none => simp only [l,randomLower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [l,randomLower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
              (C.inner_outer_bounds j).1.trans (random_wall_mem_inner F C hy hY₀ j ω t k).1.le
      · cases h : w.upper i with
        | none => simp only [u,randomUpper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
        | some k =>
            simpa only [u,randomUpper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
              (random_wall_mem_inner F C hy hY₀ j ω t k).2.le.trans (C.inner_outer_bounds j).2
    exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u
      (C.outer.lower_lt_upper j).le L hB hσ hρ 2
      (by simpa only [NNReal.coe_ofNat] using hN) (fun i _ => x i)
      (fun _ => stronglyMeasurable_const) (lo j) (hi j)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa)
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i hYa) (scalarInteriorHorizon j)
      (fun i ω t _ => random_lower_lt_upper F w C hy hY₀ j ω t i)
      hInitLo hInitHi (fun i ω t _ => hDomain i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
