module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualClock
public import InterlacingDiffusions.Stochastic.TwoLevelCompactStages

/-! Actual compact X stages from a strictly ordered random initial Y row.
The time-zero gap scale leaves Y unchanged through the closed joint
cutoff, while the canonical compact coefficient construction gives the
original reflected equations with the original X drivers. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)),
    RandomInitialInteriorPrefix P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
      (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
      (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (outer : ScalarInteriorExhaustion I c)

/-- A genuine lower moving wall, or the constant lower endpoint of a padded chart. -/
def lower (j : ℕ) : ι → Ω → C(ℝ≥0, ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (outer.lower j) w.lower

/-- A genuine upper moving wall, or the constant upper endpoint of a padded chart. -/
def upper (j : ℕ) : ι → Ω → C(ℝ≥0, ℝ) :=
  InterlacingWallIndices.wall (RandomInitialDualClock.wallPath F j) (outer.upper j) w.upper

set_option quotPrecheck false
local notation "lo" => lower F w outer
local notation "hi" => upper F w outer

variable (inner : ScalarInteriorExhaustion I c)
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))

include hYIn hy hY₀ in
theorem wall_mem_inner (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    RandomInitialDualClock.walls F j t ω i ∈ Ioo (inner.lower j) (inner.upper j) :=
  hYIn j (RandomInitialDualClock.walls_bounds F j ω t (hy ω) (hY₀ j ω) i)

include hPad hYIn hy hY₀ in
theorem lower_lt_upper (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) :
    lo j i ω t < hi j i ω t := by
  have hInner (k : Fin (n+1)) := wall_mem_inner F inner hYIn hy hY₀ j ω t k
  have hOut : outer.lower j < outer.upper j :=
    (outer.lower_initial j).trans (outer.upper_initial j)
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply] using hOut
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (hPad j).1.trans (hInner k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      RandomInitialDualClock.wallPath_apply] using (hInner k).2.trans (hPad j).2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,RandomInitialDualClock.wallPath_apply]
      using RandomInitialDualClock.walls_strictMono F j ω t (hy ω) (hY₀ j ω) (w.ordered i k k' hl hu)

include hPad hYIn hXIn hy hY₀ in
/-- From the random autonomous row, construct all canonical moving-wall X
equations on the original basis. This holds for either wall pattern with
the displayed samplewise initial incidence inequalities. -/
theorem exists_prefixes
    (R : ScalarDiffusionRegularOn a b I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hInitL : ∀ ω i j, w.lower i = some j → y ω j ≤ (x i).val)
    (hInitU : ∀ ω i j, w.upper i = some j → (x i).val ≤ y ω j) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
        (fun r => Real.sqrt (2*a r)) b (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
        (lo j) (hi j) (fun i _ => (x i).val)) := by
  have hSep (j : ℕ) : outer.lower j ≤ outer.upper j :=
    ((outer.lower_initial j).trans (outer.upper_initial j)).le
  have hYa (j : ℕ) (i : Fin (n+1)) :
      Adapted ℱ (fun t ω => RandomInitialDualClock.wallPath F j i ω t) :=
    fun t => (RandomInitialDualClock.wallPath_adapted F j i t).measurable
  have hL (j : ℕ) (i : ι) (ω : Ω) : lo j i ω 0 ≤ (x i).val := by
    cases h : w.lower i with
    | none =>
        simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hPad j).1.trans (hXIn j i).1).le
    | some k =>
        simpa only [lower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
          RandomInitialDualClock.walls_initial] using hInitL ω i k h
  have hU (j : ℕ) (i : ι) (ω : Ω) : (x i).val ≤ hi j i ω 0 := by
    cases h : w.upper i with
    | none =>
        simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hXIn j i).2.trans (hPad j).2).le
    | some k =>
        simpa only [upper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,
          RandomInitialDualClock.walls_initial] using hInitU ω i k h
  have hD (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0) :
      outer.lower j ≤ lo j i ω t ∧ hi j i ω t ≤ outer.upper j := by
    constructor
    · cases h : w.lower i with
      | none => simp only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
      | some k =>
          simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,
            RandomInitialDualClock.wallPath_apply]
            using (hPad j).1.le.trans (wall_mem_inner F inner hYIn hy hY₀ j ω t k).1.le
    · cases h : w.upper i with
      | none => simp only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
      | some k =>
          simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,
            RandomInitialDualClock.wallPath_apply]
            using (wall_mem_inner F inner hYIn hy hY₀ j ω t k).2.le.trans (hPad j).2.le
  have hExists (j : ℕ) := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b (fun r => Real.sqrt (2*a r)) (outer.lower j) (outer.upper j) (hSep j) L
    (hb.mono (outer.inside j))
    ((continuousOn_const.mul R.diffusion.continuousOn).sqrt.mono (outer.inside j))
    hρ K (fun _ ht _ hs => hnoise _ (outer.inside j ht) _ (outer.inside j hs))
    (fun i _ => (x i).val) (fun _ => stronglyMeasurable_const)
    (lo j) (hi j)
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i (hYa j))
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i (hYa j))
    (scalarInteriorHorizon j) (fun i ω t _ => lower_lt_upper F w outer inner hPad hYIn hy hY₀ j ω t i)
    (hL j) (hU j) (fun i ω t _ => hD j i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
