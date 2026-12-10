module

public import InterlacingDiffusions.Stochastic.DualInterlacingStageGeometry
public import InterlacingDiffusions.Stochastic.CompactReflectedStageConsistency

/-! Actual compact X stages driven by the autonomous Y stages. An
unspecified wall uses the padded artificial endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Which genuine Y coordinate is the lower or upper wall of each X slot.
A missing index marks a physical exterior side of the interlacing array. -/
structure InterlacingWallIndices (ι κ : Type*) [LT κ] where
  lower : ι → Option κ
  upper : ι → Option κ
  ordered : ∀ i j k, lower i = some j → upper i = some k → j < k

namespace InterlacingWallIndices

variable {ι κ Ω : Type*} [LT κ]

/-- The indicated genuine wall or, on an exterior side, the artificial
constant at the chart boundary. -/
def wall (Y : κ → Ω → C(ℝ≥0,ℝ)) (a : ℝ) (index : ι → Option κ) (i : ι) (ω : Ω) :
    C(ℝ≥0,ℝ) :=
  match index i with
  | none => ContinuousMap.const _ a
  | some j => Y j ω

lemma wall_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (Y : κ → Ω → C(ℝ≥0,ℝ)) (a : ℝ) (index : ι → Option κ) (i : ι)
    (hYa : ∀ j, Adapted ℱ (fun t ω => Y j ω t)) :
    Adapted ℱ (fun t ω => wall Y a index i ω t) := by
  cases h : index i with
  | none =>
      intro t
      simpa only [wall,h,ContinuousMap.const_apply] using
        (measurable_const : Measurable[ℱ t] (fun _ : Ω => a))
  | some j => simpa only [wall,h] using hYa j

end InterlacingWallIndices

namespace TwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (δ : ℕ → ℝ) (outer : ScalarInteriorExhaustion I (y 0))

/-- Actual lower and upper paths used for each deterministic compact stage. -/
def lower (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) (outer.lower j) w.lower

def upper (j : ℕ) : ι → Ω → C(ℝ≥0,ℝ) :=
  InterlacingWallIndices.wall (DualInterlacingClock.wallPath F (δ j) j) (outer.upper j) w.upper

set_option quotPrecheck false
local notation "stageLower" => lower F w δ outer
local notation "stageUpper" => upper F w δ outer
local notation "Ywalls" => DualInterlacingClock.walls F
local notation "σ" => (fun r => Real.sqrt (2*a r))

variable (inner : ScalarInteriorExhaustion I (y 0))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))

include hYIn in
private theorem wall_mem_inner (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    Ywalls (δ j) j t ω i ∈ Ioo (inner.lower j) (inner.upper j) := by
  exact hYIn j i (DualInterlacingClock.walls_bounds F (δ j) j ω t i)

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)

include hPad hYIn hδ hGap in
theorem lower_lt_upper (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : ι) :
    stageLower j i ω t < stageUpper j i ω t := by
  have hInner (k : Fin (n+1)) := wall_mem_inner F δ inner hYIn j ω t k
  have hOut : outer.lower j < outer.upper j :=
    (outer.lower_initial j).trans (outer.upper_initial j)
  cases hl : w.lower i <;> cases hu : w.upper i
  · simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply] using hOut
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using (hPad j).1.trans (hInner k).1
  · rename_i k
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,ContinuousMap.const_apply,
      DualInterlacingClock.wallPath_apply] using (hInner k).2.trans (hPad j).2
  · rename_i k k'
    simpa only [lower,upper,InterlacingWallIndices.wall,hl,hu,DualInterlacingClock.wallPath_apply]
      using DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t (w.ordered i k k' hl hu)

include hPad hYIn hXIn hδ hGap in
/-- Construct actual reflected equations for all charts, driven by the
original X Brownian coordinates and the true Y walls through each stage. -/
theorem exists_prefixes
    (R : ScalarDiffusionRegularOn a b I)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (σ s-σ r)^2 ≤ (K : ℝ)*ρ |s-r|)
    (XB : ι → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ (x i).val)
    (hInitU : ∀ i j, w.upper i = some j → (x i).val ≤ y j) :
    Nonempty (∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b
        (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
        (stageLower j) (stageUpper j) (fun i _ => (x i).val)) := by
  have hS (j : ℕ) := outer.inside j
  have hsep (j : ℕ) : outer.lower j ≤ outer.upper j :=
    ((outer.lower_initial j).trans (outer.upper_initial j)).le
  have hYa (j : ℕ) (i : Fin (n+1)) :
      Adapted ℱ (fun t ω => DualInterlacingClock.wallPath F (δ j) j i ω t) :=
    fun t => (DualInterlacingClock.wallPath_adapted F (δ j) j i t).measurable
  have hL (j : ℕ) (i : ι) (ω : Ω) : stageLower j i ω 0 ≤ (x i).val := by
    cases h : w.lower i with
    | none =>
        simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hPad j).1.trans (hXIn j i).1).le
    | some k =>
        simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
          DualInterlacingClock.walls_initial] using hInitL i k h
  have hU (j : ℕ) (i : ι) (ω : Ω) : (x i).val ≤ stageUpper j i ω 0 := by
    cases h : w.upper i with
    | none =>
        simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
          ((hXIn j i).2.trans (hPad j).2).le
    | some k =>
        simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,
          DualInterlacingClock.walls_initial] using hInitU i k h
  have hD (j : ℕ) (i : ι) (ω : Ω) (t : ℝ≥0) :
      outer.lower j ≤ stageLower j i ω t ∧ stageUpper j i ω t ≤ outer.upper j := by
    constructor
    · cases h : w.lower i with
      | none => simp only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
      | some k =>
          simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply]
            using (hPad j).1.le.trans (wall_mem_inner F δ inner hYIn j ω t k).1.le
    · cases h : w.upper i with
      | none => simp only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply,le_refl]
      | some k =>
          simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply]
            using (wall_mem_inner F δ inner hYIn j ω t k).2.le.trans (hPad j).2.le
  have hExists (j : ℕ) := exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull
    b σ (outer.lower j) (outer.upper j) (hsep j) L (hb.mono (hS j))
    ((continuousOn_const.mul R.diffusion.continuousOn).sqrt.mono (hS j))
    hρ K (fun _ ht _ hs => hnoise _ (hS j ht) _ (hS j hs))
    (fun i _ => (x i).val) (fun _ => stronglyMeasurable_const)
    (stageLower j) (stageUpper j)
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i (hYa j))
    (fun i => InterlacingWallIndices.wall_adapted ℱ _ _ _ i (hYa j))
    (scalarInteriorHorizon j) (fun i ω t _ => lower_lt_upper F w δ outer inner hPad hYIn hδ hGap j ω t i)
    (hL j) (hU j) (fun i ω t _ => hD j i ω t)
  exact ⟨fun j => Classical.choice (hExists j)⟩

end TwoLevelCompactStage
end InterlacingDiffusions.Stochastic
