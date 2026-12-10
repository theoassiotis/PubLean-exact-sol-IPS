module

public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageLifetime

/-! Weak source order on the actual compact stages and throughout
the glued live observation. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ i, ScalarInteriorExhaustion I (y i)}
  (F : ∀ i, ScalarInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) (E i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (δ : ℕ → ℝ) (outer inner : ScalarInteriorExhaustion I (y 0))
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun r => Real.sqrt (2*a r)) b
  (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
  (lower F w δ outer j) (upper F w δ outer j) (fun i _ => (x i).val))

local notation "κ" => clock F w x δ outer inner S
local notation "ζ" => lifetime F w x δ outer inner S
local notation "X" => path F w x δ outer S
local notation "Y" => DualInterlacingClock.path F

local notation "raw" => rawX F w x δ outer S

/-- Before and at the actual common compact cutoff, each genuine
Y wall bounds the corresponding raw X from the promised side. -/
theorem weak_movingWalls_through_clock (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) :
    (∀ i k, w.lower i = some k → DualInterlacingClock.raw F j t ω k ≤ raw j t ω i) ∧
    (∀ i k, w.upper i = some k → raw j t ω i ≤ DualInterlacingClock.raw F j t ω k) := by
  have hY := ht.trans (clock_le_wall F w x δ outer inner S j ω)
  have hT := hY.trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω)
  have hRaw := DualInterlacingClock.walls_eq_raw F (δ j) j ω hY
  constructor
  · intro i k hik
    have hB := ((S j).bounds i ω t).1
    simpa only [rawX,min_eq_left hT,lower,InterlacingWallIndices.wall,hik,
      DualInterlacingClock.wallPath_apply,hRaw] using hB
  · intro i k hik
    have hB := ((S j).bounds i ω t).2
    simpa only [rawX,min_eq_left hT,upper,InterlacingWallIndices.wall,hik,
      DualInterlacingClock.wallPath_apply,hRaw] using hB

/-- Both actual rows stay in the scalar interior through the
compact comparison cutoff, including the last observation. -/
theorem raw_mem_interior_through_clock (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) :
    (∀ i, raw j t ω i ∈ I) ∧ (∀ k, DualInterlacingClock.raw F j t ω k ∈ I) := by
  constructor
  · exact fun i => outer.inside j ((S j).domain i ω t)
  · intro k
    have hY := ht.trans (clock_le_wall F w x δ outer inner S j ω)
    have hC := hY.trans (DualInterlacingClock.stageClock_le_coordinate F (δ j) j ω k)
    exact (E k).inside j (((F k).prefix_data j).prefix_bounds (scalarInteriorHorizon_pos j)
      ((E k).lower_initial j) ((E k).upper_initial j) ω hC)

/-- The Y coordinates stay strictly ordered through the common
stage cutoff by its construction with a positive gap. -/
theorem rawY_strictMono_through_clock
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) :
    StrictMono (DualInterlacingClock.raw F j t ω) := by
  have hY := ht.trans (clock_le_wall F w x δ outer inner S j ω)
  rw [← DualInterlacingClock.walls_eq_raw F (δ j) j ω hY]
  exact DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t

/-- Continuation by the same chart at its cutoff retains the weak
source order, including reflection contacts. -/
theorem raw_monotone_sourceRank_through_clock
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k ≤ u i) →
      (∀ i k, w.upper i = some k → u i ≤ v k) → Monotone (Sum.elim u v ∘ rnk))
    (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) :
    Monotone (Sum.elim (raw j t ω) (DualInterlacingClock.raw F j t ω) ∘ rnk) := by
  obtain ⟨hL,hU⟩ := weak_movingWalls_through_clock F w x δ outer inner S j ω ht
  exact hRank _ _ hL hU

/-- The actual glued coordinates obey the weak source inequalities
simultaneously at all times strictly before their common lifetime. -/
theorem ae_weak_movingWalls_before_lifetime
    (hX : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, raw j t ω i = X t ω i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k) := by
  filter_upwards [hX,DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hx hy t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω t).mp ht
  have hjY := hj.le.trans (clock_le_wall F w x δ outer inner S j ω)
  have hPY := hy j t (hjY.trans (DualInterlacingClock.stageClock_le_physical F _ j ω))
  obtain ⟨hL,hU⟩ := weak_movingWalls_through_clock F w x δ outer inner S j ω hj.le
  constructor
  · intro i k hik
    rw [hPY,← hx j t hj.le i]
    exact hL i k hik
  · intro i k hik
    rw [hPY,← hx j t hj.le i]
    exact hU i k hik

/-- The actual autonomous Y row stays strictly ordered at every
observation strictly before the common X/Y lifetime. -/
theorem ae_Y_strictMono_before_lifetime
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → StrictMono (Y t ω) := by
  filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hy t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω t).mp ht
  have hjY := hj.le.trans (clock_le_wall F w x δ outer inner S j ω)
  rw [hy j t (hjY.trans (DualInterlacingClock.stageClock_le_physical F _ j ω))]
  exact rawY_strictMono_through_clock F w x δ outer inner S hδ hGap j ω hj.le

/-- The weak rank order of the actual glued live paths holds
simultaneously at all pre-lifetime times. -/
theorem ae_monotone_sourceRank_before_lifetime
    (hX : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, raw j t ω i = X t ω i)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k ≤ u i) →
      (∀ i k, w.upper i = some k → u i ≤ v k) → Monotone (Sum.elim u v ∘ rnk)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      Monotone (Sum.elim (X t ω) (Y t ω) ∘ rnk) := by
  filter_upwards [ae_weak_movingWalls_before_lifetime F w x δ outer inner S hX] with ω hω t ht
  exact hRank _ _ (hω t ht).1 (hω t ht).2

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
