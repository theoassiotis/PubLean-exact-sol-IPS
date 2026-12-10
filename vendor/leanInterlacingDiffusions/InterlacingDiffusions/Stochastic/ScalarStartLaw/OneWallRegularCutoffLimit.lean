module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageConstruction
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Actual joint observations and strict-lifetime limits of the regular reflecting cutoffs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {Ω ι : Type*} {n : ℕ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)} {x : ι → ℝ} {isLower : Bool} {wall : ℝ}
  (C : Charts isLower wall E x)

variable [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ C j) (upper F w δ C j) (fun i _ => x i))

set_option quotPrecheck false
set_option maxHeartbeats 125000
set_option Elab.async false
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S

local notation "Xp" => path F w δ C S
local notation "Yp" => DualInterlacingClock.path F

/-- Joint compact stage in the row order of the source determinant. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (rawX F w δ C S j t ω) (DualInterlacingClock.raw F j t ω)

/-- Joint physical path before the strict lower killing time. -/
def state (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (Xp t ω) (Yp t ω)

local notation "raw" => rawState C F w δ S
local notation "Z" => state C F w δ S

omit [Nonempty ι] in
theorem rawState_initial (j : ℕ) (ω : Ω) : raw j 0 ω = Sum.elim x y := by
  ext i
  cases i with
  | inl i => exact (S j).initial i ω
  | inr i => exact congrFun (DualInterlacingClock.raw_initial F j ω) i

omit [Nonempty ι] in
theorem state_initial (ω : Ω) : Z 0 ω = Sum.elim x y := by
  unfold state
  rw [path_initial,DualInterlacingClock.path_initial]

omit [Nonempty ι] in
theorem state_adapted : StronglyAdapted ℱ Z := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine (Measurable.of_eval fun i => ?_).stronglyMeasurable
  cases i with
  | inl i => exact ((continuous_apply i).comp_stronglyMeasurable (path_adapted F w δ C S t)).measurable
  | inr i => exact ((continuous_apply i).comp_stronglyMeasurable (DualInterlacingClock.path_adapted F t)).measurable

/-- The stage values at the closed cutoff use the primal half-closed
state space and the dual open state space, including at artificial exits. -/
theorem rawState_mem (hδ : ∀ j, 0 < δ j)
    (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) :
    (∀ i, raw j t ω (.inl i) ∈ insert wall I) ∧ (∀ k, raw j t ω (.inr k) ∈ I) := by
  refine ⟨fun i => C.inner.chart_subset_state j (rawX_mem_inner F w δ C S hδ hGap j ω t ht i),?_⟩
  intro k
  have hs := ht.trans (clock_le_lower F w δ C S j ω)
  have hm := DualInterlacingClock.walls_bounds F (δ j) j ω t k
  rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω hs] at hm
  exact (E k).inside j hm

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w δ C S j ω → ∀ i,
    rawX F w δ C S j t ω i = path F w δ C S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w δ C S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w δ C S t ω i)

set_option maxHeartbeats 650000 in
include hPatch in
theorem rawState_eq_state :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω := by
  have hUpper : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      rawX F w δ C S j t ω = Xp t ω :=
    hPatch.mono fun ω h j t ht => funext fun i => (h j t ht i).1
  have hLower : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      DualInterlacingClock.raw F j t ω = Yp t ω := by
    refine (DualInterlacingClock.path_eq_raw_on_common_prefix F).mono ?_
    intro ω h j t ht
    have hPhys : t ≤ DualInterlacingClock.physicalClock F j ω :=
      (ht.trans (clock_le_lower F w δ C S j ω)).trans
        (DualInterlacingClock.stageClock_le_physical F (δ j) j ω)
    exact (h j t hPhys).symm
  exact (hUpper.and hLower).mono fun ω h j t ht =>
    congrArg₂ (@Sum.elim ι (Fin (n+1)) ℝ) (h.1 j t ht) (h.2 j t ht)

/-- Test readout on the actual stage stopped at the lesser of the
deterministic observation and the joint compact cutoff. -/
def cutoffTest (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ)
    (u : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min u (κ j ω)) (raw j (min u (κ j ω)) ω)

/-- Test readout on the original system with strict survival. -/
def killedTest (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if (u : WithTop ℝ≥0) < τ ω then Q u (Z u ω) else 0

include hPatch in
/-- Surviving cutoff observations eventually equal the original
observation exactly, including when an upper coordinate is at the wall. -/
theorem cutoffTest_eventually_eq_of_live
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω)) :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ) (u : ℝ≥0),
      (u : WithTop ℝ≥0) < τ ω →
      (fun j => cutoffTest C F w δ S Q u j ω) =ᶠ[atTop] fun _ => killedTest C F w δ S Q u ω := by
  filter_upwards [hMono,rawState_eq_state C F w δ S hPatch] with ω hm he Q u hu
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω u).mp hu
  filter_upwards [eventually_ge_atTop j] with k hk
  have hk' : u ≤ κ k ω := hj.le.trans (hm hk)
  simp only [cutoffTest,killedTest,min_eq_left hk',ite_eq_left hu,he k u hk']

include hPatch in
/-- The cutoff tests converge to strict survival readouts whenever the
independently established death trace vanishes. Live convergence uses exact
eventual agreement and requires no limiting continuity assumption. -/
theorem cutoffTest_tendsto_killedTest
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ) (u : ℝ≥0)
    (hDead : ∀ᵐ ω ∂P, ¬ (u : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => cutoffTest C F w δ S Q u j ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun j => cutoffTest C F w δ S Q u j ω) atTop
      (𝓝 (killedTest C F w δ S Q u ω)) := by
  filter_upwards [cutoffTest_eventually_eq_of_live C F w δ S hPatch hMono,hDead] with ω he hd
  by_cases hu : (u : WithTop ℝ≥0) < τ ω
  · exact tendsto_const_nhds.congr' (he Q u hu).symm
  · simpa only [killedTest,ite_eq_right hu] using hd hu

include hPatch in
/-- Pass the original stopped conditional identities to the killed system,
preserving the event on which the earlier filtration is tested. -/
theorem killedTest_setIntegral_increment_zero
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ) (s t : ℝ≥0) (A : Set Ω)
    (htDeath : ∀ᵐ ω ∂P, ¬ (t : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => cutoffTest C F w δ S Q t j ω) atTop (𝓝 0))
    (hsDeath : ∀ᵐ ω ∂P, ¬ (s : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => cutoffTest C F w δ S Q s j ω) atTop (𝓝 0))
    (bound : Ω → ℝ) (hInt : Integrable bound P)
    (hBound : ∀ j, ∀ᵐ ω ∂P,
      ‖cutoffTest C F w δ S Q t j ω-cutoffTest C F w δ S Q s j ω‖ ≤ bound ω)
    (hMean : ∀ j,
      Integrable (fun ω => cutoffTest C F w δ S Q t j ω-cutoffTest C F w δ S Q s j ω) P ∧
      (∫ ω in A, cutoffTest C F w δ S Q t j ω-cutoffTest C F w δ S Q s j ω ∂P) = 0) :
    Integrable (fun ω => killedTest C F w δ S Q t ω-killedTest C F w δ S Q s ω) P ∧
      (∫ ω in A, killedTest C F w δ S Q t ω-killedTest C F w δ S Q s ω ∂P) = 0 :=
  setIntegral_sub_eq_zero_of_dominated_cutoff_increments A (cutoffTest C F w δ S Q t)
    (cutoffTest C F w δ S Q s) (killedTest C F w δ S Q t) (killedTest C F w δ S Q s)
    bound (fun j => (hMean j).1) hInt hBound
    (cutoffTest_tendsto_killedTest C F w δ S hPatch hMono Q t htDeath)
    (cutoffTest_tendsto_killedTest C F w δ S hPatch hMono Q s hsDeath) (fun j => (hMean j).2)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
