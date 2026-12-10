module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Simultaneous physical geometry of the actual two-wall unequal pair
through its strictly surviving interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet)

theorem isLocallyClosed_twoRegularUnequalBlockLiveSet (l u : ℝ) (n : ℕ) :
    IsLocallyClosed (twoRegularUnequalBlockLiveSet l u n) :=
  interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing n)
    isClosed_Icc.isLocallyClosed isOpen_Ioo.isLocallyClosed

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {D : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun v => deriv a v-b v) (D j))
  {x : Fin (n+2) → ℝ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    F (InterlacingWallIndices.unequal (n+1)) x)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "τ" => DualInterlacingClock.lifetime F A.delta
local notation "S" => A.prefixes
local notation "δ" => A.delta
local notation "Z" => (fun (t : ℝ≥0) (ω : Ω) =>
  (path F w δ x S t ω,DualInterlacingClock.path F t ω))

/-- The entire surviving pair path lies on the live carrier, including
all physical and moving contacts. -/
theorem unequalTwoRegular_observation_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Z t ω ∈ twoRegularUnequalBlockLiveSet l u (n+1) := by
  filter_upwards [rawState_eq_state F w δ x S A.patch] with ω hEq t ht
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp ht
  have hX (i : Fin (n+2)) : rawX F w δ x S j t ω i = (Z t ω).1 i :=
    congrFun (hEq j t hj.le) (.inl i)
  have hY (k : Fin (n+1)) : DualInterlacingClock.raw F j t ω k = (Z t ω).2 k :=
    congrFun (hEq j t hj.le) (.inr k)
  have hMem := rawState_mem F w δ x S j ω t hj.le
  have hRank := DualInterlacingClock.walls_strictMono F (A.delta_pos j) (A.gap j) j ω t
  have hRaw := DualInterlacingClock.walls_eq_raw F (δ j) j ω hj.le
  rw [hRaw] at hRank
  refine ⟨InterlacingWallIndices.unequalInterlaces_of_incidence (Z t ω).1 (Z t ω).2 ?_ ?_,
    ?_,fun i => hX i ▸ hMem.1 i,fun k => hY k ▸ (D k).inside j (hMem.2 k)⟩
  · intro i k hk
    have hh := ((S j).bounds i ω t).1
    rw [← hX i,← hY k]
    simpa only [lower,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hRaw,
      rawX,min_eq_left (hj.le.trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω))] using hh
  · intro i k hk
    have hh := ((S j).bounds i ω t).2
    rw [← hX i,← hY k]
    simpa only [upper,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hRaw,
      rawX,min_eq_left (hj.le.trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω))] using hh
  · have he : DualInterlacingClock.raw F j t ω = (Z t ω).2 := funext hY
    exact he ▸ hRank

/-- Both original coordinate levels are continuous throughout the live
interval. -/
theorem unequalTwoRegular_observation_continuous :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun v => Z v ω) t := by
  let q (z : Fin (n+2) ⊕ Fin (n+1) → ℝ) :=
    ((fun i => z (.inl i)),(fun j => z (.inr j)))
  have hq : Continuous q := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  exact (state_continuousAt_before_lifetime F w δ x S A.patch).mono
    fun ω h t ht => hq.continuousAt.comp (h t ht)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
