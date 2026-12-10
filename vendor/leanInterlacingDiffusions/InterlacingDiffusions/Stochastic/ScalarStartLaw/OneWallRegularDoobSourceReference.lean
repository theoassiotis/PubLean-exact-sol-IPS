module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTypedYProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! The actual regular reflected reference supplies the strictly killed
transitions, alive continuity, and the simultaneous half-closed path
geometry needed for its Doob laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

section Carrier

variable {I : Set ℝ} {wall : ℝ} {isLower : Bool}

/-- A genuine reflecting endpoint can remain in the live continuous
carrier. The opposite cutoffs give a half-open interval representation. -/
theorem isLocallyClosed_oneWall_physicalSpace
    (W : ScalarOneWallExhaustion I isLower wall)
    (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall) :
    IsLocallyClosed (insert wall I) := by
  cases isLower
  · refine ⟨⋃ j, Ioi (W.cutoff j),Iic wall,isOpen_iUnion (fun _ => isOpen_Ioi),isClosed_Iic,?_⟩
    ext y
    constructor
    · intro hy
      rcases mem_insert_iff.mp hy with rfl | h
      · exact ⟨mem_iUnion.mpr ⟨0,W.wall_gap 0⟩,le_rfl⟩
      · obtain ⟨n,hn⟩ := W.covers y h
        exact ⟨mem_iUnion.mpr ⟨n,hn⟩,(hSide y h).le⟩
    · rintro ⟨h, hw⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact W.chart_subset_state n ⟨hn.le,hw⟩
  · refine ⟨⋃ j, Iio (W.cutoff j),Ici wall,isOpen_iUnion (fun _ => isOpen_Iio),isClosed_Ici,?_⟩
    ext y
    constructor
    · intro hy
      rcases mem_insert_iff.mp hy with rfl | h
      · exact ⟨mem_iUnion.mpr ⟨0,W.wall_gap 0⟩,le_rfl⟩
      · obtain ⟨n,hn⟩ := W.covers y h
        exact ⟨mem_iUnion.mpr ⟨n,hn⟩,(hSide y h).le⟩
    · rintro ⟨h, hw⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact W.chart_subset_state n ⟨hw,hn.le⟩

end Carrier

section SourceStages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  {isLower : Bool} {wall : ℝ} {x : Fin (n+2) → ℝ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    F (InterlacingWallIndices.unequal (n+1)) isLower wall x)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "Stages" => A.prefixes
local notation "τ" => lifetime F w δ C Stages
local notation "Z" => (fun (t : ℝ≥0) (ω : Ω) =>
  (path F w δ C Stages t ω,DualInterlacingClock.path F t ω))

/-- A simultaneous statement on the genuine surviving path, including
physical wall contacts between deterministic observation times. -/
theorem unequalRegular_observation_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ Live := by
  filter_upwards [rawState_eq_state C F w δ Stages A.patch] with ω hEq t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C Stages ω t).mp ht
  have hClock := hj.le.trans (clock_le_lower F w δ C Stages j ω)
  have hX (i : Fin (n+2)) : rawX F w δ C Stages j t ω i = (Z t ω).1 i :=
    congrFun (hEq j t hj.le) (.inl i)
  have hY (k : Fin (n+1)) : DualInterlacingClock.raw F j t ω k = (Z t ω).2 k :=
    congrFun (hEq j t hj.le) (.inr k)
  have hMem := rawState_mem C F w δ Stages A.delta_pos A.gap j ω t hj.le
  have hRank := DualInterlacingClock.walls_strictMono F (A.delta_pos j) (A.gap j) j ω t
  have hRaw := DualInterlacingClock.walls_eq_raw F (δ j) j ω hClock
  rw [hRaw] at hRank
  refine ⟨InterlacingWallIndices.unequalInterlaces_of_incidence (Z t ω).1 (Z t ω).2 ?_ ?_,
    ?_,fun i => hX i ▸ hMem.1 i,fun k => hY k ▸ hMem.2 k⟩
  · intro i k hk
    have hh := ((Stages j).bounds i ω t).1
    rw [← hX i,← hY k]
    simpa only [lower, InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hRaw,
      rawX,min_eq_left (hj.le.trans (clock_le_horizon F w δ C Stages j ω))] using hh
  · intro i k hk
    have hh := ((Stages j).bounds i ω t).2
    rw [← hX i,← hY k]
    simpa only [upper, InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,hRaw,
      rawX,min_eq_left (hj.le.trans (clock_le_horizon F w δ C Stages j ω))] using hh
  · have he : DualInterlacingClock.raw F j t ω = (Z t ω).2 := funext hY
    exact he ▸ hRank

/-- The regular observation reconstructed in physical pair order has
continuous positions throughout its surviving interval. -/
theorem unequalRegular_observation_continuous :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) t := by
  let q (z : Fin (n+2) ⊕ Fin (n+1) → ℝ) :=
    ((fun i => z (.inl i)),(fun j => z (.inr j)))
  have hq : Continuous q := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  exact (state_continuousAt_before_lifetime C F w δ Stages A.patch).mono
    fun ω h t ht => hq.continuousAt.comp (h t ht)

end SourceStages

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
