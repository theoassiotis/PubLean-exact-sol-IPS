module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointLifetime
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! The individual two-wall regulating pushes are adapted and preserve
their initial values and monotonicity on the entire live prefix. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x)

local notation "L" => lowerPush F w A.delta x A.prefixes
local notation "U" => upperPush F w A.delta x A.prefixes
local notation "τ" => DualInterlacingClock.lifetime F A.delta

/-- Each of the physical or moving pushes is adapted in its own right. -/
theorem StageConstruction.individual_pushes_adapted :
    StronglyAdapted ℱ L ∧ StronglyAdapted ℱ U := by
  have hWall (j : ℕ) (k : Fin (n+1)) :
      Adapted ℱ (fun t ω => DualInterlacingClock.wallPath F (A.delta j) j k ω t) :=
    fun t => (DualInterlacingClock.wallPath_adapted F (A.delta j) j k t).measurable
  have hPush (j : ℕ) (i : ι) :=
    (A.prefixes j).individual_regulators_adapted
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ l w.lower i (hWall j))
      (fun i => InterlacingWallIndices.wall_adapted ℱ _ u w.upper i (hWall j)) i
  have hL : StronglyAdapted ℱ L := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (ywLifetimePatch_stronglyAdapted ℱ _ (fun j => (hPush j i).1) t).measurable).stronglyMeasurable
  refine ⟨hL,?_⟩
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  change Measurable[ℱ t] (fun ω => L t ω i -
    ywLifetimePatch (fun j s α => ((A.prefixes j).equation i).lowerPush α s -
      ((A.prefixes j).equation i).upperPush α s) t ω)
  exact ((measurable_pi_apply i).comp (hL t).measurable).sub
    ((ywLifetimePatch_stronglyAdapted ℱ _ (fun j => ((A.prefixes j).equation i).regulator_adapted))
      t).measurable

/-- The individual regulating pushes start at zero and increase on
the strict live lifetime of the lower pair. -/
theorem StageConstruction.individual_pushes_zero_and_monotone :
    ∀ᵐ ω ∂P, L 0 ω = 0 ∧ U 0 ω = 0 ∧
      ∀ s t : ℝ≥0, s ≤ t → (t : WithTop ℝ≥0) < τ ω →
        ∀ i, L s ω i ≤ L t ω i ∧ U s ω i ≤ U t ω i := by
  filter_upwards [A.patch,ae_all_iff.mpr (fun i => ((A.prefixes 0).equation i).lower_zero),
    ae_all_iff.mpr (fun i => ((A.prefixes 0).equation i).upper_zero)] with ω hP hL hU
  refine ⟨funext fun i => (hP 0 0 bot_le i).2.1.symm.trans (hL i),
    funext fun i => (hP 0 0 bot_le i).2.2.symm.trans (hU i),?_⟩
  intro s t hst hT i
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F A.delta ω t).mp hT
  obtain ⟨_,hLs,hUs⟩ := hP j s (hst.trans hj.le) i
  obtain ⟨_,hLt,hUt⟩ := hP j t hj.le i
  rw [← hLs,← hLt,← hUs,← hUt]
  exact ⟨((A.prefixes j).equation i).lowerPush ω |>.mono hst,
    ((A.prefixes j).equation i).upperPush ω |>.mono hst⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
