module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomEquations

/-! Measurable representatives for the supplied observables. The values of
both literal coordinate rows are preserved on every genuine surviving time
on a single full event. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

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

/-- Adapted representative of the supplied upper row, obtained as the
coordinatewise patch of the supplied actual equations. -/
def upperObservation (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => A.rawX j s v i) t ω

omit [Nonempty ι] in
theorem upperObservation_adapted : StronglyAdapted ℱ A.upperObservation := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ _ fun j s =>
      (continuous_apply i).comp_stronglyMeasurable (A.rawX_adapted j s) : StronglyAdapted ℱ
      (fun s v => A.upperObservation s v i)) t |>.measurable).stronglyMeasurable

/-- The joint observation on the original basis, with the same actual
coordinates strictly before the literal supplied lifetime. -/
def observation (t : ℝ≥0) (ω : Ω) : (ι → ℝ) × (Fin (n+1) → ℝ) :=
  (A.upperObservation t ω,S.lower t ω)

theorem observation_adapted : StronglyAdapted ℱ A.observation := fun t =>
  (A.upperObservation_adapted t).prodMk (S.lower_adapted t)

theorem observation_measurable (t : ℝ≥0) : Measurable (A.observation t) :=
  ((A.observation_adapted t).mono (ℱ.le t)).measurable

include C in
/-- The observation agrees with the literal supplied pair on every live
time simultaneously. -/
theorem observation_eq_supplied_predeath (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      A.observation t ω = S.observation t ω := by
  filter_upwards [A.clock_eventually_covers C hy,
    ae_all_iff.mpr A.rawX_eq_upper_on_lower_prefix] with ω hCov hRaw t ht
  refine Prod.ext (funext fun i => ?_) rfl
  have hEv : ∀ᶠ j : ℕ in atTop, A.rawX j t ω i = S.upper t ω i := by
    filter_upwards [hCov t ht] with j hj
    exact congrFun (hRaw j t (hj.le.trans (A.clock_le_lower C j ω))) i
  change limsup (fun j => A.rawX j t ω i) atTop = S.upper t ω i
  rw [limsup_congr hEv,limsup_const]

/-- The measurable observation in the row order of the block. -/
def state (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (A.observation t ω).1 (A.observation t ω).2

theorem rawState_eq_state (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ A.clock C j ω → A.rawState j t ω = A.state t ω := by
  filter_upwards [A.observation_eq_supplied_predeath C hy,
    ae_all_iff.mpr (A.rawState_eq_supplied C),
    ae_all_iff.mpr (A.clock_lt_lifetime C)] with ω hObs hRaw hLive j t ht
  have heq := hObs t ((WithTop.coe_le_coe.mpr ht).trans_lt (hLive j))
  rw [state,heq,hRaw j t ht]
  rfl

include C in
theorem state_continuousAt_before_lifetime (hy : ∀ ω, StrictMono (y ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      ContinuousAt (fun s => A.state s ω) t := by
  filter_upwards [A.clock_eventually_covers C hy,A.rawState_eq_state C hy,
    ae_all_iff.mpr A.rawX_ae_continuous] with ω hCov hEq hC t ht
  obtain ⟨j,hj⟩ := (hCov t ht).exists
  have hRaw : Continuous (fun s => A.rawState j s ω) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp (hC j)
    | inr i => exact (continuous_apply i).comp (RandomInitialDualClock.raw_continuous F j ω)
  apply hRaw.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with s hs
  exact (hEq j s hs.le).symm

/-- The alive-or-zero test on the supplied measurable observation. -/
def killedTest (Q : ℝ≥0 → (ι ⊕ Fin (n+1) → ℝ) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) < S.lifetime ω then Q t (A.state t ω) else 0

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
