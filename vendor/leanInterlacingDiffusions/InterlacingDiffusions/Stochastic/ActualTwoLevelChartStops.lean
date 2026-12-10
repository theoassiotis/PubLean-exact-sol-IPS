module

public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelPrefixData
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPath
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock

/-! The original compact pair paths give genuine stops in the original
filtration. Their values agree with the capped continuous position exit
on overlap, even when a canonical finite-horizon path is supplied only
as a measurable random element at the terminal horizon. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem min_boundedClosedExit_eq_of_eq_through
    {Ω : Type*} (f g : ℝ≥0 → Ω → ℝ) (T s : ℝ≥0) (ω : Ω)
    (hf : Continuous (fun t => f t ω)) (hg : Continuous (fun t => g t ω))
    (he : ∀ t ≤ min s T, f t ω = g t ω) :
    min s (boundedClosedExitTime f T ω) = min s (boundedClosedExitTime g T ω) := by
  let H := min s T
  have hHT : H ≤ T := min_le_right _ _
  have cap_eq (q : ℝ≥0 → Ω → ℝ) :
      boundedClosedExitTime q H ω = min s (boundedClosedExitTime q T ω) := by
    rw [boundedClosedExitTime_eq_min_of_le q hHT]
    have hq := boundedClosedExitTime_le q T ω
    apply le_antisymm
    · exact le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
    · exact le_min (min_le_right _ _)
        (le_min (min_le_left _ _) ((min_le_right _ _).trans hq))
  rw [← cap_eq f,← cap_eq g]
  apply boundedClosedExitTime_eq_of_prefix f g H ω hf hg
  intro t ht
  rw [he t (ht.trans (boundedClosedExitTime_le f H ω))]

/-- An original sequence of continuous adapted prefix representatives
can be cut by any fixed continuous chart sensor. Each resulting clock
depends only on its actual stage and agrees with any valid continuous
readout on overlap. -/
theorem exists_actualChartStops_of_observationPrefixes
    {Ω E : Type*} [MetricSpace E] {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Z : ℝ≥0 → Ω → E) (raw : ℕ → ℝ≥0 → Ω → E)
    (hRawA : ∀ j, StronglyAdapted ℱ (raw j))
    (hRawC : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω))
    (κ : ℕ → Ω → ℝ≥0)
    (hκ : ∀ j, IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0)))
    (hRawEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω)
    (fallback : E) (sensor : C(E,ℝ)) (T : ℝ≥0) :
    ∃ ρj : ℕ → Ω → ℝ≥0,
      (∀ j, IsStoppingTime ℱ (fun ω => (ρj j ω : WithTop ℝ≥0))) ∧
      (∀ j ω, ρj j ω ≤ κ j ω ∧ ρj j ω ≤ T) ∧
      (∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω) → ∀ j t, t ≤ ρj j ω → 0 ≤ sensor (Z t ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : C(ℝ≥0,E), (∀ t ≤ T, p t = Z t ω) →
        ∀ j, ρj j ω = min (κ j ω) (continuousChartExit sensor T p)) ∧
      (∀ᵐ ω ∂P, 0 < sensor (Z 0 ω) → 0 < T → ∀ j, 0 < κ j ω → 0 < ρj j ω) := by
  choose V hVa hVc hVe using fun j =>
    exists_everywhereContinuous_adapted_version hNull (hRawA j) (hRawC j) fallback
  let q (j : ℕ) (t : ℝ≥0) (ω : Ω) := sensor (V j t ω)
  let ρj (j : ℕ) (ω : Ω) := min (κ j ω) (boundedClosedExitTime (q j) T ω)
  have hqC (j : ℕ) (ω : Ω) : Continuous (fun t => q j t ω) :=
    sensor.continuous.comp (hVc j ω)
  have hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → V j t ω = Z t ω := by
    filter_upwards [hRawEq,ae_all_iff.mpr hVe] with ω hr hv j t ht
    exact (hv j t).trans (hr j t ht)
  refine ⟨ρj,?_ ,fun j ω => ⟨min_le_left _ _,(min_le_right _ _).trans (boundedClosedExitTime_le _ _ _)⟩,?_,?_,?_⟩
  · intro j
    have hStop := boundedClosedExitTime_isStoppingTime_of_continuous ℱ (q j)
      (fun t => sensor.continuous.comp_stronglyMeasurable (hVa j t)) (hqC j) T
    simpa only [ρj,WithTop.coe_min] using (hκ j).min hStop
  · filter_upwards [hEq] with ω he hInit j t ht
    have h0 : 0 ≤ q j 0 ω := by
      change 0 ≤ sensor (V j 0 ω)
      rwa [he j 0 zero_le]
    have hpos := closedExit_sensor_nonneg_through (q j) T ω (hqC j ω) h0 t
      (ht.trans (min_le_right _ _))
    exact (congrArg sensor (he j t (ht.trans (min_le_left _ _)))) ▸ hpos
  · filter_upwards [hEq] with ω he p hp j
    let g (t : ℝ≥0) (_ : Ω) := sensor (p t)
    change min (κ j ω) (boundedClosedExitTime (q j) T ω) =
      min (κ j ω) (boundedClosedExitTime g T ω)
    apply min_boundedClosedExit_eq_of_eq_through (q j) g T (κ j ω) ω (hqC j ω)
      (sensor.continuous.comp p.continuous)
    intro t ht
    exact congrArg sensor ((he j t (ht.trans (min_le_left _ _))).trans
      (hp t (ht.trans (min_le_right _ _))).symm)
  · filter_upwards [hEq] with ω he hInit hT j hj
    have h0 : 0 < q j 0 ω := by
      change 0 < sensor (V j 0 ω)
      rwa [he j 0 zero_le]
    exact lt_min hj (boundedClosedExitTime_pos_of_positive_initial (q j) T ω (hqC j ω) h0 hT)

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ} {τ : Ω → WithTop ℝ≥0}
  (C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)

local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)

/-- Construct original-filtration chart stops at each compact stage.
On any sample with a supplied all-time continuous representative of the
actual observations through the horizon, each stop is exactly the
canonical chart exit capped at the original stage's lifetime clock. -/
theorem TwoLevelInteriorPrefixData.exists_actualChartStops
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) :
    ∃ ρj : ℕ → Ω → ℝ≥0,
      (∀ j, IsStoppingTime ℱ (fun ω => (ρj j ω : WithTop ℝ≥0))) ∧
      (∀ j ω, ρj j ω ≤ C.clock j ω ∧ ρj j ω ≤ T) ∧
      (∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω) → ∀ j t, t ≤ ρj j ω → 0 ≤ sensor (Z t ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : C(ℝ≥0,Pair), (∀ t ≤ T, p t = Z t ω) →
        ∀ j, ρj j ω = min (C.clock j ω) (continuousChartExit sensor T p)) := by
  let raw (j : ℕ) (t : ℝ≥0) (ω : Ω) : Pair :=
    (fun i => (C.upperEquation j i).path t ω, fun i => (C.lowerEquation j i).path t ω)
  have hRawA (j : ℕ) : StronglyAdapted ℱ (raw j) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact ((Measurable.of_eval fun i => ((C.upperEquation j i).adapted t).measurable).prodMk
      (Measurable.of_eval fun i => ((C.lowerEquation j i).adapted t).measurable)).stronglyMeasurable
  have hRawC (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (C.upperEquation j i).continuous_path,
      ae_all_iff.mpr fun i => (C.lowerEquation j i).continuous_path] with ω hx hy
    exact (continuous_pi hx).prodMk (continuous_pi hy)
  have hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ C.clock j ω → raw j t ω = Z t ω := by
    filter_upwards [C.upper_eq,C.lower_eq] with ω hx hy j t ht
    exact Prod.ext (funext fun i => (hx j t ht i).1) (funext fun i => hy j t ht i)
  obtain ⟨ρj,hStop,hCut,hTrace,hRead,_⟩ := exists_actualChartStops_of_observationPrefixes P ℱ
    hNull Z raw hRawA hRawC C.clock C.clock_isStoppingTime hEq (0 : Pair) sensor T
  exact ⟨ρj,hStop,hCut,hTrace,hRead⟩

end InterlacingDiffusions.Stochastic
