module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageContact
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageLifetime
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! Strict moving-wall ordering for the actual glued live observations
at a positive deterministic time. -/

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

/-- Every genuine wall incidence holds strictly at each fixed positive
deterministic time on the actual live interlacing event. -/
theorem ae_strict_movingWalls_before_lifetime
    (R : ScalarDiffusionRegularOn a b I)
    (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
    (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t)
    (hX : ∀ᵐ ω ∂P, ∀ j, t ≤ κ j ω → ∀ i, rawX F w x δ outer S j t ω i = X t ω i) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i k, w.lower i = some k → Y t ω k < X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i < Y t ω k) := by
  have hstage (j : ℕ) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → DualInterlacingClock.raw F j t ω k < rawX F w x δ outer S j t ω i) ∧
      (∀ i k, w.upper i = some k → rawX F w x δ outer S j t ω i < DualInterlacingClock.raw F j t ω k) :=
    ae_strict_movingWalls_of_regular F w δ outer inner R hPad hYIn hδ hGap hInd j (S j) (κ j)
      (Eventually.of_forall (clock_le_wall F w x δ outer inner S j)) ht
  filter_upwards [ae_all_iff.mpr hstage,hX,DualInterlacingClock.path_eq_raw_on_common_prefix F]
    with ω hs hx hy htω
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω t).mp htω
  have hjY := hj.le.trans (clock_le_wall F w x δ outer inner S j ω)
  have hPY := hy j t (hjY.trans (DualInterlacingClock.stageClock_le_physical F _ j ω))
  rcases hs j hj.le with ⟨hL,hU⟩
  constructor
  · intro i k hik
    rw [hPY,← hx j hj.le i]
    exact hL i k hik
  · intro i k hik
    rw [hPY,← hx j hj.le i]
    exact hU i k hik

/-- Read the strict rank on the actual live event using either literal
source convention. The incidence implication is supplied by the matching
equal-size or unequal-size source rank declaration. -/
theorem ae_strict_sourceRank_before_lifetime
    (R : ScalarDiffusionRegularOn a b I)
    (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
    (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t)
    (hX : ∀ᵐ ω ∂P, ∀ j, t ≤ κ j ω → ∀ i, rawX F w x δ outer S j t ω i = X t ω i)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk)) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ζ ω → StrictMono (Sum.elim (X t ω) (Y t ω) ∘ rnk) := by
  filter_upwards [ae_strict_movingWalls_before_lifetime F w x δ outer inner S
    R hPad hYIn hδ hGap hInd ht hX] with ω hω hLive
  exact hRank _ _ (hω hLive).1 (hω hLive).2

/-- The glued live coordinate observation is continuous at every
pre-lifetime time and lies in the physical scalar interior. -/
theorem ae_live_pair_continuousAt_and_interior
    (hX : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, rawX F w x δ outer S j t ω i = X t ω i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ContinuousAt (fun s => (X s ω,Y s ω)) t ∧
      (∀ i, X t ω i ∈ I) ∧ (∀ k, Y t ω k ∈ I) := by
  filter_upwards [hX,DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hx hy t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x δ outer inner S ω t).mp ht
  have hc := ((S j).continuous ω).prodMk (DualInterlacingClock.raw_continuous F j ω)
  have he : (fun s => (X s ω,Y s ω)) =ᶠ[𝓝 t]
      (fun s => (rawX F w x δ outer S j s ω,DualInterlacingClock.raw F j s ω)) := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    have hs' : s ≤ κ j ω := le_of_lt hs
    have hsY := hs'.trans (clock_le_wall F w x δ outer inner S j ω)
    exact Prod.ext (funext fun i => (hx j s hs' i).symm)
      (hy j s (hsY.trans (DualInterlacingClock.stageClock_le_physical F _ j ω)))
  refine ⟨hc.continuousAt.congr he.symm,?_,?_⟩
  · intro i
    rw [← hx j t hj.le i]
    exact outer.inside j ((S j).domain i ω t)
  · intro k
    have hYc := ((hj.le.trans (clock_le_wall F w x δ outer inner S j ω)).trans
      (DualInterlacingClock.stageClock_le_physical F _ j ω))
    rw [hy j t hYc]
    exact (E k).inside j (((F k).prefix_data j).prefix_bounds (scalarInteriorHorizon_pos j)
      ((E k).lower_initial j) ((E k).upper_initial j) ω
      (hYc.trans (DualInterlacingClock.physicalClock_le F j ω k)))

/-- A live weakly interlacing start, including reflection contact, has
strictly positive lifetime when its initial coordinates lie inside the
first compact comparison chart and the Y gaps are strictly positive. -/
theorem lifetime_pos_of_interior_start
    (hδ : 0 < δ 0) (hGap : ∀ j : Fin n, 2*δ 0 ≤ y j.succ-y j.castSucc)
    (hInit : ∀ i, (x i).val ∈ Ioo (inner.lower 0) (inner.upper 0)) (ω : Ω) :
    (0 : WithTop ℝ≥0) < ζ ω := by
  apply (lt_lifetime_iff F w x δ outer inner S ω 0).mpr
  refine ⟨0,?_⟩
  unfold clock
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _
    (sensor_continuous F w x δ outer inner S 0 ω) _ (scalarInteriorHorizon_pos 0)
  unfold sensor
  apply lt_min
  · have h := DualInterlacingClock.stageClock_pos F hδ hGap 0 ω
    rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime] at h
    exact boundedClosedExitTime_before _ _ _ 0 h
  · apply compactVectorSensor_pos_iff.mpr
    intro i
    change ((S 0).equation i).path 0 ω ∈ _
    rw [(S 0).initial]
    exact hInit i

/-- The measure of a positive-time actual killed rank observation
is concentrated on the strict interior terminal chamber. -/
theorem killed_rankObservation_apply_strictInterior_compl
    (R : ScalarDiffusionRegularOn a b I)
    (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
    (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
    (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (hX : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i, rawX F w x δ outer S j t ω i = X t ω i)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (u : ι → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    (Measure.map (fun ω => Sum.elim (X t ω) (Y t ω) ∘ rnk)
      (P.restrict {ω | (t : WithTop ℝ≥0) < ζ ω})) ((interiorStrictChamber I m)ᶜ) = 0 := by
  let Z (ω : Ω) := Sum.elim (X t ω) (Y t ω) ∘ rnk
  have hZ : Measurable Z := by
    apply Measurable.of_eval
    intro i
    rcases h : rnk i with k | k
    · simpa only [Z,Function.comp_def,h,Sum.elim_inl] using (measurable_pi_apply k).comp
        (((path_adapted F w x δ outer S t).mono (ℱ.le t)).measurable)
    · simpa only [Z,Function.comp_def,h,Sum.elim_inr] using (measurable_pi_apply k).comp
        (((DualInterlacingClock.path_adapted F t).mono (ℱ.le t)).measurable)
  have hS := (isOpen_interiorStrictChamber R.isOpen m).measurableSet.compl
  have hStrict := ae_strict_sourceRank_before_lifetime F w x δ outer inner S R hPad hYIn hδ hGap
    hInd ht (hX.mono fun _ h j hs => h j t hs) rnk hRank
  have hInterior := ae_live_pair_continuousAt_and_interior F w x δ outer inner S hX
  change (Measure.map Z (P.restrict _)) _ = 0
  rw [Measure.map_apply hZ hS,Measure.restrict_apply (hZ hS)]
  apply measure_mono_null_ae (s := _) (t := (∅ : Set Ω)) _ (measure_empty)
  filter_upwards [hStrict,hInterior] with ω hSt hI hω
  obtain ⟨hout,hlive⟩ := hω
  obtain ⟨_,hx,hy⟩ := hI t hlive
  exfalso
  apply hout
  refine ⟨hSt hlive,fun i => ?_⟩
  rcases h : rnk i with k | k
  · simpa only [Z,Function.comp_def,h,Sum.elim_inl] using hx k
  · simpa only [Z,Function.comp_def,h,Sum.elim_inr] using hy k

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
