module

public import InterlacingDiffusions.Stochastic.CompactReflectedClock
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension

/-! At a genuine regular reflecting wall, the coordinate remains in the
closed chart and contact leaves the clock running. The spatial part of the
clock only uses artificial sides. These clock lemmas complement the
one-sided Neumann jets used for the regular stopped block test. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

/-- A true flag marks a genuine reflecting side for that coordinate and
replaces its distance by a positive constant. -/
def regularWallVectorSensor (physicalLower physicalUpper : ι → Bool) (l u : ℝ) (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i =>
    min (if physicalLower i then 1 else x i - l) (if physicalUpper i then 1 else u - x i)

theorem regularWallVectorSensor_continuous (physicalLower physicalUpper : ι → Bool) (l u : ℝ) :
    Continuous (regularWallVectorSensor physicalLower physicalUpper l u) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  have hL : Continuous (fun x : ι → ℝ => if physicalLower i then 1 else x i - l) := by
    cases physicalLower i
    · exact (continuous_apply i).sub continuous_const
    · exact continuous_const
  have hU : Continuous (fun x : ι → ℝ => if physicalUpper i then 1 else u - x i) := by
    cases physicalUpper i
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const
  exact hL.min hU

theorem regularWallVectorSensor_nonneg_iff {pL pU : ι → Bool} {l u : ℝ} {x : ι → ℝ} :
    0 ≤ regularWallVectorSensor pL pU l u x ↔ ∀ i,
      (pL i = false → l ≤ x i) ∧ (pU i = false → x i ≤ u) := by
  simp only [regularWallVectorSensor,Finset.le_inf'_iff,Finset.mem_univ,true_implies,le_min_iff]
  apply forall_congr'
  intro i
  cases pL i <;> cases pU i <;> simp [sub_nonneg]

theorem regularWallVectorSensor_pos_iff {pL pU : ι → Bool} {l u : ℝ} {x : ι → ℝ} :
    0 < regularWallVectorSensor pL pU l u x ↔ ∀ i,
      (pL i = false → l < x i) ∧ (pU i = false → x i < u) := by
  simp only [regularWallVectorSensor,Finset.lt_inf'_iff,Finset.mem_univ,true_implies,lt_min_iff]
  apply forall_congr'
  intro i
  cases pL i <;> cases pU i <;> simp [sub_pos]

/-- The cutoff at the lower clock, an artificial spatial hit, or the
common deterministic cap. -/
def regularWallCompactClock (physicalLower physicalUpper : ι → Bool)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime
    (fun t v => min (q t v) (regularWallVectorSensor physicalLower physicalUpper l u (X t v))) T ω

/-- If every side is artificial, the compact clock is the existing interior clock. -/
@[simp] theorem regularWallCompactClock_false_false
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) (X : ℝ≥0 → Ω → ι → ℝ) :
    regularWallCompactClock (fun _ => false) (fun _ => false) q T l u X =
      compactReflectedClock q T l u X := rfl

theorem regularWallCompactClock_eq_min (pL pU : ι → Bool)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    regularWallCompactClock pL pU q T l u X ω = min (boundedClosedExitTime q T ω)
      (boundedClosedExitTime (fun t v => regularWallVectorSensor pL pU l u (X t v)) T ω) := by
  simpa only [regularWallCompactClock,min_self] using boundedClosedExitTime_min_sensor_horizon q
    (fun t v => regularWallVectorSensor pL pU l u (X t v)) T T ω

theorem regularWallCompactClock_le_wall (pL pU : ι → Bool)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    regularWallCompactClock pL pU q T l u X ω ≤ boundedClosedExitTime q T ω := by
  rw [regularWallCompactClock_eq_min]
  exact min_le_left _ _

theorem regularWallCompactClock_le_cap (pL pU : ι → Bool)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (ω : Ω) :
    regularWallCompactClock pL pU q T l u X ω ≤ T :=
  (regularWallCompactClock_le_wall pL pU q T l u X ω).trans (boundedClosedExitTime_le q T ω)

theorem regularWallCompactClock_isStoppingTime {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (pL pU : ι → Bool) {q : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {l u : ℝ} {X : ℝ≥0 → Ω → ι → ℝ}
    (hqa : StronglyAdapted ℱ q) (hXa : StronglyAdapted ℱ X)
    (hqc : ∀ ω, Continuous (fun t => q t ω)) (hXc : ∀ ω, Continuous (fun t => X t ω)) :
    IsStoppingTime ℱ (fun ω => (regularWallCompactClock pL pU q T l u X ω : WithTop ℝ≥0)) := by
  let f := fun t ω => min (q t ω) (regularWallVectorSensor pL pU l u (X t ω))
  have ha : StronglyAdapted ℱ f := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqa t).prodMk ((regularWallVectorSensor_continuous pL pU l u).comp_stronglyMeasurable (hXa t)))
  have hc (ω : Ω) : Continuous (fun t => f t ω) :=
    (hqc ω).min ((regularWallVectorSensor_continuous pL pU l u).comp (hXc ω))
  exact boundedClosedExitTime_isStoppingTime_of_continuous ℱ f ha hc T

variable {pL pU : ι → Bool} {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {l u : ℝ}
  {X : ℝ≥0 → Ω → ι → ℝ} {ω : Ω}

/-- All artificial bounds hold through the closed cutoff, including its
terminal point. -/
theorem regularWallCompactClock_within_artificial
    (hqc : Continuous (fun t => q t ω)) (hXc : Continuous (fun t => X t ω))
    (hq₀ : 0 ≤ q 0 ω)
    (hStart : ∀ i, (pL i = false → l ≤ X 0 ω i) ∧ (pU i = false → X 0 ω i ≤ u)) :
    ∀ t ≤ regularWallCompactClock pL pU q T l u X ω, ∀ i,
      (pL i = false → l ≤ X t ω i) ∧ (pU i = false → X t ω i ≤ u) := by
  intro t ht
  have hInit := le_min hq₀ (regularWallVectorSensor_nonneg_iff.mpr hStart)
  have h := closedExit_sensor_nonneg_through
    (fun s v => min (q s v) (regularWallVectorSensor pL pU l u (X s v))) T ω
    (hqc.min ((regularWallVectorSensor_continuous pL pU l u).comp hXc)) hInit t ht
  exact regularWallVectorSensor_nonneg_iff.mp (le_min_iff.mp h).2

/-- The artificial bounds and the actual genuine-wall constraints together
place the state in the closed spatial chart. -/
theorem regularWallCompactClock_within
    (hqc : Continuous (fun t => q t ω)) (hXc : Continuous (fun t => X t ω))
    (hq₀ : 0 ≤ q 0 ω) (hStart : ∀ i, X 0 ω i ∈ Icc l u)
    (hLower : ∀ t ≤ regularWallCompactClock pL pU q T l u X ω, ∀ i, pL i = true → l ≤ X t ω i)
    (hUpper : ∀ t ≤ regularWallCompactClock pL pU q T l u X ω, ∀ i, pU i = true → X t ω i ≤ u) :
    ∀ t ≤ regularWallCompactClock pL pU q T l u X ω, ∀ i, X t ω i ∈ Icc l u := by
  intro t ht i
  have hArt := regularWallCompactClock_within_artificial hqc hXc hq₀
    (fun k => ⟨fun _ => (hStart k).1,fun _ => (hStart k).2⟩) t ht i
  constructor
  · cases h : pL i with
    | false => exact hArt.1 h
    | true => exact hLower t ht i h
  · cases h : pU i with
    | false => exact hArt.2 h
    | true => exact hUpper t ht i h

theorem regularWallCompactClock_strict_before {t : ℝ≥0}
    (ht : t < regularWallCompactClock pL pU q T l u X ω) :
    ∀ i, (pL i = false → l < X t ω i) ∧ (pU i = false → X t ω i < u) :=
  regularWallVectorSensor_pos_iff.mp (lt_min_iff.mp (boundedClosedExitTime_before _ _ _ _ ht)).2

/-- A joint exit strictly before the lower clock has an actual artificial
boundary hit. A genuine contact has no spatial exit condition. -/
theorem regularWallCompactClock_hit_artificial
    (hqc : Continuous (fun t => q t ω)) (hXc : Continuous (fun t => X t ω))
    (hStart : ∀ i, (pL i = false → l ≤ X 0 ω i) ∧ (pU i = false → X 0 ω i ≤ u))
    (h : regularWallCompactClock pL pU q T l u X ω < boundedClosedExitTime q T ω) :
    let t := regularWallCompactClock pL pU q T l u X ω
    ∃ i, (pL i = false ∧ X t ω i = l) ∨ (pU i = false ∧ X t ω i = u) := by
  let t := regularWallCompactClock pL pU q T l u X ω
  have hq := boundedClosedExitTime_before q T ω t h
  have ht : t < T := h.trans_le (boundedClosedExitTime_le q T ω)
  have hTouch := boundedClosedExitTime_touch
    (fun s v => min (q s v) (regularWallVectorSensor pL pU l u (X s v))) T ω
    (hqc.min ((regularWallVectorSensor_continuous pL pU l u).comp hXc)) ht
  have hSpatial : regularWallVectorSensor pL pU l u (X t ω) ≤ 0 :=
    (min_le_iff.mp hTouch).resolve_left (not_le.mpr hq)
  have hq₀ := (boundedClosedExitTime_before q T ω 0 (lt_of_le_of_lt bot_le h)).le
  have hWithin := regularWallCompactClock_within_artificial hqc hXc hq₀ hStart t le_rfl
  obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hSpatial
  rcases min_le_iff.mp hi with hL | hU
  · cases hi : pL i with
    | false =>
        have hX : X t ω i ≤ l := sub_nonpos.mp (by simpa only [hi,Bool.false_eq_true,ite_false] using hL)
        exact ⟨i,Or.inl ⟨hi,le_antisymm hX ((hWithin i).1 hi)⟩⟩
    | true =>
        exact ((not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa only [hi,ite_true] using hL)).elim
  · cases hi : pU i with
    | false =>
        have hX : u ≤ X t ω i := sub_nonpos.mp (by simpa only [hi, Bool.false_eq_true, ite_false] using hU)
        exact ⟨i,Or.inr ⟨hi,le_antisymm ((hWithin i).2 hi) hX⟩⟩
    | true =>
        exact ((not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa only [hi,ite_true] using hU)).elim

/-- While the lower clock is live and all artificial margins have stayed
strictly positive, the clock remains live even at a genuine wall. -/
theorem regularWallCompactClock_lt_of_before_wall_and_artificial_margins {t : ℝ≥0}
    (hqc : Continuous (fun s => q s ω)) (hXc : Continuous (fun s => X s ω))
    (ht : t < boundedClosedExitTime q T ω)
    (hInterior : ∀ s ≤ t, ∀ i,
      (pL i = false → l < X s ω i) ∧ (pU i = false → X s ω i < u)) :
    t < regularWallCompactClock pL pU q T l u X ω := by
  by_contra! h
  have hStart (i : ι) : (pL i = false → l ≤ X 0 ω i) ∧ (pU i = false → X 0 ω i ≤ u) :=
    ⟨fun hi => ((hInterior 0 bot_le i).1 hi).le,fun hi => ((hInterior 0 bot_le i).2 hi).le⟩
  obtain ⟨i,hi⟩ := regularWallCompactClock_hit_artificial hqc hXc hStart (h.trans_lt ht)
  have hStrict := hInterior _ h i
  rcases hi with ⟨hSide,hPos⟩ | ⟨hSide,hPos⟩
  · exact (ne_of_gt (hStrict.1 hSide)) hPos
  · exact (ne_of_lt (hStrict.2 hSide)) hPos

/-- Compare nested regular charts with the same genuine sides, given
path agreement through the earlier cutoff. -/
theorem regularWallCompactClock_mono_of_prefix_agreement
    {r : ℝ≥0 → Ω → ℝ} {U : ℝ≥0} {l' u' : ℝ} {Y : ℝ≥0 → Ω → ι → ℝ}
    (hrc : Continuous (fun t => r t ω)) (hYc : Continuous (fun t => Y t ω))
    (hY₀ : ∀ i, (pL i = false → l' ≤ Y 0 ω i) ∧ (pU i = false → Y 0 ω i ≤ u'))
    (hl : l' ≤ l) (hu : u ≤ u') (hWall : boundedClosedExitTime q T ω ≤ boundedClosedExitTime r U ω)
    (hEq : ∀ t ≤ min (regularWallCompactClock pL pU q T l u X ω)
        (regularWallCompactClock pL pU r U l' u' Y ω), X t ω = Y t ω) :
    regularWallCompactClock pL pU q T l u X ω ≤ regularWallCompactClock pL pU r U l' u' Y ω := by
  by_contra! h
  let s := regularWallCompactClock pL pU r U l' u' Y ω
  have hs : s < boundedClosedExitTime r U ω :=
    h.trans_le ((regularWallCompactClock_le_wall pL pU q T l u X ω).trans hWall)
  obtain ⟨i,hi⟩ := regularWallCompactClock_hit_artificial hrc hYc hY₀ hs
  have hXY := congrFun (hEq s (le_min h.le le_rfl)) i
  have hStrict := regularWallCompactClock_strict_before h i
  rcases hi with ⟨hSide,hHit⟩ | ⟨hSide,hHit⟩
  · linarith only [hXY,hHit,hl,hStrict.1 hSide]
  · linarith only [hXY,hHit,hu,hStrict.2 hSide]

section ReflectedPrefix

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lo hi : ι → Ω → C(ℝ≥0,ℝ)} {r : ι → Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b (lo i) (hi i) (r i))

local notation "path" => fun t ω i => ReflectedPrefixEquation.path (S i) t ω
local notation "clock" => regularWallCompactClock pL pU q T l u path

/-- An actual reflected prefix supplies the bounds at the fixed flagged
walls. The joint clock supplies the complementary artificial bounds. -/
theorem ReflectedPrefixEquation.regularWallCompactClock_within
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω)) (hq₀ : ∀ᵐ ω ∂P, 0 ≤ q 0 ω)
    (hStart : ∀ᵐ ω ∂P, ∀ i, (S i).path 0 ω ∈ Icc l u)
    (hCover : ∀ i, ∀ᵐ ω ∂P, clock ω ≤ r i ω)
    (hLower : ∀ i, pL i = true → ∀ᵐ ω ∂P, ∀ t ≤ r i ω, lo i ω t = l)
    (hUpper : ∀ i, pU i = true → ∀ᵐ ω ∂P, ∀ t ≤ r i ω, hi i ω t = u) :
    ∀ᵐ ω ∂P, ∀ t ≤ clock ω, ∀ i, (S i).path t ω ∈ Icc l u := by
  have hL (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ clock ω, pL i = true → l ≤ (S i).path t ω := by
    by_cases h : pL i = true
    · filter_upwards [(S i).lower_bound,hCover i,hLower i h] with ω hBound hCut hWall t ht _
      exact (hWall t (ht.trans hCut)).symm.trans_le (hBound t (ht.trans hCut))
    · exact Eventually.of_forall fun _ _ _ ht => (h ht).elim
  have hU (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ clock ω, pU i = true → (S i).path t ω ≤ u := by
    by_cases h : pU i = true
    · filter_upwards [(S i).upper_bound,hCover i,hUpper i h] with ω hBound hCut hWall t ht _
      exact (hBound t (ht.trans hCut)).trans_eq (hWall t (ht.trans hCut))
    · exact Eventually.of_forall fun _ _ _ ht => (h ht).elim
  filter_upwards [hqc,hq₀,hStart,ae_all_iff.mpr fun i => (S i).continuous_path,
    ae_all_iff.mpr hL,ae_all_iff.mpr hU] with ω hq h0 hInit hX hl hu
  exact InterlacingDiffusions.Stochastic.regularWallCompactClock_within hq (continuous_pi hX) h0 hInit
    (fun t ht i => hl i t ht) (fun t ht i => hu i t ht)

end ReflectedPrefix

end InterlacingDiffusions.Stochastic
