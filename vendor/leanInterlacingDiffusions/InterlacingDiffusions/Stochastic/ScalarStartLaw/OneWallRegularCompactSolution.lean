module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCompactLifetime

/-! The actual regular upper equations and their individual regulators
patch through every closed chart strictly before the limiting death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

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
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ)
  {isLower : Bool} {wall : ℝ} {x : ι → ℝ} (C : Charts isLower wall E x)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ C j) (upper F w δ C j) (fun i _ => x i))

set_option quotPrecheck false
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S
local notation "raw" => rawX F w δ C S
local notation "lo" => lower F w δ C
local notation "hi" => upper F w δ C
local notation "maskL" => physicalLower w isLower
local notation "maskU" => physicalUpper w isLower
local notation "qY" => fun j => DualInterlacingClock.stageSensor F (δ j) j

include S in
/-- The patched actual upper trajectory, defined on the whole sample space. -/
def path (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ywLifetimePatch (fun j s v => raw j s v i) t ω

include S in
def lowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

include S in
def upperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => path F w δ C S
local notation "Lpush" => lowerPush F w δ C S
local notation "Upush" => upperPush F w δ C S

omit [Nonempty ι] in
theorem path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => raw j s v i)
      (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

omit [Nonempty ι] in
theorem path_initial (ω : Ω) : X 0 ω = x :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => raw j s v i) _
    (fun j v => (S j).initial i v) ω

omit [Nonempty ι] in
theorem net_push_adapted : StronglyAdapted ℱ (fun t ω i => Lpush t ω i - Upush t ω i) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (ywLifetimePatchedNet_stronglyAdapted ℱ
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j => ((S j).equation i).regulator_adapted) t).measurable).stronglyMeasurable

theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      raw j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lpush t ω i ∧
        ((S j).equation i).upperPush ω t = Upush t ω i := by
  have hp (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => raw j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hl (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hu (i : ι) := ywLifetimePatchedUpper_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hu i)]
    with ω hpω hlω huω j t ht i
  exact ⟨hpω i j t ht,hlω i j t ht,huω i j t ht⟩

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w δ C S j ω → ∀ i,
    rawX F w δ C S j t ω i = path F w δ C S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w δ C S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w δ C S t ω i)

include hPatch in
theorem path_push_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => X s ω) t ∧ ContinuousAt (fun s => Lpush s ω) t ∧
        ContinuousAt (fun s => Upush s ω) t := by
  have hl (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).lowerPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_lower
  have hu (j : ℕ) : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s => ((S j).equation i).upperPush ω s) :=
    ae_all_iff.mpr fun i => ((S j).equation i).continuous_upper
  filter_upwards [hPatch,ae_all_iff.mpr hl,ae_all_iff.mpr hu] with ω h hlω huω t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω t).mp ht
  have he : ∀ᶠ s in 𝓝 t, s ≤ κ j ω := by
    filter_upwards [Iio_mem_nhds hj] with s hs
    exact hs.le
  refine ⟨((S j).continuous ω).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (hlω j)).continuousAt.congr_of_eventuallyEq ?_,
    (continuous_pi (huω j)).continuousAt.congr_of_eventuallyEq ?_⟩
  · exact he.mono fun s hs => funext fun i => (h j s hs i).1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.1.symm
  · exact he.mono fun s hs => funext fun i => (h j s hs i).2.2.symm

/-- The actual deterministic compact equation restricted to its joint clock,
with both original regulators. -/
def prefixEquation (j : ℕ) (i : ι) :=
  ((S j).equation i).restrictPrefix (κ j) (Eventually.of_forall (clock_le_horizon F w δ C S j))
    (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

variable (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)

include hδ hGap in
/-- On the original regulators of every joint closed prefix, a physical
contact is at the selected fixed wall and every other contact is ranked. -/
theorem prefixEquation_contacts (j : ℕ) (i : ι) :
    (∀ᵐ ω ∂P, ∀ᵐ t ∂((S j).equation i).lowerPush ω |>.measure.restrict (Iic (κ j ω)),
      (maskL i = true ∧ raw j t ω i = wall) ∨
        ∃ k, w.lower i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂((S j).equation i).upperPush ω |>.measure.restrict (Iic (κ j ω)),
      (maskU i = true ∧ raw j t ω i = wall) ∨
        ∃ k, w.upper i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) := by
  let A := prefixEquation F w δ C S j i
  refine ⟨?_,?_⟩
  · filter_upwards [A.lower_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    exact (contacts_are_ranked_or_physical F w δ C S hδ hGap j ω t hs i).1 ht
  · filter_upwards [A.upper_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    exact (contacts_are_ranked_or_physical F w δ C S hδ hGap j ω t hs i).2 ht

include hδ hGap in
/-- The lower-row clock stays a strict condition at deterministic times.
Conditioning on it adds no physical-wall atom to the upper row. -/
theorem fixedTime_rawX_interior_of_bcPlus (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t < κ j ω → ∀ i, raw j t ω i ∈ I := by
  have hEnd := C.inner.physical_wall j
  have hDOM : Icc (C.inner.lower j) (C.inner.upper j) \
      {if isLower then C.inner.lower j else C.inner.upper j} ⊆ I := by
    rw [hEnd]
    exact C.inner.chart_subset j
  have hq₀ : ∀ ω, 0 ≤ qY j 0 ω := by
    intro ω
    have hτ := DualInterlacingClock.stageClock_pos F (hδ j) (hGap j) j ω
    rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime] at hτ
    exact (boundedClosedExitTime_before _ _ _ 0 hτ).le
  have hL (i : ι) (h : maskL i = true) : ∀ᵐ ω ∂P, ∀ s ≤ scalarInteriorHorizon j,
      lo j i ω s = C.inner.lower j := by
    obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp h
    have hr' : w.lower i = none := by cases he : w.lower i <;> simp [he] at hr ⊢
    exact Eventually.of_forall fun ω s _ => by
      simp [lower,InterlacingWallIndices.wall,hr',ScalarOneWallExhaustion.lower,hs]
  have hU (i : ι) (h : maskU i = true) : ∀ᵐ ω ∂P, ∀ s ≤ scalarInteriorHorizon j,
      hi j i ω s = C.inner.upper j := by
    obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp h
    have hs' : isLower = false := Bool.eq_false_of_ne_true (Bool.not_eq.mp hs)
    have hr' : w.upper i = none := by cases he : w.upper i <;> simp [he] at hr ⊢
    exact Eventually.of_forall fun ω s _ => by
      simp [upper,InterlacingWallIndices.wall,hr',ScalarOneWallExhaustion.upper,hs']
  have h := regularWallCompactClock_ae_interior_at_fixedTime_of_bcPlus
    (pL := maskL) (pU := maskU) (q := qY j) (T := scalarInteriorHorizon j)
    ((S j).equation) R isLower (C.inner.lower_lt_upper j) (hEnd.symm ▸ D) hDOM
    (Eventually.of_forall (DualInterlacingClock.stageSensor_continuous F (δ j) j))
    (Eventually.of_forall hq₀) (Eventually.of_forall fun ω i => by rw [(S j).initial i ω]; exact C.x_mem_inner j i)
    (fun _ => Eventually.of_forall (clock_le_horizon F w δ C S j)) hL hU ht
    (Eventually.of_forall fun ω _ i => lower_lt_upper F w δ C hδ hGap j ω t i)
  filter_upwards [h] with ω hω hTime i
  have hI : raw j t ω i ∈ Ioo (C.inner.lower j) (C.inner.upper j) := hω.2 hTime i
  apply C.inner.chart_subset j
  refine ⟨Ioo_subset_Icc_self hI,?_⟩
  by_cases hs : isLower = true
  · exact fun he => hI.1.ne (by simpa only [ScalarOneWallExhaustion.lower,hs,ite_true] using (mem_singleton_iff.mp he).symm)
  · have hs' := Bool.eq_false_of_ne_true hs
    exact fun he => hI.2.ne (by simpa only [ScalarOneWallExhaustion.upper,hs',Bool.false_eq_true,ite_false] using mem_singleton_iff.mp he)

include hPatch hδ hGap in
/-- Strict survivors of the actual glued upper path lie in the physical
interior at every fixed positive observation time. -/
theorem fixedTime_path_interior_of_bcPlus (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → ∀ i, X t ω i ∈ I := by
  filter_upwards [hPatch,ae_all_iff.mpr fun j =>
    fixedTime_rawX_interior_of_bcPlus F w δ C S hδ hGap R D j ht] with ω hp hI hT i
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w δ C S ω t).mp hT
  exact (hp j t hj.le i).1 ▸ hI j hj i

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
