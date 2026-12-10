module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStages
public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! The actual X paths and both regulators agree across the common
cutoffs. They patch on the lifetime given by the common cutoff supremum. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace TwoLevelCompactStage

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
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (δ : ℕ → ℝ) (outer : ScalarInteriorExhaustion I (y 0))

variable (inner : ScalarInteriorExhaustion I (y 0))
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => lower F w δ outer
local notation "hi" => upper F w δ outer

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun r => Real.sqrt (2*a r)) b
  (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
  (lower F w δ outer j) (upper F w δ outer j) (fun i _ => (x i).val))

include S in
/-- Raw reflected coordinates at a fixed chart stage. -/
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((S j).equation i).path t ω

local notation "raw" => rawX F w x δ outer S

local notation "qY" => (fun j => DualInterlacingClock.stageSensor F (δ j) j)
local notation "τY" => (fun j => DualInterlacingClock.stageClock F (δ j) j)

/-- The common X/Y raw sensor. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (qY j t ω) (compactVectorSensor (inner.lower j) (inner.upper j) (raw j t ω))

def clock (j : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (sensor F w x δ outer inner S j) (scalarInteriorHorizon j)

local notation "κ" => clock F w x δ outer inner S
local notation "qs" => sensor F w x δ outer inner S

theorem sensor_adapted (j : ℕ) : StronglyAdapted ℱ (qs j) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((DualInterlacingClock.stageSensor_adapted F (δ j) j t).prodMk
      ((compactVectorSensor_continuous _ _).comp_stronglyMeasurable ((S j).adapted t)))

theorem sensor_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => qs j t ω) :=
  (DualInterlacingClock.stageSensor_continuous F (δ j) j ω).min
    ((compactVectorSensor_continuous _ _).comp ((S j).continuous ω))

theorem clock_le_wall (j : ℕ) (ω : Ω) : κ j ω ≤ τY j ω := by
  exact (compactReflectedClock_le_wall _ _ _ _ _ _).trans_eq
    (DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω).symm

variable (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))

include hδ hGap hXIn in
theorem rawX_mem_inner (j : ℕ) (ω : Ω) :
    ∀ t ≤ κ j ω, ∀ i, raw j t ω i ∈ Icc (inner.lower j) (inner.upper j) := by
  have hτ := DualInterlacingClock.stageClock_pos F (hδ j) (hGap j) j ω
  rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime] at hτ
  exact compactReflectedClock_within
    (DualInterlacingClock.stageSensor_continuous F (δ j) j ω) ((S j).continuous ω)
    (boundedClosedExitTime_before _ _ _ 0 hτ).le
    (fun i => by simpa only [rawX,(S j).initial] using Ioo_subset_Icc_self (hXIn j i))

variable (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hδ hGap hXIn hPad hYIn in
theorem stages_agree
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (σ s-σ r)^2 ≤ (K : ℝ)*ρ |s-r|) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  have hOrdered (j k : ℕ) (hjk : j ≤ k) :
      ∀ᵐ ω ∂P, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
    apply (S j).path_push_agree_on_shared_cutoff (S k) (qY j) (qY k)
      (DualInterlacingClock.stageSensor_adapted F (δ j) j)
      (DualInterlacingClock.stageSensor_adapted F (δ k) k)
      (DualInterlacingClock.stageSensor_continuous F (δ j) j)
      (DualInterlacingClock.stageSensor_continuous F (δ k) k)
      (outer.inside j) (outer.inside k) hρ K L hnoise hb
    filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hRaw t ht i
    have h₁ := ht.trans (min_le_left _ _)
    have h₂ := ht.trans (min_le_right _ _)
    have hj := h₁.trans (clock_le_wall F w x δ outer inner S j ω)
    have hk := h₂.trans (clock_le_wall F w x δ outer inner S k ω)
    have heq : DualInterlacingClock.walls F (δ j) j t ω = DualInterlacingClock.walls F (δ k) k t ω := by
      rw [DualInterlacingClock.walls_eq_raw F _ _ _ hj,DualInterlacingClock.walls_eq_raw F _ _ _ hk]
      exact (hRaw j t (hj.trans (DualInterlacingClock.stageClock_le_physical F _ _ _))).symm.trans
        (hRaw k t (hk.trans (DualInterlacingClock.stageClock_le_physical F _ _ _)))
    have hInner := rawX_mem_inner F w x δ outer inner S hδ hGap hXIn j ω t h₁ i
    have hl : lo k i ω t ≤ lo j i ω t ∧
        (lo j i ω t = lo k i ω t ∨ lo j i ω t < raw j t ω i) := by
      cases h : w.lower i with
      | none =>
          simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (outer.lower_antitone hjk) (Or.inr ((hPad j).1.trans_le hInner.1) :
              outer.lower j = outer.lower k ∨ outer.lower j < raw j t ω i)
      | some a =>
          have hEq := congrFun heq a
          simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
            And.intro hEq.symm.le (Or.inl hEq :
              DualInterlacingClock.walls F (δ j) j t ω a = DualInterlacingClock.walls F (δ k) k t ω a ∨ _)
    have hu : hi j i ω t ≤ hi k i ω t ∧
        (hi j i ω t = hi k i ω t ∨ raw j t ω i < hi j i ω t) := by
      cases h : w.upper i with
      | none =>
          simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (outer.upper_monotone hjk) (Or.inr (hInner.2.trans_lt (hPad j).2) :
              outer.upper j = outer.upper k ∨ raw j t ω i < outer.upper j)
      | some a =>
          have hEq := congrFun heq a
          simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
            And.intro hEq.le (Or.inl hEq :
              DualInterlacingClock.walls F (δ j) j t ω a = DualInterlacingClock.walls F (δ k) k t ω a ∨ _)
    exact ⟨hl.1,hu.1,hl.2,hu.2,lower_lt_upper F w δ outer inner hPad hYIn hδ hGap k ω t i⟩
  filter_upwards [ae_all_iff.mpr fun (j : ℕ) => ae_all_iff.mpr fun (k : ℕ) =>
    show ∀ᵐ ω ∂P, ∀ h : j ≤ k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
        raw j t ω i = raw k t ω i ∧
          ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
          ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t from
      by
        by_cases h : j ≤ k
        · exact (hOrdered j k h).mono fun _ he _ => he
        · exact Eventually.of_forall fun _ hn => (h hn).elim] with ω h j k t ht i
  rcases le_total j k with hjk | hkj
  · exact h j k hjk t ht i
  · obtain ⟨he,hl,hu⟩ := h k j hkj t (by simpa only [min_comm] using ht) i
    exact ⟨he.symm,hl.symm,hu.symm⟩


variable (hδm : Antitone δ)

include hδ hGap hXIn hδm in
theorem clock_ae_monotone
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), raw j t ω = raw k t ω) :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [hAgree,DualInterlacingClock.stageClock_ae_monotone F δ hδ hδm hGap]
    with ω hAgreeω hWall j k hjk
  apply compactReflectedClock_mono_of_prefix_agreement
    (DualInterlacingClock.stageSensor_continuous F (δ k) k ω) ((S k).continuous ω)
    (fun i => by simpa only [rawX,(S k).initial] using Ioo_subset_Icc_self (hXIn k i))
    (inner.lower_antitone hjk) (inner.upper_monotone hjk)
  · simpa only [← DualInterlacingClock.stageClock_eq_boundedClosedExitTime] using hWall hjk
  · exact hAgreeω j k

/-- The actual common lifetime, obtained from the compact X/Y prefixes. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (κ j ω : WithTop ℝ≥0)

theorem lifetime_le_dual (ω : Ω) : lifetime F w x δ outer inner S ω ≤ DualInterlacingClock.lifetime F δ ω :=
  iSup_le fun j => (WithTop.coe_le_coe.mpr (clock_le_wall F w x δ outer inner S j ω)).trans
    (le_iSup (fun k => (τY k ω : WithTop ℝ≥0)) j)

theorem lifetime_isStoppingTime :
    IsStoppingTime ℱ (lifetime F w x δ outer inner S) := by
  intro t
  have hset : {ω | lifetime F w x δ outer inner S ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [hset]
  exact MeasurableSet.iInter fun j =>
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ (qs j)
      (sensor_adapted F w x δ outer inner S j) (sensor_continuous F w x δ outer inner S j)
      (scalarInteriorHorizon j) t

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime F w x δ outer inner S ω ↔ ∃ j, t < κ j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

/-- Actual path and actual two regulator patches along all compact stages. -/
def path (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => raw j s v i) t ω

def lowerPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatch (fun j s v => ((S j).equation i).lowerPush v s) t ω

def upperPush (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  ywLifetimePatchedUpper (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j s v => ((S j).equation i).upperPush v s) t ω

local notation "X" => path F w x δ outer S
local notation "Lₚ" => lowerPush F w x δ outer S
local notation "Uₚ" => upperPush F w x δ outer S

theorem path_adapted : StronglyAdapted ℱ X := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i =>
    (ywLifetimePatch_stronglyAdapted ℱ (fun j s v => raw j s v i)
      (fun j => ((S j).equation i).adapted) t).measurable).stronglyMeasurable

theorem path_initial (ω : Ω) : X 0 ω = fun i => (x i).val :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => raw j s v i) _
    (fun j v => (S j).initial i v) ω

theorem patches_agree
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → ∀ i,
      raw j t ω i = X t ω i ∧
        ((S j).equation i).lowerPush ω t = Lₚ t ω i ∧
        ((S j).equation i).upperPush ω t = Uₚ t ω i := by
  have hP (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => raw j s v i) (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).1)
  have hL (i : ι) := ywLifetimePatch_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
  have hU (i : ι) := ywLifetimePatchedUpper_prefix_agreement_of_ae_monotone P κ hMono
    (fun j s v => ((S j).equation i).lowerPush v s) (fun j s v => ((S j).equation i).upperPush v s)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.1)
    (fun j k => hAgree.mono fun _ h t ht => (h j k t ht i).2.2)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hP i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hL i),ae_all_iff.mpr fun i => ae_all_iff.mpr (hU i)]
    with ω hPω hLω hUω j t ht i
  exact ⟨hPω i j t ht,hLω i j t ht,hUω i j t ht⟩


include hδ hGap hXIn hPad in
/-- Inside the smaller chart an active wall is always an actual Y
coordinate, with the original Y driver through this clock. -/
theorem contacts_are_dual (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
    (raw j t ω i = lo j i ω t →
      ∃ k, w.lower i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) ∧
    (raw j t ω i = hi j i ω t →
      ∃ k, w.upper i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) := by
  have hY := DualInterlacingClock.walls_eq_raw F (δ j) j ω
    (ht.trans (clock_le_wall F w x δ outer inner S j ω))
  have hX := rawX_mem_inner F w x δ outer inner S hδ hGap hXIn j ω t ht i
  constructor
  · intro he
    cases h : w.lower i with
    | none =>
        rw [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        exact (((hPad j).1.trans_le hX.1).ne he.symm).elim
    | some k =>
        refine ⟨k,rfl,?_⟩
        simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he
  · intro he
    cases h : w.upper i with
    | none =>
        rw [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        exact ((hX.2.trans_lt (hPad j).2).ne he).elim
    | some k =>
        refine ⟨k,rfl,?_⟩
        simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he

include hYIn in
theorem rawX_strict_lower_of_moving (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι)
    (hIdx : ∃ k, w.lower i = some k) :
    inner.lower j < raw j t ω i := by
  obtain ⟨k,h⟩ := hIdx
  have hX := ((S j).bounds i ω t).1
  have htT := ht.trans (boundedClosedExitTime_le (qs j) _ ω)
  have hwall : DualInterlacingClock.walls F (δ j) j t ω k ≤ raw j t ω i := by
    simpa only [rawX,min_eq_left htT,lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using hX
  exact (hYIn j k (DualInterlacingClock.walls_bounds F (δ j) j ω t k)).1.trans_le hwall

include hYIn in
theorem rawX_strict_upper_of_moving (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι)
    (hIdx : ∃ k, w.upper i = some k) :
    raw j t ω i < inner.upper j := by
  obtain ⟨k,h⟩ := hIdx
  have hX := ((S j).bounds i ω t).2
  have htT := ht.trans (boundedClosedExitTime_le (qs j) _ ω)
  have hwall : raw j t ω i ≤ DualInterlacingClock.walls F (δ j) j t ω k := by
    simpa only [rawX,min_eq_left htT,upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using hX
  exact hwall.trans_lt (hYIn j k (DualInterlacingClock.walls_bounds F (δ j) j ω t k)).2

end TwoLevelCompactStage
end InterlacingDiffusions.Stochastic
