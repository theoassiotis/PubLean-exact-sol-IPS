module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCompactStages
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCompactAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularWallFixedTimeLaw
public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! The actual compact stages share their paths and individual regulators.
The genuine regular wall stays live. Only an artificial upper-row exit
can shorten the lower-row clock. -/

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

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => lower F w δ C
local notation "hi" => upper F w δ C
local notation "τY" => (fun j => DualInterlacingClock.stageClock F (δ j) j)
local notation "qY" => (fun j => DualInterlacingClock.stageSensor F (δ j) j)
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
  (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
  (lower F w δ C j) (upper F w δ C j) (fun i _ => x i))

include S in
def rawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((S j).equation i).path t ω

local notation "raw" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.rawX F w δ C S)

/-- Genuine reflecting sides are omitted from the upper spatial exit sensor. -/
def sensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (qY j t ω) (regularWallVectorSensor pL pU (C.inner.lower j) (C.inner.upper j) (raw j t ω))

def clock (j : ℕ) : Ω → ℝ≥0 :=
  regularWallCompactClock pL pU (qY j) (scalarInteriorHorizon j) (C.inner.lower j) (C.inner.upper j) (raw j)

local notation "κ" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.clock F w δ C S)
local notation "qX" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.sensor F w δ C S)

theorem clock_le_lower (j : ℕ) (ω : Ω) : κ j ω ≤ τY j ω := by
  exact (regularWallCompactClock_le_wall pL pU (qY j) (scalarInteriorHorizon j)
    (C.inner.lower j) (C.inner.upper j) (raw j) ω).trans_eq
    (DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω).symm

theorem clock_le_horizon (j : ℕ) (ω : Ω) : κ j ω ≤ scalarInteriorHorizon j :=
  (clock_le_lower F w δ C S j ω).trans (DualInterlacingClock.stageClock_le_horizon F (δ j) j ω)

theorem sensor_adapted (j : ℕ) : StronglyAdapted ℱ (qX j) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((DualInterlacingClock.stageSensor_adapted F (δ j) j t).prodMk
      ((regularWallVectorSensor_continuous pL pU _ _).comp_stronglyMeasurable ((S j).adapted t)))

theorem sensor_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => qX j t ω) :=
  (DualInterlacingClock.stageSensor_continuous F (δ j) j ω).min
    ((regularWallVectorSensor_continuous pL pU _ _).comp ((S j).continuous ω))

theorem clock_isStoppingTime (j : ℕ) : IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ (qX j) (sensor_adapted F w δ C S j)
    (sensor_continuous F w δ C S j) (scalarInteriorHorizon j)

theorem Charts.lower_monotone_outward {D : ScalarOneWallExhaustion I isLower wall} {j k : ℕ}
    (hjk : j ≤ k) : D.lower k ≤ D.lower j :=
  (D.chart_mono hjk ⟨le_rfl,(D.lower_lt_upper j).le⟩).1

theorem Charts.upper_monotone_outward {D : ScalarOneWallExhaustion I isLower wall} {j k : ℕ}
    (hjk : j ≤ k) : D.upper j ≤ D.upper k :=
  (D.chart_mono hjk ⟨(D.lower_lt_upper j).le,le_rfl⟩).2

variable (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)

include hδ hGap in
theorem rawX_mem_inner (j : ℕ) (ω : Ω) :
    ∀ t ≤ κ j ω, ∀ i, raw j t ω i ∈ Icc (C.inner.lower j) (C.inner.upper j) := by
  have hτ := DualInterlacingClock.stageClock_pos F (hδ j) (hGap j) j ω
  rw [DualInterlacingClock.stageClock_eq_boundedClosedExitTime] at hτ
  apply regularWallCompactClock_within
    (DualInterlacingClock.stageSensor_continuous F (δ j) j ω) ((S j).continuous ω)
    (boundedClosedExitTime_before _ _ _ 0 hτ).le
    (fun i => by simpa only [rawX,(S j).initial] using C.x_mem_inner j i)
  · intro t ht i hSide
    have h := (S j).domain i ω t
    have hs : isLower = true := (Bool.and_eq_true_iff.mp hSide).1
    simpa only [rawX,ScalarOneWallExhaustion.lower,hs,ite_true] using h.1
  · intro t ht i hSide
    have h := (S j).domain i ω t
    have hs : isLower = false := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hSide).1)
    simpa only [rawX,ScalarOneWallExhaustion.upper,hs,Bool.false_eq_true,ite_false] using h.2

include hδ hGap in
/-- Contact through the closed chart has exactly the two allowed kinds.
The exterior physical push acts at the fixed endpoint and every other
active wall is the actual lower coordinate specified by the rank. -/
theorem contacts_are_ranked_or_physical
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
    (raw j t ω i = lo j i ω t →
      (pL i = true ∧ raw j t ω i = wall) ∨
      ∃ k, w.lower i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) ∧
    (raw j t ω i = hi j i ω t →
      (pU i = true ∧ raw j t ω i = wall) ∨
      ∃ k, w.upper i = some k ∧ raw j t ω i = DualInterlacingClock.raw F j t ω k) := by
  have hY := DualInterlacingClock.walls_eq_raw F (δ j) j ω (ht.trans (clock_le_lower F w δ C S j ω))
  have hX := rawX_mem_inner F w δ C S hδ hGap j ω t ht i
  constructor
  · intro he
    cases h : w.lower i with
    | none =>
        rw [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        by_cases hs : isLower = true
        · exact Or.inl ⟨by simp [physicalLower,hs,h], by simpa [ScalarOneWallExhaustion.lower,hs] using he⟩
        · exact (((C.lower_pad j (Bool.eq_false_of_ne_true hs)).trans_le hX.1).ne he.symm).elim
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he
  · intro he
    cases h : w.upper i with
    | none =>
        rw [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        by_cases hs : isLower = true
        · exact ((hX.2.trans_lt (C.upper_pad j hs)).ne he).elim
        · have hside := Bool.eq_false_of_ne_true hs
          exact Or.inl ⟨by simp [physicalUpper,hside,h], by simpa [ScalarOneWallExhaustion.upper,hside] using he⟩
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply,hY] using he

include hδ hGap in
set_option maxHeartbeats 1800000 in
theorem stages_agree
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
  have hOrdered (j k : ℕ) (hjk : j ≤ k) :
      ∀ᵐ ω ∂P, ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
        raw j t ω i = raw k t ω i ∧
          ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
          ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
    have hEnd := C.outer.physical_wall k
    have hDOM : Icc (C.outer.lower k) (C.outer.upper k) \
        {if isLower then C.outer.lower k else C.outer.upper k} ⊆ I := by
      rw [hEnd]
      exact C.outer.chart_subset k
    obtain ⟨hB,_,hN⟩ := (hEnd.symm ▸ D : ScalarRegularEndpointLimits a b I
      (if isLower then C.outer.lower k else C.outer.upper k)).compact_coefficients
      R isLower (C.outer.lower_lt_upper k) hDOM L hb hρ hnoise
    apply (S j).path_push_agree_on_shared_regular_cutoff (S k) pL pU (qY j) (qY k)
      (DualInterlacingClock.stageSensor_adapted F (δ j) j)
      (DualInterlacingClock.stageSensor_adapted F (δ k) k)
      (DualInterlacingClock.stageSensor_continuous F (δ j) j)
      (DualInterlacingClock.stageSensor_continuous F (δ k) k)
      (C.outer.chart_mono hjk) Subset.rfl hρ 2 L
      (by simpa only [NNReal.coe_ofNat] using hN) hB
    filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hRaw t ht i
    have hs := ht.trans (min_le_left _ _)
    have hj := hs.trans (clock_le_lower F w δ C S j ω)
    have hk := (ht.trans (min_le_right _ _)).trans (clock_le_lower F w δ C S k ω)
    have heq : DualInterlacingClock.walls F (δ j) j t ω = DualInterlacingClock.walls F (δ k) k t ω := by
      rw [DualInterlacingClock.walls_eq_raw F _ _ _ hj,DualInterlacingClock.walls_eq_raw F _ _ _ hk]
      exact (hRaw j t (hj.trans (DualInterlacingClock.stageClock_le_physical F _ _ _))).symm.trans
        (hRaw k t (hk.trans (DualInterlacingClock.stageClock_le_physical F _ _ _)))
    have hInner := rawX_mem_inner F w δ C S hδ hGap j ω t hs i
    have hl : lo k i ω t ≤ lo j i ω t ∧
        (lo j i ω t = lo k i ω t ∨ lo j i ω t < raw j t ω i) := by
      cases h : w.lower i with
      | none =>
          have hCompat : C.outer.lower j = C.outer.lower k ∨ C.outer.lower j < raw j t ω i := by
            by_cases hs : isLower = true
            · exact Or.inl (by simp [ScalarOneWallExhaustion.lower,hs])
            · exact Or.inr ((C.lower_pad j (Bool.eq_false_of_ne_true hs)).trans_le hInner.1)
          simpa only [lower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (Charts.lower_monotone_outward (D := C.outer) hjk) hCompat
      | some a =>
          have hEq := congrFun heq a
          simpa only [lower,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
            And.intro hEq.symm.le (Or.inl hEq : DualInterlacingClock.walls F (δ j) j t ω a =
              DualInterlacingClock.walls F (δ k) k t ω a ∨ _)
    have hu : hi j i ω t ≤ hi k i ω t ∧
        (hi j i ω t = hi k i ω t ∨ raw j t ω i < hi j i ω t) := by
      cases h : w.upper i with
      | none =>
          have hCompat : C.outer.upper j = C.outer.upper k ∨ raw j t ω i < C.outer.upper j := by
            by_cases hs : isLower = true
            · exact Or.inr (hInner.2.trans_lt (C.upper_pad j hs))
            · exact Or.inl (by simp [ScalarOneWallExhaustion.upper,Bool.eq_false_of_ne_true hs])
          simpa only [upper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (Charts.upper_monotone_outward (D := C.outer) hjk) hCompat
      | some a =>
          have hEq := congrFun heq a
          simpa only [upper,InterlacingWallIndices.wall,h,DualInterlacingClock.wallPath_apply] using
            And.intro hEq.le (Or.inl hEq : DualInterlacingClock.walls F (δ j) j t ω a =
              DualInterlacingClock.walls F (δ k) k t ω a ∨ _)
    exact ⟨hl.1,hu.1,hl.2,hu.2,lower_lt_upper F w δ C hδ hGap k ω t i⟩
  have hOrd (j k : ℕ) : ∀ᵐ ω ∂P, j ≤ k → ∀ t ≤ min (κ j ω) (κ k ω), ∀ i,
      raw j t ω i = raw k t ω i ∧
        ((S j).equation i).lowerPush ω t = ((S k).equation i).lowerPush ω t ∧
        ((S j).equation i).upperPush ω t = ((S k).equation i).upperPush ω t := by
    by_cases hjk : j ≤ k
    · exact (hOrdered j k hjk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hjk h).elim
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hOrd j)] with ω h j k t ht i
  rcases le_total j k with hjk | hkj
  · exact h j k hjk t ht i
  · obtain ⟨he,hl,hu⟩ := h k j hkj t (by simpa only [min_comm] using ht) i
    exact ⟨he.symm,hl.symm,hu.symm⟩

include hδ hGap in
theorem clock_ae_monotone (hδm : Antitone δ)
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), raw j t ω = raw k t ω) :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [hAgree,DualInterlacingClock.stageClock_ae_monotone F δ hδ hδm hGap] with ω he hClock j k hjk
  apply regularWallCompactClock_mono_of_prefix_agreement
    (DualInterlacingClock.stageSensor_continuous F (δ k) k ω) ((S k).continuous ω)
    (fun i => by
      have h := C.x_mem_inner k i
      simpa only [rawX,(S k).initial] using And.intro (fun _ : pL i = false => h.1) (fun _ : pU i = false => h.2))
    (Charts.lower_monotone_outward (D := C.inner) hjk) (Charts.upper_monotone_outward (D := C.inner) hjk)
  · simpa only [← DualInterlacingClock.stageClock_eq_boundedClosedExitTime] using hClock hjk
  · exact he j k

/-- The lifetime exhausted by the actual regular joint stages. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (κ j ω : WithTop ℝ≥0)

theorem lifetime_le_dual (ω : Ω) : lifetime F w δ C S ω ≤ DualInterlacingClock.lifetime F δ ω :=
  iSup_le fun j => (WithTop.coe_le_coe.mpr (clock_le_lower F w δ C S j ω)).trans
    (le_iSup (fun k => (τY k ω : WithTop ℝ≥0)) j)

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime F w δ C S) := by
  intro t
  have he : {ω | lifetime F w δ C S ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => clock_isStoppingTime F w δ C S j t

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime F w δ C S ω ↔ ∃ j, t < κ j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
