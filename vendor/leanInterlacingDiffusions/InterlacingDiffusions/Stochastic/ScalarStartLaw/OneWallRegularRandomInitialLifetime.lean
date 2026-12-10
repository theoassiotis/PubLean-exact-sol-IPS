module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialStages

/-! Compatibility and physical contact of the actual regular compact
upper paths above a random autonomous lower row. -/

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
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ} {isLower : Bool} {wall : ℝ} {x : ι → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)), RandomInitialInteriorPrefix
    P (YB i) (hYB i) ℱ (hYBa i) (hindY i) (fun r => Real.sqrt (2*a r))
    (fun r => deriv a r-b r) (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (C : CommonLowerCharts n isLower wall E x)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => randomLower F w C
local notation "hi" => randomUpper F w C
local notation "τY" => (fun j => RandomInitialDualClock.stageClock F j)
local notation "qY" => (fun j => RandomInitialDualClock.stageSensor F j)
local notation "pL" => physicalLower w isLower
local notation "pU" => physicalUpper w isLower

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
  (C.outer.lower j) (C.outer.upper j) (scalarInteriorHorizon j)
  (randomLower F w C j) (randomUpper F w C j) (fun i _ => x i))

include S in
def randomRawX (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ := ((S j).equation i).path t ω

local notation "raw" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.randomRawX F w C S)

/-- Genuine reflecting sides are omitted from the upper spatial exit randomSensor. -/
def randomSensor (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (qY j t ω) (regularWallVectorSensor pL pU (C.inner.lower j) (C.inner.upper j) (raw j t ω))

def randomClock (j : ℕ) : Ω → ℝ≥0 :=
  regularWallCompactClock pL pU (qY j) (scalarInteriorHorizon j) (C.inner.lower j) (C.inner.upper j) (raw j)

local notation "κ" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.randomClock F w C S)
local notation "qX" => (_root_.InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.randomSensor F w C S)

theorem randomClock_le_lower (j : ℕ) (ω : Ω) : κ j ω ≤ τY j ω := by
  exact regularWallCompactClock_le_wall pL pU (qY j) (scalarInteriorHorizon j)
    (C.inner.lower j) (C.inner.upper j) (raw j) ω

theorem randomClock_le_horizon (j : ℕ) (ω : Ω) : κ j ω ≤ scalarInteriorHorizon j :=
  (randomClock_le_lower F w C S j ω).trans (RandomInitialDualClock.stageClock_le_horizon F j ω)

theorem randomSensor_adapted (j : ℕ) : StronglyAdapted ℱ (qX j) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((RandomInitialDualClock.stageSensor_adapted F j t).prodMk
      ((regularWallVectorSensor_continuous pL pU _ _).comp_stronglyMeasurable ((S j).adapted t)))

theorem randomSensor_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => qX j t ω) :=
  (RandomInitialDualClock.stageSensor_continuous F j ω).min
    ((regularWallVectorSensor_continuous pL pU _ _).comp ((S j).continuous ω))

theorem randomClock_isStoppingTime (j : ℕ) : IsStoppingTime ℱ (fun ω => (κ j ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ (qX j) (randomSensor_adapted F w C S j)
    (randomSensor_continuous F w C S j) (scalarInteriorHorizon j)

variable (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))

include hy hY₀ in
theorem randomRawX_mem_inner (j : ℕ) (ω : Ω) :
    ∀ t ≤ κ j ω, ∀ i, raw j t ω i ∈ Icc (C.inner.lower j) (C.inner.upper j) := by
  have hτ := RandomInitialDualClock.stageClock_pos F j ω (hy ω) (hY₀ j ω)
  apply regularWallCompactClock_within
    (RandomInitialDualClock.stageSensor_continuous F j ω) ((S j).continuous ω)
    (boundedClosedExitTime_before _ _ _ 0 hτ).le
    (fun i => by simpa only [randomRawX,(S j).initial] using C.x_mem_inner j i)
  · intro t ht i hSide
    have h := (S j).domain i ω t
    have hs : isLower = true := (Bool.and_eq_true_iff.mp hSide).1
    simpa only [randomRawX,ScalarOneWallExhaustion.lower,hs,ite_true] using h.1
  · intro t ht i hSide
    have h := (S j).domain i ω t
    have hs : isLower = false := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp hSide).1)
    simpa only [randomRawX,ScalarOneWallExhaustion.upper,hs,Bool.false_eq_true,ite_false] using h.2

include hy hY₀ in
/-- Contact through the closed chart has exactly the two allowed kinds.
The exterior physical push acts at the fixed endpoint and every other
active wall is the actual lower coordinate specified by the rank. -/
theorem random_contacts_are_ranked_or_physical
    (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
    (raw j t ω i = lo j i ω t →
      (pL i = true ∧ raw j t ω i = wall) ∨
      ∃ k, w.lower i = some k ∧ raw j t ω i = RandomInitialDualClock.raw F j t ω k) ∧
    (raw j t ω i = hi j i ω t →
      (pU i = true ∧ raw j t ω i = wall) ∨
      ∃ k, w.upper i = some k ∧ raw j t ω i = RandomInitialDualClock.raw F j t ω k) := by
  have hY := RandomInitialDualClock.walls_eq_raw F j ω (ht.trans (randomClock_le_lower F w C S j ω))
  have hX := randomRawX_mem_inner F w C S hy hY₀ j ω t ht i
  constructor
  · intro he
    cases h : w.lower i with
    | none =>
        rw [randomLower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        by_cases hs : isLower = true
        · exact Or.inl ⟨by simp [physicalLower,hs,h], by simpa [ScalarOneWallExhaustion.lower,hs] using he⟩
        · exact (((C.lower_pad j (Bool.eq_false_of_ne_true hs)).trans_le hX.1).ne he.symm).elim
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [randomLower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hY] using he
  · intro he
    cases h : w.upper i with
    | none =>
        rw [randomUpper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] at he
        by_cases hs : isLower = true
        · exact ((hX.2.trans_lt (C.upper_pad j hs)).ne he).elim
        · have hside := Bool.eq_false_of_ne_true hs
          exact Or.inl ⟨by simp [physicalUpper,hside,h], by simpa [ScalarOneWallExhaustion.upper,hside] using he⟩
    | some k =>
        refine Or.inr ⟨k,rfl,?_⟩
        simpa only [randomUpper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply,hY] using he

include hy hY₀ in
set_option maxHeartbeats 1800000 in
theorem random_stages_agree
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (hRaw : ∀ᵐ ω ∂P, ∀ j k t, t ≤ RandomInitialDualClock.physicalClock F j ω →
      t ≤ RandomInitialDualClock.physicalClock F k ω →
      RandomInitialDualClock.raw F j t ω = RandomInitialDualClock.raw F k t ω) :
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
      (RandomInitialDualClock.stageSensor_adapted F j)
      (RandomInitialDualClock.stageSensor_adapted F k)
      (RandomInitialDualClock.stageSensor_continuous F j)
      (RandomInitialDualClock.stageSensor_continuous F k)
      (C.outer.chart_mono hjk) Subset.rfl hρ 2 L
      (by simpa only [NNReal.coe_ofNat] using hN) hB
    filter_upwards [hRaw] with ω hRaw t ht i
    have hs := ht.trans (min_le_left _ _)
    have hj := hs.trans (randomClock_le_lower F w C S j ω)
    have hk := (ht.trans (min_le_right _ _)).trans (randomClock_le_lower F w C S k ω)
    have heq : RandomInitialDualClock.walls F j t ω = RandomInitialDualClock.walls F k t ω := by
      rw [RandomInitialDualClock.walls_eq_raw F j ω hj,RandomInitialDualClock.walls_eq_raw F k ω hk]
      exact hRaw j k t (hj.trans (RandomInitialDualClock.stageClock_le_physical F j ω))
        (hk.trans (RandomInitialDualClock.stageClock_le_physical F k ω))
    have hInner := randomRawX_mem_inner F w C S hy hY₀ j ω t hs i
    have hl : lo k i ω t ≤ lo j i ω t ∧
        (lo j i ω t = lo k i ω t ∨ lo j i ω t < raw j t ω i) := by
      cases h : w.lower i with
      | none =>
          have hCompat : C.outer.lower j = C.outer.lower k ∨ C.outer.lower j < raw j t ω i := by
            by_cases hs : isLower = true
            · exact Or.inl (by simp [ScalarOneWallExhaustion.lower,hs])
            · exact Or.inr ((C.lower_pad j (Bool.eq_false_of_ne_true hs)).trans_le hInner.1)
          simpa only [randomLower,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (Charts.lower_monotone_outward (D := C.outer) hjk) hCompat
      | some a =>
          have hEq := congrFun heq a
          simpa only [randomLower,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
            And.intro hEq.symm.le (Or.inl hEq : RandomInitialDualClock.walls F j t ω a =
              RandomInitialDualClock.walls F k t ω a ∨ _)
    have hu : hi j i ω t ≤ hi k i ω t ∧
        (hi j i ω t = hi k i ω t ∨ raw j t ω i < hi j i ω t) := by
      cases h : w.upper i with
      | none =>
          have hCompat : C.outer.upper j = C.outer.upper k ∨ raw j t ω i < C.outer.upper j := by
            by_cases hs : isLower = true
            · exact Or.inr (hInner.2.trans_lt (C.upper_pad j hs))
            · exact Or.inl (by simp [ScalarOneWallExhaustion.upper,Bool.eq_false_of_ne_true hs])
          simpa only [randomUpper,InterlacingWallIndices.wall,h,ContinuousMap.const_apply] using
            And.intro (Charts.upper_monotone_outward (D := C.outer) hjk) hCompat
      | some a =>
          have hEq := congrFun heq a
          simpa only [randomUpper,InterlacingWallIndices.wall,h,RandomInitialDualClock.wallPath_apply] using
            And.intro hEq.le (Or.inl hEq : RandomInitialDualClock.walls F j t ω a =
              RandomInitialDualClock.walls F k t ω a ∨ _)
    exact ⟨hl.1,hu.1,hl.2,hu.2,random_lower_lt_upper F w C hy hY₀ k ω t i⟩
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

theorem randomClock_ae_monotone
    (hWallMono : ∀ᵐ ω ∂P, Monotone (fun j => τY j ω))
    (hAgree : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (κ j ω) (κ k ω), raw j t ω = raw k t ω) :
    ∀ᵐ ω ∂P, Monotone (fun j => κ j ω) := by
  filter_upwards [hAgree,hWallMono] with ω he hClock j k hjk
  apply regularWallCompactClock_mono_of_prefix_agreement
    (RandomInitialDualClock.stageSensor_continuous F k ω) ((S k).continuous ω)
    (fun i => by
      have h := C.x_mem_inner k i
      simpa only [randomRawX,(S k).initial] using And.intro (fun _ : pL i = false => h.1) (fun _ : pU i = false => h.2))
    (Charts.lower_monotone_outward (D := C.inner) hjk) (Charts.upper_monotone_outward (D := C.inner) hjk)
  · exact hClock hjk
  · exact he j k

/-- The lifetime exhausted by the actual regular joint stages. -/
def randomLifetime (ω : Ω) : WithTop ℝ≥0 := ⨆ j, (κ j ω : WithTop ℝ≥0)

theorem randomLifetime_le_dual (ω : Ω) : randomLifetime F w C S ω ≤ (⨆ j, (τY j ω : WithTop ℝ≥0)) :=
  iSup_le fun j => (WithTop.coe_le_coe.mpr (randomClock_le_lower F w C S j ω)).trans
    (le_iSup (fun k => (τY k ω : WithTop ℝ≥0)) j)

theorem randomLifetime_isStoppingTime : IsStoppingTime ℱ (randomLifetime F w C S) := by
  intro t
  have he : {ω | randomLifetime F w C S ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (κ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [randomLifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => randomClock_isStoppingTime F w C S j t

theorem lt_randomLifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < randomLifetime F w C S ω ↔ ∃ j, t < κ j ω := by
  simp only [randomLifetime,lt_iSup_iff,WithTop.coe_lt_coe]

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
