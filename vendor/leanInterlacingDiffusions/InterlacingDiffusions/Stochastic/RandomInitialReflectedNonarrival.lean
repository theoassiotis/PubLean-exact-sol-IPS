module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedLifetime
public import InterlacingDiffusions.Stochastic.FellerReflectedCutoffMean

/-! The physical Feller barriers exclude premature exit of a reflected X
coordinate at any exterior inaccessible endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ (j : ℕ) (i : Fin (n+1)),
    RandomInitialInteriorPrefix P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
      (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
      (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → I)
  (outer : ScalarInteriorExhaustion I c₀)

variable (inner : ScalarInteriorExhaustion I c₀)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "σ" => (fun r => Real.sqrt (2*a r))
local notation "lo" => lower F w outer
local notation "hi" => upper F w outer

variable (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun r => Real.sqrt (2*a r)) b
  (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
  (lower F w outer j) (upper F w outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "raw" => rawX F w x outer S
local notation "κ" => clock F w x outer inner S
local notation "qs" => sensor F w x outer inner S
local notation "qY" => (fun j => RandomInitialDualClock.stageSensor F j)
local notation "τY" => (fun j => RandomInitialDualClock.stageClock F j)

variable (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

private theorem exists_barrier_clearance (R : ScalarDiffusionRegularOn a b I) (j : ℕ) (side : Bool) :
    ∃ p q : ℝ, p ∈ I ∧ q ∈ I ∧ p < q ∧
      (if side then q < inner.lower j else inner.upper j < p) := by
  have hSeg := ((inner.lower_initial j).trans (inner.upper_initial j)).le
  cases side
  · have hy := inner.inside j (show inner.upper j ∈ Icc (inner.lower j) (inner.upper j) from ⟨hSeg,le_rfl⟩)
    obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hy
    refine ⟨(2*inner.upper j+u)/3,(inner.upper j+2*u)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,?_⟩
    change inner.upper j < (2*inner.upper j+u)/3
    linarith
  · have hx := inner.inside j (show inner.lower j ∈ Icc (inner.lower j) (inner.upper j) from ⟨le_rfl,hSeg⟩)
    obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hx
    refine ⟨(2*l+inner.lower j)/3,(l+2*inner.lower j)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,?_⟩
    change (l+2*inner.lower j)/3 < inner.lower j
    linarith

include hy hY₀ hXIn hPad hYIn in
/-- The actual joint lifetime agrees almost surely with the actual
autonomous dual collision/lifetime clock. The tested inaccessible sides
are exactly those allowed to lack a moving wall. -/
theorem lifetime_eq_dual_stages_of_feller (R : ScalarDiffusionRegularOn a b I)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hLower : (∀ i, ∃ l, w.lower i = some l) ∨ scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : (∀ i, ∃ u, w.upper i = some u) ∨ scalarFellerUpperSigma a b I c k v = ⊤)
    (hRaw : ∀ᵐ ω ∂P, ∀ j k t, t ≤ RandomInitialDualClock.physicalClock F j ω →
        t ≤ RandomInitialDualClock.physicalClock F k ω →
        RandomInitialDualClock.raw F j t ω = RandomInitialDualClock.raw F k t ω)
    (hWallMono : ∀ᵐ ω ∂P, Monotone (fun j => τY j ω)) :
    lifetime F w x outer inner S =ᵐ[P] (fun ω => ⨆ j, (τY j ω : WithTop ℝ≥0)) := by
  classical
  let Sides := {s : Bool // (if s then scalarFellerLowerSigma a b I c k v
    else scalarFellerUpperSigma a b I c k v) = ⊤}
  let side (i : ι × Sides) : Bool := i.2.val
  let : Fintype Sides := inferInstanceAs (Fintype {s : Bool // (if s then scalarFellerLowerSigma a b I c k v
    else scalarFellerUpperSigma a b I c k v) = ⊤})
  have hSigma (i : ι × Sides) : (if side i then scalarFellerLowerSigma a b I c k v
      else scalarFellerUpperSigma a b I c k v) = ⊤ := i.2.property
  choose p q hp hq hpq hclear using fun j (i : ι × Sides) => exists_barrier_clearance inner R j (side i)
  let Z (j : ℕ) (i : ι × Sides) (n : ℕ) (ω : Ω) :=
    raw n (min (κ n ω) (τY j ω)) ω i.1
  have hZ (j : ℕ) (i : ι × Sides) (n : ℕ) : ∀ᵐ ω ∂P, Z j i n ω ∈ I :=
    Eventually.of_forall fun ω => (outer.inside n) ((S n).domain i.1 ω _)
  have hMean (j : ℕ) (i : ι × Sides) : ∃ C : ℝ, ∀ n,
      Integrable (fun ω => fellerCutoffTest a b c k v (p j i) (q j i) (side i) (Z j i n ω)) P ∧
        (∫ ω, fellerCutoffTest a b c k v (p j i) (q j i) (side i) (Z j i n ω) ∂P) ≤ C := by
    let Q (n : ℕ) (t : ℝ≥0) (ω : Ω) := min (qs n t ω) (qY j t ω)
    let T (n : ℕ) := min (scalarInteriorHorizon n) (scalarInteriorHorizon j)
    have hClock (n : ℕ) (ω : Ω) :
        boundedClosedExitTime (Q n) (T n) ω = min (κ n ω) (τY j ω) := by
      exact boundedClosedExitTime_min_sensor_horizon (qs n) (qY j) _ _ ω
    have hEval (n : ℕ) (ω : Ω) :
        min (T n) (boundedClosedExitTime (Q n) (T n) ω) = min (κ n ω) (τY j ω) :=
      (min_eq_right (boundedClosedExitTime_le (Q n) (T n) ω)).trans (hClock n ω)
    have hQa (n : ℕ) : StronglyAdapted ℱ (Q n) := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((sensor_adapted F w x outer inner S n t).prodMk
          (RandomInitialDualClock.stageSensor_adapted F j t))
    have hQc (n : ℕ) (ω : Ω) : Continuous (fun t => Q n t ω) :=
      (sensor_continuous F w x outer inner S n ω).min
        (RandomInitialDualClock.stageSensor_continuous F j ω)
    have hClear (n : ℕ) : ∀ᵐ ω ∂P, ∀ s ≤ min (T n) (boundedClosedExitTime (Q n) (T n) ω),
        (raw n s ω i.1 = lower F w outer n i.1 ω s ∨
          raw n s ω i.1 = upper F w outer n i.1 ω s) →
        if side i then q j i < raw n s ω i.1 else raw n s ω i.1 < p j i := by
      filter_upwards [hRaw] with ω hRaw s hs h
      rw [hEval] at hs
      have hsκ := hs.trans (min_le_left _ _)
      have hsj := hs.trans (min_le_right _ _)
      have hsn := hsκ.trans (clock_le_wall F w x outer inner S n ω)
      have hContact := contacts_are_dual F w x outer inner S hy hY₀ hXIn hPad n ω s hsκ i.1
      have he : ∃ r, raw n s ω i.1 = RandomInitialDualClock.raw F n s ω r := by
        rcases h with h | h
        · obtain ⟨r,_,hr⟩ := hContact.1 h
          exact ⟨r,hr⟩
        · obtain ⟨r,_,hr⟩ := hContact.2 h
          exact ⟨r,hr⟩
      obtain ⟨r,hr⟩ := he
      have heq : RandomInitialDualClock.raw F n s ω = RandomInitialDualClock.raw F j s ω :=
        hRaw n j s (hsn.trans (RandomInitialDualClock.stageClock_le_physical F n ω))
          (hsj.trans (RandomInitialDualClock.stageClock_le_physical F j ω))
      rw [heq,← RandomInitialDualClock.walls_eq_raw F j ω hsj] at hr
      have hI := wall_mem_inner F inner hYIn hy hY₀ j ω s r
      rw [hr]
      cases hh : side i
      · exact hI.2.trans (by simpa only [hh,Bool.false_eq_true,ite_false] using hclear j i)
      · exact (by simpa only [hh,ite_true] using hclear j i : q j i < inner.lower j).trans hI.1
    have hBound := exists_uniform_fellerCutoffTest_mean
      (fun n => (S n).equation i.1) R hc hk hv (hp j i) (hq j i) (hpq j i) (side i)
      outer.lower outer.upper (fun n => ((outer.lower_initial n).trans (outer.upper_initial n)).le)
      outer.inside (fun n => Eventually.of_forall ((S n).initial i.1))
      Q hQa (fun n => Eventually.of_forall (hQc n)) T T (fun _ => le_rfl)
      (scalarInteriorHorizon j) (fun _ => min_le_right _ _)
      (fun n => Eventually.of_forall fun _ => (min_le_left _ _).trans (min_le_left _ _))
      (fun n => Eventually.of_forall fun ω s _ => (S n).domain i.1 ω s) hClear
    simpa only [hEval,Z,rawX] using hBound
  have hExit (j : ℕ) : ∀ᵐ ω ∂P, (∀ n, κ n ω < τY j ω) →
      ∀ᶠ n in atTop, ∃ i, Z j i n ω = fellerCutoffEnd inner (side i) n := by
    filter_upwards [hWallMono] with ω hMono hEarly
    filter_upwards [eventually_ge_atTop j] with n hnj
    have hExitAt : κ n ω < τY n ω := (hEarly n).trans_le (hMono hnj)
    have hpre : κ n ω < boundedClosedExitTime (qY n) (scalarInteriorHorizon n) ω := by
      exact hExitAt
    obtain ⟨i,hHit⟩ := compactReflectedClock_hit_x
      (RandomInitialDualClock.stageSensor_continuous F n ω) ((S n).continuous ω)
      (fun i => by simpa only [rawX,(S n).initial] using Ioo_subset_Icc_self (hXIn n i)) hpre
    change raw n (κ n ω) ω i = inner.lower n ∨ raw n (κ n ω) ω i = inner.upper n at hHit
    have hMin := min_eq_left (hEarly n).le
    rcases hHit with hl | hu
    · rcases hLower with hMoving | hSigmaL
      · exact ((rawX_strict_lower_of_moving F w x outer inner S hy hY₀ hYIn n ω _ le_rfl i
          (hMoving i)).ne hl.symm).elim
      · exact ⟨⟨i,⟨true,hSigmaL⟩⟩,by simpa only [Z,side,fellerCutoffEnd,ite_true,
          hMin] using hl⟩
    · rcases hUpper with hMoving | hSigmaU
      · exact ((rawX_strict_upper_of_moving F w x outer inner S hy hY₀ hYIn n ω _ le_rfl i
          (hMoving i)).ne hu).elim
      · exact ⟨⟨i,⟨false,hSigmaU⟩⟩,by simpa only [Z,side,fellerCutoffEnd,Bool.false_eq_true,ite_false,
          hMin] using hu⟩
  have hGe := ae_le_iSup_common_cutoff_of_feller inner R hc hk hv side p q hp hq hpq hSigma
    Z hZ hMean κ τY hExit (fun ω => ⨆ j, (τY j ω : WithTop ℝ≥0)) (Eventually.of_forall fun _ => le_rfl)
  exact hGe.mono fun ω h => le_antisymm (lifetime_le_dual_stages F w x outer inner S ω) h

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
