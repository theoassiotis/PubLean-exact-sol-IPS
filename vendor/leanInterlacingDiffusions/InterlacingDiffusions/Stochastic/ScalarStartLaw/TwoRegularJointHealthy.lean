module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointLifetime
public import InterlacingDiffusions.Stochastic.MovingWallContactAtomlessness
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! Terminal support for the two-wall regular system. Fixed and moving
contacts have zero probability at each positive surviving observation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

variable {Ω ι : Type*} [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (δ : ℕ → ℝ) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (S : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX (fun z => Real.sqrt (2*a z)) b
    l u (scalarInteriorHorizon j) (lower F w δ j) (upper F w δ j) (fun i _ => x i))

set_option quotPrecheck false
local notation "κ" => (fun j => DualInterlacingClock.stageClock F (δ j) j)
local notation "τ" => DualInterlacingClock.lifetime F δ
local notation "lo" => lower F w δ
local notation "hi" => upper F w δ
local notation "raw" => rawX F w δ x S

def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (raw j t ω) (DualInterlacingClock.raw F j t ω)

def state (t : ℝ≥0) (ω : Ω) : ι ⊕ Fin (n+1) → ℝ :=
  Sum.elim (path F w δ x S t ω) (DualInterlacingClock.path F t ω)

local notation "Z" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.state F w δ x S)
local notation "Zraw" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.rawState F w δ x S)

theorem state_adapted : StronglyAdapted ℱ Z := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl i => exact (measurable_pi_apply i).comp (path_adapted F w δ x S t).measurable
  | inr i => exact (measurable_pi_apply i).comp (DualInterlacingClock.path_adapted F t).measurable

theorem state_initial (ω : Ω) : Z 0 ω = Sum.elim x y := by
  change Sum.elim (path F w δ x S 0 ω) (DualInterlacingClock.path F 0 ω) = Sum.elim x y
  rw [path_initial, DualInterlacingClock.path_initial]

theorem rawState_mem (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) :
    (∀ i : ι, Zraw j t ω (.inl i) ∈ Icc l u) ∧
    ∀ k : Fin (n+1), Zraw j t ω (.inr k) ∈ Icc ((E k).lower j) ((E k).upper j) := by
  refine ⟨fun i => (S j).domain i ω t, fun k => ?_⟩
  have h := DualInterlacingClock.walls_bounds F (δ j) j ω t k
  rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω ht] at h
  exact h

theorem rawState_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => Zraw j t ω) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp ((S j).continuous ω)
  | inr i => exact (continuous_apply i).comp (DualInterlacingClock.raw_continuous F j ω)

variable (hδ : ∀ j, 0 < δ j) (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)

include hδ hGap in
/-- The two physical reflecting walls can be visited at random times,
and both have zero mass on every closed positive deterministic prefix. -/
theorem fixedTime_rawX_interior_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω → ∀ i, raw j t ω i ∈ Ioo l u := by
  have hEach (i : ι) : ∀ᵐ ω ∂P, t ≤ κ j ω → raw j t ω i ∈ Ioo l u := by
    let X := prefixEquation F w δ x S j i
    have hR : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, X.path s ω ∈ Icc l u :=
      Eventually.of_forall fun ω s _ => (S j).domain i ω s
    obtain ⟨hNullL,hNullU⟩ := X.fixedTime_bothPhysicalWalls_null_of_bcPlus R hlu Dₗ Dᵤ hR ht
    have hNoL : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ lo j i ω t = l ∧ lo j i ω t < hi j i ω t ∧
        X.path t ω = l) := ae_iff.mpr (by simpa only [not_not] using hNullL)
    have hNoU : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ hi j i ω t = u ∧ lo j i ω t < hi j i ω t ∧
        X.path t ω = u) := ae_iff.mpr (by simpa only [not_not] using hNullU)
    filter_upwards [hNoL,hNoU,X.lower_bound,X.upper_bound,hR] with ω hl hu hBₗ hBᵤ hRω hT
    have hSep := lower_lt_upper F w δ hlu hδ hGap j ω t i
    have hXi : X.path t ω = raw j t ω i := rfl
    rw [← hXi]
    refine ⟨lt_of_le_of_ne (hRω t hT).1 ?_,lt_of_le_of_ne (hRω t hT).2 ?_⟩
    · intro he
      have hLo : lo j i ω t = l := by
        cases hiₗ : w.lower i with
        | none => simp only [lower, InterlacingWallIndices.wall, hiₗ, ContinuousMap.const_apply]
        | some k =>
            have h := (wall_mem_open F δ j ω t k).1
            have hLo : l < lo j i ω t := by
              simpa only [lower, InterlacingWallIndices.wall, hiₗ, DualInterlacingClock.wallPath_apply] using h
            exact ((hLo.trans_le (hBₗ t hT)).ne he).elim
      exact hl ⟨hT,hLo,hSep,he.symm⟩
    · intro he
      have hHi : hi j i ω t = u := by
        cases hiᵤ : w.upper i with
        | none => simp only [upper, InterlacingWallIndices.wall, hiᵤ, ContinuousMap.const_apply]
        | some k =>
            have h := (wall_mem_open F δ j ω t k).2
            have hHi : hi j i ω t < u := by
              simpa only [upper, InterlacingWallIndices.wall, hiᵤ, DualInterlacingClock.wallPath_apply] using h
            exact (((hBᵤ t hT).trans_lt hHi).ne he).elim
      exact hu ⟨hT,hHi,hSep,he⟩
  filter_upwards [ae_all_iff.mpr hEach] with ω h hT i
  exact h i hT

include hδ hGap in
/-- In the actual two-wall model a moving lower coordinate has no
contact atom with its neighboring reflected upper coordinate. -/
theorem fixedTime_raw_strict_movingWalls_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    (j : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ κ j ω →
      (∀ i k, w.lower i = some k → Zraw j t ω (.inr k) < Zraw j t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → Zraw j t ω (.inl i) < Zraw j t ω (.inr k)) := by
  obtain ⟨G⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  let X (i : ι) := prefixEquation F w δ x S j i
  let Y₀ := DualInterlacingClock.equations F (δ j) j
  have hY₀ (k : Fin (n+1)) (v : Ω) (s : ℝ≥0) (hs : s ≤ κ j v) :
      (Y₀ k).path s v ∈ Ioo l u := by
    have h := wall_mem_open F δ j v s k
    rw [DualInterlacingClock.walls_eq_raw F (δ j) j v hs] at h
    exact h
  let Y (k : Fin (n+1)) : UnreflectedPrefixEquation P (YB k) (hYB k) ℱ (hYBa k) (hindY k)
      (fun z => Real.sqrt (2*a z)) G.dualDrift (κ j) :=
    { Y₀ k with
      drift_prefix := ((Y₀ k).drift_prefix).mono fun v h s hs =>
        (h s hs).trans (G.dual_drift_eq (hY₀ k v s hs)).symm }
  have hY (k : Fin (n+1)) (s : ℝ≥0) (ω : Ω) : (Y k).path s ω = Zraw j s ω (.inr k) := rfl
  have hRange (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (X i).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s _ => (S j).domain i ω s
  have hYR (k : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ s ≤ κ j ω, (Y k).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s hs => Ioo_subset_Icc_self (hY₀ k ω s hs)
  have hAtom (i : ι) (k : Fin (n+1)) :=
    (X i).fixedTime_unreflectedWallContact_null_of_two_bcPlus (Y k) (hInd i k) R hlu Dₗ Dᵤ
      (G.regular.dual.drift.mono (subset_univ _)) (hRange i) (hYR k) ht
  have hSep (ω : Ω) (i : ι) : lo j i ω t < hi j i ω t :=
    lower_lt_upper F w δ hlu hδ hGap j ω t i
  have hLeft (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.lower i = some k → Zraw j t ω (.inr k) < Zraw j t ω (.inl i) := by
    by_cases hiₗ : w.lower i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κ j ω → lo j i ω s = (Y k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        simp only [lower,InterlacingWallIndices.wall,hiₗ,DualInterlacingClock.wallPath_apply,hY]
        exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω hs) k
      have hNo : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ κ j ω ∧ lo j i ω t < hi j i ω t ∧
          (X i).path t ω = (Y k).path t ω) :=
        ae_iff.mpr (by simpa only [not_not] using (hAtom i k).1 hWall)
      filter_upwards [hNo,hWall,(X i).lower_bound] with ω hN hW hB hT _
      change (Y k).path t ω < (X i).path t ω
      have hle := hB t hT
      rw [hW t hT hT] at hle
      exact lt_of_le_of_ne hle (fun h => hN ⟨hT,hT,hSep ω i,h.symm⟩)
    · exact Eventually.of_forall fun _ _ h => (hiₗ h).elim
  have hRight (i : ι) (k : Fin (n+1)) : ∀ᵐ ω ∂P, t ≤ κ j ω →
      w.upper i = some k → Zraw j t ω (.inl i) < Zraw j t ω (.inr k) := by
    by_cases hiᵤ : w.upper i = some k
    · have hWall : ∀ᵐ ω ∂P, ∀ s, s ≤ κ j ω → s ≤ κ j ω → hi j i ω s = (Y k).path s ω := by
        apply Eventually.of_forall
        intro ω s hs _
        simp only [upper,InterlacingWallIndices.wall,hiᵤ,DualInterlacingClock.wallPath_apply,hY]
        exact congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω hs) k
      have hNo : ∀ᵐ ω ∂P, ¬ (t ≤ κ j ω ∧ t ≤ κ j ω ∧ lo j i ω t < hi j i ω t ∧
          (X i).path t ω = (Y k).path t ω) :=
        ae_iff.mpr (by simpa only [not_not] using (hAtom i k).2 hWall)
      filter_upwards [hNo,hWall,(X i).upper_bound] with ω hN hW hB hT _
      change (X i).path t ω < (Y k).path t ω
      have hle := hB t hT
      rw [hW t hT hT] at hle
      exact lt_of_le_of_ne hle (fun h => hN ⟨hT,hT,hSep ω i,h⟩)
    · exact Eventually.of_forall fun _ _ h => (hiᵤ h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hLeft i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hRight i)] with ω hl hu hT
  exact ⟨fun i k => hl i k hT, fun i k => hu i k hT⟩

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ DualInterlacingClock.stageClock F (δ j) j ω → ∀ i,
    rawX F w δ x S j t ω i = path F w δ x S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w δ x S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w δ x S t ω i)

include hPatch in
theorem rawState_eq_state :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → Zraw j t ω = Z t ω := by
  have hUpper : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      rawX F w δ x S j t ω = path F w δ x S t ω :=
    hPatch.mono fun ω h j t ht => funext fun i => (h j t ht i).1
  have hLower : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω →
      DualInterlacingClock.raw F j t ω = DualInterlacingClock.path F t ω := by
    refine (DualInterlacingClock.path_eq_raw_on_common_prefix F).mono ?_
    intro ω h j t ht
    have hPhys : t ≤ DualInterlacingClock.physicalClock F j ω :=
      ht.trans (DualInterlacingClock.stageClock_le_physical F (δ j) j ω)
    exact (h j t hPhys).symm
  exact (hUpper.and hLower).mono fun ω h j t ht =>
    congrArg₂ (@Sum.elim ι (Fin (n+1)) ℝ) (h.1 j t ht) (h.2 j t ht)

include hPatch in
theorem state_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun s => Z s ω) t := by
  filter_upwards [rawState_eq_state F w δ x S hPatch] with ω hEq t ht
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp ht
  apply (rawState_continuous F w δ x S j ω).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with s hs
  exact (hEq j s hs.le).symm

include hPatch hδ hGap in
/-- Positive deterministic observations of the live pair are strictly
interior and have strict ranked incidence. -/
theorem fixedTime_live_state_healthy_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (∀ i, Z t ω i ∈ Ioo l u) ∧ StrictMono (fun k => Z t ω (.inr k)) ∧
      (∀ i k, w.lower i = some k → Z t ω (.inr k) < Z t ω (.inl i)) ∧
      (∀ i k, w.upper i = some k → Z t ω (.inl i) < Z t ω (.inr k)) := by
  filter_upwards [rawState_eq_state F w δ x S hPatch,
    ae_all_iff.mpr fun j => fixedTime_rawX_interior_of_bcPlus F w δ x S hδ hGap R hlu Dₗ Dᵤ j ht,
    ae_all_iff.mpr fun j => fixedTime_raw_strict_movingWalls_of_bcPlus F w δ x S hδ hGap R hlu Dₗ Dᵤ hInd j ht]
    with ω hEq hX hInc hLive
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp hLive
  rw [← hEq j t hj.le]
  have hOrd := DualInterlacingClock.walls_strictMono F (hδ j) (hGap j) j ω t
  rw [DualInterlacingClock.walls_eq_raw F (δ j) j ω hj.le] at hOrd
  refine ⟨?_,hOrd,hInc j hj.le⟩
  intro i
  cases i with
  | inl i => exact hX j hj.le i
  | inr k => exact (E k).inside j ((rawState_mem F w δ x S j ω t hj.le).2 k)

include hPatch hδ hGap in
theorem fixedTime_live_rank_eventually_interior_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {m : ℕ} (rnk : Fin m ≃ ι ⊕ Fin (n+1))
    (hRank : ∀ (z : ι → ℝ) (v : Fin (n+1) → ℝ),
      StrictMono v → (∀ i k, w.lower i = some k → v k < z i) →
      (∀ i k, w.upper i = some k → z i < v k) → StrictMono (Sum.elim z v ∘ rnk))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < τ ω ∧ Z s ω ∘ rnk ∈ interiorStrictChamber (Ioo l u) m := by
  filter_upwards [fixedTime_live_state_healthy_of_bcPlus F w δ x S hδ hGap hPatch R hlu Dₗ Dᵤ hInd ht,
    state_continuousAt_before_lifetime F w δ x S hPatch] with ω hGood hC hLive
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω t).mp hLive
  obtain ⟨hI,hOrd,hL,hU⟩ := hGood hLive
  have hMem : Z t ω ∘ rnk ∈ interiorStrictChamber (Ioo l u) m :=
    ⟨hRank _ _ hOrd hL hU, fun i => hI (rnk i)⟩
  have hObs : ContinuousAt (fun s => Z s ω ∘ rnk) t :=
    continuousAt_pi.mpr fun i => (continuous_apply (rnk i)).continuousAt.comp (hC t hLive)
  have hIn := hObs.preimage_mem_nhds
    ((isOpen_interiorStrictChamber isOpen_Ioo m).mem_nhds hMem)
  filter_upwards [Iio_mem_nhds hj,hIn] with s hs hInner
  exact ⟨(DualInterlacingClock.lt_lifetime_iff F δ ω s).mpr ⟨j,hs⟩,hInner⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
