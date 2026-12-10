module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCompactLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularFellerMean

/-! The regular reflecting side stays live, and the opposite inaccessible
primal end cannot shorten the actual autonomous lower lifetime. -/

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

local notation "raw" => rawX F w δ C S
local notation "κ" => clock F w δ C S
local notation "qX" => sensor F w δ C S

omit [Fintype ι] [Nonempty ι] in
private theorem exists_opposite_barrier_clearance (R : ScalarDiffusionRegularOn a b I) (j : ℕ) :
    ∃ p q : ℝ, p ∈ I ∧ q ∈ I ∧ p < q ∧
      (if isLower then C.inner.upper j < p else q < C.inner.lower j) := by
  have hv := C.inner.cutoff_mem j
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hv
  by_cases h : isLower = true
  · have hEq : C.inner.upper j = C.inner.cutoff j := by simp [ScalarOneWallExhaustion.upper,h]
    refine ⟨(2*C.inner.cutoff j+u)/3,(C.inner.cutoff j+2*u)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,?_⟩
    simp only [h,ite_true,hEq]
    linarith
  · have h' := Bool.eq_false_of_ne_true h
    have hEq : C.inner.lower j = C.inner.cutoff j := by simp [ScalarOneWallExhaustion.lower,h']
    refine ⟨(2*l+C.inner.cutoff j)/3,(l+2*C.inner.cutoff j)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,?_⟩
    simp only [h',Bool.false_eq_true,ite_false,hEq]
    linarith

variable (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
  (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)

private theorem physical_side_not_cutoff (j : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ κ j ω) (i : ι) :
    (isLower = true → pL i = false → C.inner.lower j < raw j t ω i) ∧
    (isLower = false → pU i = false → raw j t ω i < C.inner.upper j) := by
  have htT := ht.trans (clock_le_horizon F w δ C S j ω)
  have hBounds := (S j).bounds i ω t
  rw [min_eq_left htT] at hBounds
  constructor
  · intro hs hm
    cases hr : w.lower i with
    | none => simp [physicalLower,hs,hr] at hm
    | some k =>
        have hLo : lo j i ω t = DualInterlacingClock.walls F (δ j) j t ω k := by
          simp only [lower,InterlacingWallIndices.wall,hr,DualInterlacingClock.wallPath_apply]
        exact (wall_mem_inner F δ C j ω t k).1.trans_le (hLo ▸ hBounds.1)
  · intro hs hm
    cases hr : w.upper i with
    | none => simp [physicalUpper,hs,hr] at hm
    | some k =>
        have hHi : hi j i ω t = DualInterlacingClock.walls F (δ j) j t ω k := by
          simp only [upper,InterlacingWallIndices.wall,hr,DualInterlacingClock.wallPath_apply]
        exact (hHi ▸ hBounds.2).trans_lt (wall_mem_inner F δ C j ω t k).2

include hδ hδm hGap in
set_option maxHeartbeats 2200000 in
/-- On the original one-wall reflecting basis the common lifetime is
precisely the autonomous lower collision/physical exit lifetime. The
opposite side of the primal interval is assumed inaccessible. -/
theorem lifetime_eq_dual_of_opposite_feller (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤) :
    lifetime F w δ C S =ᵐ[P] DualInterlacingClock.lifetime F δ := by
  choose p q hp hq hpq hclear using fun j => exists_opposite_barrier_clearance C R j
  let Z (j : ℕ) (i : ι) (m : ℕ) (ω : Ω) := raw m (min (κ m ω) (τY j ω)) ω i
  let test (j : ℕ) := fellerCutoffTest a b c k v (p j) (q j) (!isLower)
  have hWall (j : ℕ) : if isLower then wall < p j else q j < wall := by
    by_cases h : isLower = true
    · simpa only [ite_eq_left h] using C.wall_side (p j) (hp j)
    · simpa only [ite_eq_right h] using C.wall_side (q j) (hq j)
  have hMean (j : ℕ) (i : ι) : ∃ M : ℝ, ∀ m,
      Integrable (fun ω => test j (Z j i m ω)) P ∧ (∫ ω, test j (Z j i m ω) ∂P) ≤ M := by
    let Q (m : ℕ) (t : ℝ≥0) (ω : Ω) := min (qX m t ω) (qY j t ω)
    let T (m : ℕ) := min (scalarInteriorHorizon m) (scalarInteriorHorizon j)
    have hClock (m : ℕ) (ω : Ω) : boundedClosedExitTime (Q m) (T m) ω = min (κ m ω) (τY j ω) := by
      exact (boundedClosedExitTime_min_sensor_horizon (qX m) (qY j) _ _ ω).trans
        (congrArg (min (κ m ω)) (DualInterlacingClock.stageClock_eq_boundedClosedExitTime F (δ j) j ω).symm)
    have hEval (m : ℕ) (ω : Ω) :
        min (T m) (boundedClosedExitTime (Q m) (T m) ω) = min (κ m ω) (τY j ω) :=
      (min_eq_right (boundedClosedExitTime_le (Q m) (T m) ω)).trans (hClock m ω)
    have hQa (m : ℕ) : StronglyAdapted ℱ (Q m) := fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((sensor_adapted F w δ C S m t).prodMk (DualInterlacingClock.stageSensor_adapted F (δ j) j t))
    have hQc (m : ℕ) (ω : Ω) : Continuous (fun t => Q m t ω) :=
      (sensor_continuous F w δ C S m ω).min (DualInterlacingClock.stageSensor_continuous F (δ j) j ω)
    have hClear (m : ℕ) : ∀ᵐ ω ∂P, ∀ s ≤ min (T m) (boundedClosedExitTime (Q m) (T m) ω),
        (raw m s ω i = lo m i ω s ∨ raw m s ω i = hi m i ω s) →
        if isLower then raw m s ω i < p j else q j < raw m s ω i := by
      filter_upwards [DualInterlacingClock.path_eq_raw_on_common_prefix F] with ω hRaw s hs hContact
      rw [hEval] at hs
      have hsκ := hs.trans (min_le_left _ _)
      have hsj := hs.trans (min_le_right _ _)
      have hsm := hsκ.trans (clock_le_lower F w δ C S m ω)
      have hKind := contacts_are_ranked_or_physical F w δ C S hδ hGap m ω s hsκ i
      have he : raw m s ω i = wall ∨ ∃ r, raw m s ω i = DualInterlacingClock.raw F m s ω r := by
        rcases hContact with h | h
        · rcases hKind.1 h with h | ⟨r,_,hr⟩
          · exact Or.inl h.2
          · exact Or.inr ⟨r,hr⟩
        · rcases hKind.2 h with h | ⟨r,_,hr⟩
          · exact Or.inl h.2
          · exact Or.inr ⟨r,hr⟩
      rcases he with he | ⟨r,hr⟩
      · rw [he]
        exact hWall j
      · have heq : DualInterlacingClock.raw F m s ω = DualInterlacingClock.raw F j s ω :=
          (hRaw m s (hsm.trans (DualInterlacingClock.stageClock_le_physical F _ _ _))).symm.trans
            (hRaw j s (hsj.trans (DualInterlacingClock.stageClock_le_physical F _ _ _)))
        rw [heq,← DualInterlacingClock.walls_eq_raw F _ _ _ hsj] at hr
        have hI := wall_mem_inner F δ C j ω s r
        rw [hr]
        by_cases h : isLower = true
        · rw [ite_eq_left h]
          exact hI.2.trans (by simpa only [ite_eq_left h] using hclear j)
        · rw [ite_eq_right h]
          exact (show q j < C.inner.lower j by simpa only [ite_eq_right h] using hclear j).trans hI.1
    have hBound := exists_uniform_fellerCutoffTest_mean_on_regularWall_charts
      (fun m => (S m).equation i) C.outer R D hc hk hv (hp j) (hq j) (hpq j) (hWall j)
      (fun m => Icc_subset_Icc (C.inner_outer_bounds m).1 (C.inner_outer_bounds m).2 (C.x_mem_inner m i))
      (fun m => Eventually.of_forall ((S m).initial i)) Q hQa (fun m => Eventually.of_forall (hQc m))
      T T (fun _ => le_rfl) (scalarInteriorHorizon j) (fun _ => min_le_right _ _)
      (fun m => Eventually.of_forall fun _ => (min_le_left _ _).trans (min_le_left _ _))
      (fun m => Eventually.of_forall fun ω s _ => (S m).domain i ω s) hClear
    simpa only [hEval,Z,rawX,test] using hBound
  have hDiverge (j : ℕ) : Tendsto (fun m => test j (C.inner.cutoff m)) atTop atTop := by
    have hSideSigma : (if !isLower then scalarFellerLowerSigma a b I c k v else scalarFellerUpperSigma a b I c k v) = ⊤ := by
      by_cases h : isLower = true
      · simpa only [h,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] using hSigma
      · have h' := Bool.eq_false_of_ne_true h
        simpa only [h',Bool.not_false,Bool.false_eq_true,ite_false,ite_true] using hSigma
    have hd := fellerCutoffTest_tendsto C.innerInterior R hc hk hv (hp j) (hq j) (hpq j) (!isLower) hSideSigma
    by_cases h : isLower = true
    · simpa only [test,Charts.inner,ScalarOneWallExhaustion.ofInterior,h,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,fellerCutoffEnd] using hd
    · have h' := Bool.eq_false_of_ne_true h
      simpa only [test,Charts.inner,ScalarOneWallExhaustion.ofInterior,h',Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,fellerCutoffEnd] using hd
  have hPos (j : ℕ) (i : ι) (m : ℕ) : 0 ≤ᵐ[P] fun ω => test j (Z j i m ω) :=
    Eventually.of_forall fun ω => fellerCutoffTest_nonneg_on_regularWall_state R hc hk hv (hpq j) (hWall j)
      (C.outer.chart_subset_state m ((S m).domain i ω _))
  have hNo (j : ℕ) := ae_not_eventually_one_cutoff_of_bounded_test_means
    (fun i m ω => test j (Z j i m ω)) (fun _ m => test j (C.inner.cutoff m)) (hMean j) (hPos j)
    (fun _ => hDiverge j)
  filter_upwards [ae_all_iff.mpr hNo,DualInterlacingClock.stageClock_ae_monotone F δ hδ hδm hGap]
    with ω hNoω hLower
  refine le_antisymm (lifetime_le_dual F w δ C S ω) ?_
  apply iSup_le
  intro j
  by_contra! hEarly
  apply hNoω j
  filter_upwards [eventually_ge_atTop j] with m hm
  have hPast : κ m ω < τY j ω := WithTop.coe_lt_coe.mp
    ((le_iSup (fun n => (κ n ω : WithTop ℝ≥0)) m).trans_lt hEarly)
  have hExit : κ m ω < τY m ω := hPast.trans_le (hLower hm)
  have hpre : κ m ω < boundedClosedExitTime (qY m) (scalarInteriorHorizon m) ω := by
    simpa only [← DualInterlacingClock.stageClock_eq_boundedClosedExitTime] using hExit
  obtain ⟨i,hHit⟩ := regularWallCompactClock_hit_artificial
    (DualInterlacingClock.stageSensor_continuous F (δ m) m ω) ((S m).continuous ω)
    (fun i => by
      have h := C.x_mem_inner m i
      simpa only [rawX,(S m).initial] using And.intro (fun _ : pL i = false => h.1) (fun _ : pU i = false => h.2)) hpre
  have he : Z j i m ω = C.inner.cutoff m := by
    change (pL i = false ∧ raw m (κ m ω) ω i = C.inner.lower m) ∨
      (pU i = false ∧ raw m (κ m ω) ω i = C.inner.upper m) at hHit
    change raw m (min (κ m ω) (τY j ω)) ω i = C.inner.cutoff m
    rw [min_eq_left hPast.le]
    have hNoHit := physical_side_not_cutoff F w δ C S m ω (κ m ω) le_rfl i
    rcases hHit with ⟨hMask,he⟩ | ⟨hMask,he⟩
    · by_cases h : isLower = true
      · exact ((hNoHit.1 h hMask).ne he.symm).elim
      · simpa only [ScalarOneWallExhaustion.lower,Bool.eq_false_of_ne_true h,Bool.false_eq_true,ite_false] using he
    · by_cases h : isLower = true
      · simpa only [ScalarOneWallExhaustion.upper,h,ite_true] using he
      · exact ((hNoHit.2 (Bool.eq_false_of_ne_true h) hMask).ne he).elim
  exact ⟨i,(congrArg (test j) he).ge⟩

/-- Strict live observation is exactly absence of a lower collision and
strict survival of every absorbing dual coordinate. This includes killing
on either physical death or collision at the observation time. -/
theorem lt_lifetime_iff_lower_live
    (hδp : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
    (hLife : lifetime F w δ C S =ᵐ[P] DualInterlacingClock.lifetime F δ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime F w δ C S ω ↔
      ω ∉ collisionEvent (DualInterlacingClock.path F) t ∧ ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω := by
  filter_upwards [hLife,DualInterlacingClock.lt_lifetime_iff_no_collision F δ hδp hδ0 hinit] with ω h he t
  rw [h]
  exact he t

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
