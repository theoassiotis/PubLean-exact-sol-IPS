module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualClock
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedAutonomousChartExtraction
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock

/-! The lower row of a supplied SDER agrees on its actual combined compact
chart with the constructed autonomous lower row on the same Brownian basis. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.RandomInitialDualClock

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The combined physical and initial-gap sensor used for the autonomous
lower stage, evaluated on a supplied row. -/
def suppliedLowerStageSensor {Ω : Type*} {n : ℕ} (l u : ℝ) (j : ℕ)
    (y : Ω → Fin (n+1) → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (compactVectorSensor l u (Y t ω))
    (RandomInitialWalls.gapSensor (RandomInitialWalls.gapParameter y j) Y t ω)

private theorem suppliedLowerStageSensor_continuousAt {Ω : Type*} {n : ℕ} (l u : ℝ) (j : ℕ)
    (y : Ω → Fin (n+1) → ℝ) (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) {t : ℝ≥0} {ω : Ω}
    (hY : ContinuousAt (fun s => Y s ω) t) :
    ContinuousAt (fun s => suppliedLowerStageSensor l u j y Y s ω) t := by
  exact ((compactVectorSensor_continuous l u).continuousAt.comp hY).min
    (continuousAt_const.sub ((adjacentGapControl_continuous _).continuousAt.comp hY))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ j i, RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun x => Real.sqrt (2*a x)) b (E.lower j) (E.upper j) (fun ω => y ω i)
    (scalarInteriorHorizon j))
  (j : ℕ)

set_option quotPrecheck false
local notation "σ" => (fun x => Real.sqrt (2*a x))
local notation "H" => scalarInteriorHorizon j
local notation "D" => Icc (E.lower j) (E.upper j)
local notation "R" => raw F j
local notation "qR" => stageSensor F j
local notation "τR" => stageClock F j

/-- On one common Brownian basis, the supplied coordinate equations give
the reference lower chart clock and the whole stopped ranked wall input.
Only the cutoff's sign test through its literal exit is used. -/
theorem suppliedLowerStageClock_eq_reference
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (U : ∀ i, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b (boundedClosedExitTime q H))
    (hU₀ : ∀ i, (U i).path 0 =ᵐ[P] (fun ω => y ω i))
    (hy : ∀ ω, StrictMono (y ω))
    (hStart : ∀ ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
    (hSensor : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q H ω,
      q t ω ≤ 0 ↔ suppliedLowerStageSensor (E.lower j) (E.upper j) j y
        (fun t ω i => (U i).path t ω) t ω ≤ 0)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ z ∈ D, x ≠ z → (σ x - σ z)^2 ≤ (K : ℝ)*ρ |x-z|)
    (hb : LipschitzOnWith L b D) :
    ∀ᵐ ω ∂P, boundedClosedExitTime q H ω = τR ω ∧
      (∀ t ≤ τR ω, ∀ i, (U i).path t ω = R t ω i) ∧
      (∀ t, (fun i => (U i).path (min t (boundedClosedExitTime q H ω)) ω) = walls F j t ω) := by
  let Y := fun (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) => (U i).path t ω
  let p := suppliedLowerStageSensor (E.lower j) (E.upper j) j y Y
  let τ := boundedClosedExitTime q H
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (U i).continuous_path)] with ω h
    exact continuous_pi h
  have hPc : ∀ᵐ ω ∂P, Continuous (fun t => p t ω) := by
    filter_upwards [hYc] with ω hc
    exact ((compactVectorSensor_continuous _ _).comp hc).min
      (RandomInitialWalls.gapSensor_continuous _ _ hc)
  have hτ : ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime p H ω := by
    filter_upwards [hqc,hPc,hSensor] with ω hq hp he
    exact boundedClosedExitTime_eq_of_prefix q p H ω hq hp he
  have hDom (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, (U i).path t ω ∈ D := by
    filter_upwards [hPc,hτ,ae_all_iff.mpr hU₀] with ω hc he h0 t ht
    have hStartEq : p 0 ω = qR 0 ω := by
      have hRow : Y 0 ω = R 0 ω := (funext h0).trans (raw_initial F j ω).symm
      change min (compactVectorSensor _ _ (Y 0 ω))
        (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (Y 0 ω)) =
        min (compactVectorSensor _ _ (R 0 ω))
        (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (R 0 ω))
      rw [hRow]
    have hp₀ : 0 ≤ p 0 ω := hStartEq.symm ▸ (stageSensor_pos_initial F j ω (hy ω) (hStart ω)).le
    have hh := closedExit_sensor_nonneg_through p H ω hc hp₀ t (ht.trans_eq he)
    exact compactVectorSensor_nonneg_iff.mp (le_min_iff.mp hh).1 i
  let qq (t : ℝ≥0) (ω : Ω) := min (q t ω) (qR t ω)
  let κ (ω : Ω) := min (τ ω) (τR ω)
  have hκ : κ = boundedClosedExitTime qq H := by
    funext ω
    symm
    simpa only [κ,τ,stageClock,min_self] using boundedClosedExitTime_min_sensor_horizon q qR H H ω
  have hqqa : StronglyAdapted ℱ qq := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((hqa t).prodMk (stageSensor_adapted F j t))
  have hqqc : ∀ᵐ ω ∂P, Continuous (fun t => qq t ω) :=
    hqc.mono fun ω hc => hc.min (stageSensor_continuous F j ω)
  have heq (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, (U i).path t ω = R t ω i := by
    let V := (U i).scalarRestrict κ (Eventually.of_forall fun _ => min_le_left _ _)
    let W := (equations F j i).scalarRestrict κ (Eventually.of_forall fun _ => min_le_right _ _)
    have hV : V.path = (U i).path := rfl
    have hW : W.path = fun t ω => R t ω i := equations_path F j i
    have hV₀ : V.path 0 =ᵐ[P] W.path 0 := by
      rw [hW]
      exact (hU₀ i).mono fun ω h => h.trans (congrFun (raw_initial F j ω) i).symm
    have hWDom : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, W.path t ω ∈ D := by
      rw [hW]
      apply Eventually.of_forall
      intro ω t ht
      have htR : t ≤ τR ω := ht.trans (min_le_right _ _)
      change R t ω i ∈ D
      rw [← walls_eq_raw F j ω htR]
      exact walls_bounds F j ω t (hy ω) (hStart ω) i
    have h := V.pathwise_unique_of_cutoff_eq W qq H hκ hqqa hqqc hρ K hnoise
      ((hDom i).mono fun _ hp t ht => hp t (ht.trans (min_le_left _ _))) hWDom L hb hV₀
    simpa only [hV,hW] using h
  filter_upwards [ae_all_iff.mpr heq,hPc,hτ] with ω he hpc ht
  have hRow (t : ℝ≥0) (ht : t ≤ κ ω) : Y t ω = R t ω :=
    funext fun i => he i t ht
  have hClock : τ ω = τR ω := by
    rw [ht]
    apply scalar_closedExit_eq_of_shared_prefix p qR H ω hpc (stageSensor_continuous F j ω)
    intro t htime
    have htime' : t ≤ κ ω := by
      change t ≤ min (τ ω) (τR ω)
      rw [ht]
      exact htime
    change min (compactVectorSensor _ _ (Y t ω))
      (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (Y t ω)) =
      min (compactVectorSensor _ _ (R t ω))
      (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (R t ω))
    rw [hRow t htime']
  have hle (t : ℝ≥0) (ht : t ≤ τR ω) : t ≤ κ ω := by
    change t ≤ min (τ ω) (τR ω)
    rwa [hClock,min_self]
  refine ⟨hClock,fun t ht i => he i t (hle t ht),?_⟩
  intro t
  change Y (min t (τ ω)) ω = R (min t (τR ω)) ω
  rw [hClock]
  exact hRow _ (hle _ (min_le_right _ _))

/-- The physical and gap sensor for a supplied row read strictly before
the pair lifetime. A zero value at and after death stops the sensor itself. -/
def predeathLowerStageSensor {Ω' : Type*} {m : ℕ} (l u : ℝ) (j : ℕ)
    (y : Ω' → Fin (m+1) → ℝ) (Y : ℝ≥0 → Ω' → Fin (m+1) → ℝ)
    (ζ : Ω' → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω') : ℝ :=
  if (t : WithTop ℝ≥0) < ζ ω then max 0 (suppliedLowerStageSensor l u j y Y t ω) else 0

/-- A physical endpoint limit outside the chart or a closing adjacent gap
makes the combined sensor nonpositive before the finite death time. -/
theorem suppliedLowerStageSensor_escape_of_endpoint_or_collision {Ω' : Type*} {m : ℕ}
    (l u : ℝ) (j : ℕ) (y : Ω' → Fin (m+1) → ℝ)
    (Y : ℝ≥0 → Ω' → Fin (m+1) → ℝ) (ω : Ω') (hy : StrictMono (y ω))
    {d : ℝ≥0} (hd : 0 < d)
    (hDeath : (∃ (i : Fin (m+1)) (e : EReal), (e < (l : EReal) ∨ (u : EReal) < e) ∧
        Tendsto (fun t => (Y t ω i : EReal)) (𝓝[<] d) (𝓝 e)) ∨
      ∃ i : Fin m, Tendsto (fun t => Y t ω i.succ - Y t ω i.castSucc) (𝓝[<] d) (𝓝 0)) :
    ∃ s < d, ∀ t ∈ Ioo s d, suppliedLowerStageSensor l u j y Y t ω ≤ 0 := by
  rcases hDeath with ⟨i,e,he,hLim⟩ | ⟨i,hGap⟩
  · obtain ⟨s,hs,hOut⟩ := predeathScalarChart_escape_of_endpoint_limit (fun t => Y t ω i) hd he hLim
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inl ?_)⟩
    exact le_of_not_gt fun h => hOut t ht (compactVectorSensor_pos_iff.mp h i)
  · let δ := RandomInitialWalls.gapParameter y j ω
    have hδ : 0 < δ := RandomInitialWalls.gapParameter_pos hy j
    have hEventually : ∀ᶠ t in 𝓝[<] d, Y t ω i.succ - Y t ω i.castSucc < δ :=
      hGap.eventually (Iio_mem_nhds hδ)
    obtain ⟨s,hs,hOut⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hd).mp hEventually
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inr ?_)⟩
    change 1 - adjacentGapControl δ (Y t ω) ≤ 0
    exact sub_nonpos.mpr ((adjacentGapControl_properties δ hδ (Y t ω)).2.2.1 i (hOut ht).le)

/-- A finite left limit at an interior collision must identify a pair of
adjacent coordinates. Its gap therefore tends to zero on the live side. -/
theorem adjacent_gap_tendsto_zero_of_collision_trace {m : ℕ}
    (Y : ℝ≥0 → Fin (m+1) → ℝ) {d : ℝ≥0} (hd : 0 < d) (z : Fin (m+1) → ℝ)
    (hStrict : ∀ t < d, StrictMono (Y t)) (hColl : ¬ Function.Injective z)
    (hTrace : ∀ i, Tendsto (fun t => Y t i) (𝓝[<] d) (𝓝 (z i))) :
    ∃ i : Fin m, Tendsto (fun t => Y t i.succ - Y t i.castSucc) (𝓝[<] d) (𝓝 0) := by
  letI : NeBot (𝓝[<] d) := nhdsLT_neBot_of_exists_lt ⟨0,hd⟩
  have hMono : Monotone z := by
    intro i j hij
    apply le_of_tendsto_of_tendsto (hTrace i) (hTrace j)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hStrict t ht).monotone hij
  have hNotStrict : ¬ StrictMono z := fun h => hColl h.injective
  rw [Fin.strictMono_iff_lt_succ,not_forall] at hNotStrict
  obtain ⟨i,hi⟩ := hNotStrict
  have heq : z i.succ = z i.castSucc := le_antisymm (le_of_not_gt hi) (hMono i.castSucc_lt_succ.le)
  exact ⟨i,by simpa only [heq,sub_self] using (hTrace i.succ).sub (hTrace i.castSucc)⟩

/-- For the supplied lower path given only before pair death, the exact
combined exit and the actual stopped lower walls agree with the constructed
ones. Local equations are used only at a bounded stopping time strictly
before death. The escape premise records eventual failure of the compact
physical or gap test as a finite pair death is approached. -/
theorem predeathLowerStageClock_eq_reference
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ)
    (hYc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ContinuousAt (fun s => Y s ω) t)
    (hY₀ : Y 0 =ᵐ[P] y) (hy : ∀ ω, StrictMono (y ω))
    (hStart : ∀ ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hEscape : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → ∃ s < d,
      ∀ t ∈ Ioo s d, suppliedLowerStageSensor (E.lower j) (E.upper j) j y Y t ω ≤ 0)
    (hEq : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ H) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ z ∈ D, x ≠ z → (σ x - σ z)^2 ≤ (K : ℝ)*ρ |x-z|)
    (hb : LipschitzOnWith L b D) :
    ∀ᵐ ω ∂P,
      let τ := boundedClosedExitTime (predeathLowerStageSensor (E.lower j) (E.upper j) j y Y ζ) H ω
      τ = τR ω ∧ (τ : WithTop ℝ≥0) < ζ ω ∧
      (∀ t ≤ τ, Y t ω = R t ω) ∧ ∀ t, Y (min t τ) ω = walls F j t ω := by
  let s := predeathLowerStageSensor (E.lower j) (E.upper j) j y Y ζ
  let p := suppliedLowerStageSensor (E.lower j) (E.upper j) j y Y
  let s₀ (ω : Ω) := max 0 (qR 0 ω)
  have hPosPart : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
  have hGap := RandomInitialWalls.gapSensor_adapted ℱ (RandomInitialWalls.gapParameter y j)
    (@RandomInitialWalls.measurable_gapParameter Ω (ℱ 0) n y (initial_measurable F) j) Y hYa
  have hPa : StronglyAdapted ℱ p := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((compactVectorSensor_continuous _ _).comp_stronglyMeasurable (hYa t)).prodMk (hGap t))
  have hSa : StronglyAdapted ℱ s := by
    intro t
    have hLive : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < ζ ω} := by
      simpa only [Set.compl_ofPred,not_le] using (hζ t).compl
    exact StronglyMeasurable.ite hLive (hPosPart.comp_stronglyMeasurable (hPa t)) stronglyMeasurable_const
  have hζpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hEscape] with ω he
    by_contra! h0
    obtain ⟨s,hs,_⟩ := he 0 (le_antisymm h0 bot_le)
    exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ s from bot_le)) hs
  have hS₀ : s 0 =ᵐ[P] s₀ := by
    filter_upwards [hY₀,hζpos] with ω h0 hl
    have hp₀ : p 0 ω = qR 0 ω := by
      change min (compactVectorSensor _ _ (Y 0 ω))
        (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (Y 0 ω)) =
        min (compactVectorSensor _ _ (R 0 ω))
        (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (R 0 ω))
      rw [h0,raw_initial]
    simp only [s,s₀,predeathLowerStageSensor,WithTop.coe_zero,ite_eq_left hl]
    exact congrArg (max 0) hp₀
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => s t ω) := by
    filter_upwards [hYc,hEscape] with ω hc he
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : WithTop ℝ≥0) < ζ ω
    · have hF : ContinuousAt (fun r => max 0 (p r ω)) t := hPosPart.continuousAt.comp
        (suppliedLowerStageSensor_continuousAt _ _ j y Y (hc t ht))
      apply hF.congr_of_eventuallyEq
      have hOpen : IsOpen {r : ℝ≥0 | (r : WithTop ℝ≥0) < ζ ω} := isOpen_Iio.preimage WithTop.continuous_coe
      filter_upwards [hOpen.mem_nhds ht] with r hr
      exact ite_eq_left hr
    · obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp
        (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
      have hdt : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ le_of_not_gt ht)
      obtain ⟨r,hr,hOutside⟩ := he d hd.symm
      have hConst : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
      apply hConst.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (hr.trans_le hdt)] with v hv
      by_cases hvd : v < d
      · have hlive : (v : WithTop ℝ≥0) < ζ ω := hd ▸ WithTop.coe_lt_coe.mpr hvd
        exact (ite_eq_left hlive).trans (max_eq_left (hOutside v ⟨hv,hvd⟩))
      · exact ite_eq_right (by simpa only [← hd,WithTop.coe_lt_coe] using hvd)
  obtain ⟨Q,hQa,_,hQq⟩ := exists_continuous_adapted_initial_repair ℱ hnull s₀
    (hPosPart.comp_stronglyMeasurable (stageSensor_adapted F j 0)) s hSa hSc hS₀
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let τ := boundedClosedExitTime q H
  have hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) H
  have hRaw : ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime s H ω := by
    filter_upwards [hQq] with ω he
    unfold τ boundedClosedExitTime
    simp only [q,he]
  have hLive : ∀ᵐ ω ∂P, (τ ω : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hEscape,hQq] with ω he hqq
    by_cases htop : ζ ω = ⊤
    · rw [htop]
      exact WithTop.coe_lt_top _
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨r,hr,hOutside⟩ := he d hd.symm
    obtain ⟨v,hrv,hvd⟩ := exists_between hr
    have hNonpos : q v ω ≤ 0 := by
      have hp := hOutside v ⟨hrv,hvd⟩
      rw [show q v ω = s v ω from hqq v]
      simp only [s,predeathLowerStageSensor,← hd,WithTop.coe_lt_coe,ite_eq_left hvd,max_eq_left hp,le_rfl]
    have ht : τ ω ≤ v := by
      by_contra! hbad
      exact (not_le_of_gt (boundedClosedExitTime_before q H ω v hbad)) hNonpos
    rw [← hd,WithTop.coe_lt_coe]
    exact ht.trans_lt hvd
  obtain ⟨U,hU⟩ := hEq τ hτ (boundedClosedExitTime_le q H) hLive
  have hU₀ (i : Fin (n+1)) : (U i).path 0 =ᵐ[P] (fun ω => y ω i) := by
    filter_upwards [hU,hY₀] with ω h h0
    exact (h 0 bot_le i).trans (congrFun h0 i)
  have hTest : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, q t ω ≤ 0 ↔
      suppliedLowerStageSensor (E.lower j) (E.upper j) j y (fun t ω i => (U i).path t ω) t ω ≤ 0 := by
    filter_upwards [hLive,hQq,hU] with ω hl hqq hu t ht
    have ht' : (t : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.mpr ht).trans_lt hl
    have hRow : (fun i => (U i).path t ω) = Y t ω := funext (hu t ht)
    rw [show q t ω = s t ω from hqq t]
    simp only [s,predeathLowerStageSensor,ite_eq_left ht',max_le_iff,le_rfl,true_and,
      suppliedLowerStageSensor,RandomInitialWalls.gapSensor,hRow]
  have hAgainst := suppliedLowerStageClock_eq_reference F j q hQa
    (Eventually.of_forall fun ω => (Q ω).continuous) U hU₀ hy hStart hTest hρ K L hnoise hb
  filter_upwards [hAgainst,hLive,hRaw,hU] with ω h hl hr hu
  obtain ⟨hc,hEq,hWalls⟩ := h
  change boundedClosedExitTime s H ω = τR ω ∧ _
  rw [← hr]
  refine ⟨hc,hl,?_,?_⟩
  · intro t ht
    exact funext fun i => (hu t ht i).symm.trans (hEq t (ht.trans_eq hc) i)
  · intro t
    rw [← hWalls t]
    exact funext fun i => (hu (min t (τ ω)) (min_le_right _ _) i).symm

/-- If each actual compact lower clock agrees with the constructed one,
the true lower lifetime and the whole surviving lower path agree. Strict
physical membership and positive gaps on each compact live time interval
ensure that the matching chart clocks exhaust it. -/
theorem predeathLowerLifetime_eq_reference
    (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i)
      a b E (fun ω => y ω i))
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (ζ : Ω → WithTop ℝ≥0)
    (hy : ∀ ω, StrictMono (y ω))
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hChart : ∀ j, ∀ᵐ ω ∂P, (stageClock (prefixes G) j ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ stageClock (prefixes G) j ω, Y t ω = raw (prefixes G) j t ω) :
    ∀ᵐ ω ∂P, ζ ω = lifetime G ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω = path G t ω := by
  let FN := prefixes G
  filter_upwards [hLive,ae_all_iff.mpr hChart,path_eq_raw_on_common_prefix G] with ω hL hC hPath
  have hCover (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < ζ ω) : ∃ j, t < stageClock FN j ω := by
    have hL' (s : ℝ≥0) (hs : s ≤ t) := hL s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    have hCont : ContinuousOn (fun s => Y s ω) (Icc 0 t) := fun s hs => (hL' s hs.2).2.2.continuousWithinAt
    have hPhysical : ∀ᶠ j : ℕ in atTop, ∀ i : Fin (n+1), ∀ s ≤ t,
        Y s ω i ∈ Ioo (E.lower j) (E.upper j) := by
      apply Filter.eventually_all.mpr
      intro i
      let f (s : ℝ≥0) := Y s ω i
      have hf : ContinuousOn f (Icc (0 : ℝ≥0) t) := (continuous_apply i).comp_continuousOn hCont
      have hi : f '' Icc (0 : ℝ≥0) t ⊆ I := by
        rintro _ ⟨s,hs,rfl⟩
        exact (hL' s hs.2).1 i
      filter_upwards [eventually_atTop.mpr
        (E.eventually_contains_compact (isCompact_Icc.image_of_continuousOn hf) hi)] with j hj s hs
      exact hj ⟨s,⟨zero_le,hs⟩,rfl⟩
    have hGaps : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t,
        2 * RandomInitialWalls.gapParameter y j ω ≤ Y s ω i.succ - Y s ω i.castSucc := by
      apply Filter.eventually_all.mpr
      intro i
      let gap (s : ℝ≥0) := Y s ω i.succ - Y s ω i.castSucc
      have hg : ContinuousOn gap (Icc 0 t) :=
        ((continuous_apply i.succ).comp_continuousOn hCont).sub
          ((continuous_apply i.castSucc).comp_continuousOn hCont)
      obtain ⟨s,hs,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
        (nonempty_Icc.mpr zero_le) hg
      have hPos : 0 < gap s := sub_pos.mpr ((hL' s hs.2).2.1 i.castSucc_lt_succ)
      have hGap := (RandomInitialWalls.gapParameter_tendsto y ω).eventually
        (Iio_mem_nhds (show 0 < gap s / 2 by positivity))
      filter_upwards [hGap] with j hj r hr
      exact (show 2 * RandomInitialWalls.gapParameter y j ω ≤ gap s by linarith).trans
        (hMin ⟨zero_le,hr⟩)
    obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers t
    have hCap : ∀ᶠ j in atTop, t < scalarInteriorHorizon j :=
      (eventually_ge_atTop M).mono fun _ h => hM.trans_le (scalarInteriorHorizon_monotone h)
    obtain ⟨k,hkPhys,hkGaps,hkCap⟩ := (hPhysical.and (hGaps.and hCap)).exists
    refine ⟨k,?_⟩
    by_contra! hBad
    let s := stageClock FN k ω
    have hST : s < scalarInteriorHorizon k := hBad.trans_lt hkCap
    have hTouch := boundedClosedExitTime_touch (stageSensor FN k) (scalarInteriorHorizon k) ω
      (stageSensor_continuous FN k ω) hST
    have hEqual : Y s ω = raw FN k s ω := (hC k).2 s le_rfl
    have hPos : 0 < stageSensor FN k s ω := by
      change 0 < min (compactVectorSensor (E.lower k) (E.upper k) (raw FN k s ω))
        (1 - adjacentGapControl (RandomInitialWalls.gapParameter y k ω) (raw FN k s ω))
      rw [← hEqual,(adjacentGapControl_properties _ (RandomInitialWalls.gapParameter_pos (hy ω) k) _).2.1
        (fun i => hkGaps i s hBad),sub_zero]
      exact lt_min (compactVectorSensor_pos_iff.mpr fun i => hkPhys i s hBad) zero_lt_one
    exact (not_le_of_gt hPos) hTouch
  have hEq : ζ ω = lifetime G ω := by
    apply le_antisymm
    · by_contra! hShort
      obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp (hShort.trans_le le_top).ne
      obtain ⟨k,hk⟩ := hCover d (hd.trans_lt hShort)
      exact (lt_irrefl (lifetime G ω)) (hd.symm ▸ (lt_lifetime_iff G ω d).mpr ⟨k,hk⟩)
    · exact iSup_le fun j => (hC j).1.le
  refine ⟨hEq,fun t ht => ?_⟩
  obtain ⟨k,hk⟩ := hCover t ht
  exact ((hC k).2 t hk.le).trans (hPath k t (hk.le.trans (stageClock_le_physical FN k ω))).symm

/-- Genuine local lower equations, strict live paths and their physical
endpoint or collision traces identify every compact chart, the full lifetime,
and the surviving lower path on the same basis. Neither side of the comparison
uses supplied positions after pair death. -/
theorem predeathLowerLifetime_eq_reference_of_equations
    (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i)
      a b E (fun ω => y ω i))
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ)
    (hY₀ : Y 0 =ᵐ[P] y) (hy : ∀ ω, StrictMono (y ω))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hDeath : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → 0 < d ∧
      ((∃ (i : Fin (n+1)) (e : EReal), ((∀ r ∈ I, e < (r : EReal)) ∨ (∀ r ∈ I, (r : EReal) < e)) ∧
          Tendsto (fun t => (Y t ω i : EReal)) (𝓝[<] d) (𝓝 e)) ∨
        ∃ i : Fin n, Tendsto (fun t => Y t ω i.succ - Y t ω i.castSucc) (𝓝[<] d) (𝓝 0)))
    (hEq : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ z ∈ I, x ≠ z → (σ x - σ z)^2 ≤ (K : ℝ)*ρ |x-z|)
    (hb : LipschitzOnWith L b I) :
    (∀ j, ∀ᵐ ω ∂P, (stageClock (prefixes G) j ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ stageClock (prefixes G) j ω, Y t ω = raw (prefixes G) j t ω) ∧
    (∀ᵐ ω ∂P, ζ ω = lifetime G ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω = path G t ω) := by
  have hStages (m : ℕ) : ∀ᵐ ω ∂P, (stageClock (prefixes G) m ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ stageClock (prefixes G) m ω, Y t ω = raw (prefixes G) m t ω := by
    have hlm : E.lower m ≤ E.upper m := ((E.lower_initial m).trans (E.upper_initial m)).le
    have hLowerMem : E.lower m ∈ I := E.inside m ⟨le_rfl,hlm⟩
    have hUpperMem : E.upper m ∈ I := E.inside m ⟨hlm,le_rfl⟩
    have hEscape : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → ∃ s < d,
        ∀ t ∈ Ioo s d, suppliedLowerStageSensor (E.lower m) (E.upper m) m y Y t ω ≤ 0 := by
      filter_upwards [hDeath] with ω h d hd
      obtain ⟨hdpos,hTrace⟩ := h d hd
      apply suppliedLowerStageSensor_escape_of_endpoint_or_collision _ _ m y Y ω (hy ω) hdpos
      rcases hTrace with ⟨i,e,he,hLim⟩ | hg
      · exact Or.inl ⟨i,e,he.imp (fun h => h _ hLowerMem) (fun h => h _ hUpperMem),hLim⟩
      · exact Or.inr hg
    have hCont := hLive.mono fun _ h t ht => (h t ht).2.2
    have hStage := predeathLowerStageClock_eq_reference (prefixes G) m Y hYa ζ hζ hCont hY₀ hy
      (fun ω i => (G i).initial_mem m ω) hnull hEscape (hEq (scalarInteriorHorizon m)) hρ K L
      (fun z hz x hx hzx => hnoise z (E.inside m hz) x (E.inside m hx) hzx) (hb.mono (E.inside m))
    filter_upwards [hStage] with ω h
    obtain ⟨he,hAlive,hPath,_⟩ := h
    rw [he] at hAlive hPath
    exact ⟨hAlive,hPath⟩
  exact ⟨hStages,predeathLowerLifetime_eq_reference G Y ζ hy hLive hStages⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
