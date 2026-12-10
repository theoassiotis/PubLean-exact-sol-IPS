module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix

/-! The original two-wall construction on a compact chart strictly
inside both reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage.StageConstruction

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  {y : Ω → Fin (n+1) → ℝ} {x : ι → ℝ}
  {G : ∀ k, RandomInitialInteriorFamily P (B (.inr k)) (hB (.inr k)) ℱ (hBa (.inr k)) (hind (.inr k))
    a (fun z => deriv a z-b z) E (fun ω => y ω k)}
  {w : InterlacingWallIndices ι (Fin (n+1))}
  (A : StageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x)

local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "τ" => RandomInitialDualClock.lifetime G
local notation "Z" => StageConstruction.observation G w x A
local notation "Lp" => lowerPush G w x A.prefixes
local notation "Up" => upperPush G w x A.prefixes
local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)

/-- Stop the actual two-wall stages at the joint interior chart exit.
The original equations, drivers and individual regulators are retained
through each capped prefix. -/
theorem exists_interiorChartPrefixData
    (hy : ∀ ω, StrictMono (y ω))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {r s : ℝ} (hI : Icc r s ⊆ Ioo l u) (hX0 : ∀ i, x i ∈ Ioo r s)
    (hY0 : ∀ ω k, y ω k ∈ Ioo r s) {T : ℝ≥0} (hT : 0 < T) :
    Nonempty (TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z Lp Up κ τ r s T) := by
  let raw (j : ℕ) (t : ℝ≥0) (ω : Ω) : Pair :=
    (rawX G w x A.prefixes j t ω,RandomInitialDualClock.raw F j t ω)
  have hRawA (j : ℕ) : StronglyAdapted ℱ (raw j) := fun t =>
    ((A.prefixes j).adapted t).prodMk (RandomInitialDualClock.raw_adapted F j t)
  have hRawC (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω) :=
    Eventually.of_forall fun ω => ((A.prefixes j).continuous ω).prodMk
      (RandomInitialDualClock.raw_continuous F j ω)
  have hEq : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Z t ω := by
    filter_upwards [A.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G]
      with ω hx hy' j t ht
    exact Prod.ext (funext fun i => (hx j t ht i).1)
      (hy' j t (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).symm
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor r s
  obtain ⟨ρ,hStop,hCut,hTrace,hRead,hPos⟩ := exists_actualChartStops_of_observationPrefixes P ℱ
    hNull Z raw hRawA hRawC κ (RandomInitialDualClock.stageClock_isStoppingTime F) hEq
    (0 : Pair) sensor T
  have hInit (ω : Ω) : 0 < sensor (Z 0 ω) := by
    rw [A.observation_initial G w x ω]
    exact (jointIntervalChartSensor_pos_iff r s (x,y ω)).mpr ⟨hX0,hY0 ω⟩
  have hRange : ∀ᵐ ω ∂P, ∀ j t, t ≤ ρ j ω →
      (∀ i, (Z t ω).1 i ∈ Icc r s) ∧ (∀ k, (Z t ω).2 k ∈ Icc r s) := by
    filter_upwards [hTrace] with ω he j t ht
    exact (jointIntervalChartSensor_nonneg_iff r s (Z t ω)).mp (he (hInit ω).le j t ht)
  have hLive : ∀ᵐ ω ∂P, ∀ j, (ρ j ω : WithTop ℝ≥0) < τ ω := by
    filter_upwards [RandomInitialDualClock.stageClock_strict_lt_lifetime G hy] with ω h j
    exact (WithTop.coe_le_coe.mpr (hCut j ω).1).trans_lt (h j)
  have hWallEq (j : ℕ) : ∀ᵐ ω ∂P, ρ j ω ≤ κ j ω := Eventually.of_forall fun ω => (hCut j ω).1
  let upperEquation (j : ℕ) (i : ι) := (A.prefixEquation G w x j i).restrictPrefix (ρ j) (hWallEq j)
    (lower G w j i) (upper G w j i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let lowerEquation (j : ℕ) (i : Fin (n+1)) :=
    (RandomInitialDualClock.equations F j i).scalarRestrict (ρ j) (hWallEq j)
  have hAdapt (j : ℕ) (i : ι) :
      StronglyAdapted ℱ (fun t ω => (upperEquation j i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (upperEquation j i).upperPush ω t) :=
    (A.prefixes j).individual_regulators_adapted (wall_arrays_adapted G w j).1
      (wall_arrays_adapted G w j).2 i
  refine ⟨{
    clock := ρ
    clock_isStoppingTime := hStop
    clock_le := hCut
    clock_live := hLive
    stage_eventually_ge := ?_
    clock_eventually_pos := ?_
    clock_eq_min_of_readout := hRead
    lowerWall := lower G w
    upperWall := upper G w
    lowerEquation := lowerEquation
    upperEquation := upperEquation
    lowerPush_adapted := fun j i => (hAdapt j i).1
    upperPush_adapted := fun j i => (hAdapt j i).2
    upper_eq := ?_
    lower_eq := ?_
    range := hRange
    lower_strict := ?_
    incidence := ?_
    lower_contact := ?_
    upper_contact := ?_
  }⟩
  · filter_upwards [RandomInitialDualClock.stageClock_ae_monotone G hy] with ω hmono t ht
    obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω t).mp ht
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hj.le.trans (hmono hk)
  · filter_upwards [hPos,RandomInitialDualClock.stageClock_ae_monotone G hy] with ω hp hmono
    have hτ : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      rw [WithTop.coe_zero]
      exact RandomInitialDualClock.lifetime_pos G hy ω
    obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω 0).mp hτ
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hp (hInit ω) hT k (hj.trans_le (hmono hk))
  · filter_upwards [A.patch] with ω hp j t ht i
    exact hp j t (ht.trans (hCut j ω).1) i
  · filter_upwards [hEq] with ω he j t ht i
    change (RandomInitialDualClock.equations F j i).path t ω = (Z t ω).2 i
    rw [RandomInitialDualClock.equations_path]
    exact congrFun (congrArg Prod.snd (he j t (ht.trans (hCut j ω).1))) i
  · filter_upwards [hLive,A.live_geometry G w x hy] with ω hl hg j t ht
    exact (hg t ((WithTop.coe_le_coe.mpr ht).trans_lt (hl j))).2.2.1
  · filter_upwards [hLive,A.live_geometry G w x hy] with ω hl hg j t ht
    exact (hg t ((WithTop.coe_le_coe.mpr ht).trans_lt (hl j))).2.2.2
  · filter_upwards [hRange,A.contacts_on_prefix G w x,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (upperEquation j i).lower_contact]
      with ω hr hc hs j i
    filter_upwards [hs j i,ae_restrict_mem measurableSet_Iic] with t ht htρ
    have hGap := (hc j t (htρ.trans (hCut j ω).1) i).1 ht
    cases hw : w.lower i with
    | none =>
      have he : (Z t ω).1 i = l := by simpa [twoRegularLowerContactGap,hw,sub_eq_zero] using hGap
      exact ((hI ((hr j t htρ).1 i)).1.ne he.symm).elim
    | some k =>
      exact ⟨k,rfl,by simpa [twoRegularLowerContactGap,hw,sub_eq_zero] using hGap⟩
  · filter_upwards [hRange,A.contacts_on_prefix G w x,
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (upperEquation j i).upper_contact]
      with ω hr hc hs j i
    filter_upwards [hs j i,ae_restrict_mem measurableSet_Iic] with t ht htρ
    have hGap := (hc j t (htρ.trans (hCut j ω).1) i).2 ht
    cases hw : w.upper i with
    | none =>
      have he : u = (Z t ω).1 i := by simpa [twoRegularUpperContactGap,hw,sub_eq_zero] using hGap
      exact ((hI ((hr j t htρ).1 i)).2.ne he.symm).elim
    | some k =>
      exact ⟨k,rfl,(by simpa [twoRegularUpperContactGap,hw,sub_eq_zero] using hGap :
        (Z t ω).2 k = (Z t ω).1 i).symm⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage.StageConstruction
