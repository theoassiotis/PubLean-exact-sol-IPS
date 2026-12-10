module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedContact
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerConditionalTransition
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! The live observation and conditional killed block law of the actual
reflected construction with a random lower start. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory CompactlySupported
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {nx n : ℕ} [Nonempty (Fin nx)]
  (B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {I : Set ℝ}
  {y : Ω → Fin (n+1) → ℝ} {cY : ℝ} {E : ScalarInteriorExhaustion I cY}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I)
  (outer inner : ScalarInteriorExhaustion I cY)
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun r => Real.sqrt (2*a r)) b
    (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower (RandomInitialDualClock.prefixes G) w outer j) (upper (RandomInitialDualClock.prefixes G) w outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => clock F w x outer inner S
local notation "τ" => lifetime F w x outer inner S
local notation "raw" => rawState B hB ℱ hBa hind F w x outer S
local notation "X" => path F w x outer S
local notation "Y" => RandomInitialDualClock.path G

/-- The actual random-start pair, observed in physical coordinates. -/
def observation (t : ℝ≥0) (ω : Ω) : (Fin nx → ℝ) × (Fin (n+1) → ℝ) :=
  (X t ω,Y t ω)

local notation "Z" => observation B hB ℱ hBa hind G w x outer S

theorem observation_initial (ω : Ω) : Z 0 ω = (fun i => (x i).val,y ω) := by
  exact Prod.ext (path_initial F w x outer S ω) (RandomInitialDualClock.path_initial G ω)

theorem observation_adapted : StronglyAdapted ℱ Z := fun t =>
  (path_adapted F w x outer S t).prodMk (RandomInitialDualClock.path_adapted G t)

theorem observation_measurable (t : ℝ≥0) : Measurable (Z t) :=
  ((observation_adapted B hB ℱ hBa hind G w x outer S t).mono (ℱ.le t)).measurable

theorem liveObservation_adapted {D : Set ((Fin nx → ℝ) × (Fin (n+1) → ℝ))}
    (hD : MeasurableSet D) (z₀ : D) (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) := by
  let U := fun _ : ℝ≥0 => Z t
  have h := @liveCarrierPath_measurable Ω _ (ℱ t) _ D hD z₀ U
    (fun _ => (observation_adapted B hB ℱ hBa hind G w x outer S t).measurable) t
  have he : liveCarrierPath z₀ U t = liveCarrierPath z₀ Z t := by
    funext ω
    by_cases hm : Z t ω ∈ D
    · have hm' : Z (t:ℝ).toNNReal ω ∈ D := by simpa only [Real.toNNReal_coe] using hm
      apply Subtype.ext
      rw [liveCarrierPath_coe_of_mem z₀ U t ω hm,liveCarrierPath_coe_of_mem z₀ Z t ω hm',
        Real.toNNReal_coe]
    · have hm' : Z (t:ℝ).toNNReal ω ∉ D := by simpa only [Real.toNNReal_coe] using hm
      unfold liveCarrierPath
      rw [dite_eq_right hm,dite_eq_right hm']
  exact he ▸ h

theorem measurableSet_lt_lifetime (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
  have h := (lifetime_isStoppingTime F w x outer inner S) t
  simpa only [Set.compl_ofPred, not_le] using (ℱ.le t _ h).compl

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t,
  t ≤ clock (RandomInitialDualClock.prefixes G) w x outer inner S j ω → ∀ i,
    rawX (RandomInitialDualClock.prefixes G) w x outer S j t ω i =
      path (RandomInitialDualClock.prefixes G) w x outer S t ω i)

include hPatch in
theorem rawState_eq_observation :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → raw j t ω = Sum.elim (Z t ω).1 (Z t ω).2 := by
  filter_upwards [hPatch,RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hx hy j t ht
  funext i
  cases i with
  | inl i => exact hx j t ht i
  | inr i =>
      exact (congrFun (hy j t ((ht.trans (clock_le_wall F w x outer inner S j ω)).trans
        (RandomInitialDualClock.stageClock_le_physical F j ω))) i).symm

include hPatch in
theorem observation_continuousAt_before_lifetime :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun u => Z u ω) t := by
  filter_upwards [hPatch,RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hx hy t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x outer inner S ω t).mp ht
  have hC := ((S j).continuous ω).prodMk (RandomInitialDualClock.raw_continuous F j ω)
  apply hC.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hj] with u hu
  have hYc := (hu.le.trans (clock_le_wall F w x outer inner S j ω)).trans
    (RandomInitialDualClock.stageClock_le_physical F j ω)
  exact Prod.ext (funext fun i => (hx j u hu.le i).symm) (hy j u hYc)

/-- The actual Y wall bounds each X coordinate on the common cutoff. -/
theorem weak_movingWalls_through_clock (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ κ j ω) :
    (∀ i k, w.lower i = some k →
      RandomInitialDualClock.raw F j t ω k ≤ rawX F w x outer S j t ω i) ∧
    (∀ i k, w.upper i = some k →
      rawX F w x outer S j t ω i ≤ RandomInitialDualClock.raw F j t ω k) := by
  have hY := ht.trans (clock_le_wall F w x outer inner S j ω)
  have hT := hY.trans (RandomInitialDualClock.stageClock_le_horizon F j ω)
  have hRaw := RandomInitialDualClock.walls_eq_raw F j ω hY
  constructor
  · intro i k hik
    have hB := ((S j).bounds i ω t).1
    simpa only [rawX,min_eq_left hT,lower,InterlacingWallIndices.wall,hik,
      RandomInitialDualClock.wallPath_apply,hRaw] using hB
  · intro i k hik
    have hB := ((S j).bounds i ω t).2
    simpa only [rawX,min_eq_left hT,upper,InterlacingWallIndices.wall,hik,
      RandomInitialDualClock.wallPath_apply,hRaw] using hB

variable (hy : ∀ ω, StrictMono (y ω))
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hPatch hy hXIn hYIn in
theorem observation_mem_live
    (weak : Set ((Fin nx → ℝ) × (Fin (n+1) → ℝ)))
    (hWeak : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k ≤ u i) →
      (∀ i k, w.upper i = some k → u i ≤ v k) → (u,v) ∈ weak) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ interlacingLiveSet weak I I := by
  filter_upwards [hPatch,RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hx hY t ht
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x outer inner S ω t).mp ht
  have hYc := hj.le.trans (clock_le_wall F w x outer inner S j ω)
  have hYeq := hY j t (hYc.trans (RandomInitialDualClock.stageClock_le_physical F j ω))
  have hXeq : rawX F w x outer S j t ω = X t ω := funext (hx j t hj.le)
  have hStart : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j) :=
    fun j ω i => (G i).initial_mem j ω
  obtain ⟨hL,hU⟩ := weak_movingWalls_through_clock B hB ℱ hBa hind G w x outer inner S j ω hj.le
  have hI := rawState_mem_inner B hB ℱ hBa hind F w x outer inner S hy hStart hXIn hYIn j ω t hj.le
  change (X t ω,Y t ω) ∈ interlacingLiveSet weak I I
  rw [hYeq,← hXeq]
  refine ⟨hWeak _ _ hL hU,?_,fun i => inner.inside j (hI (.inl i)),fun i => inner.inside j (hI (.inr i))⟩
  rw [← RandomInitialDualClock.walls_eq_raw F j ω hYc]
  exact RandomInitialDualClock.walls_strictMono F j ω t (hy ω) (hStart j ω)

include hPatch hy hPad hYIn in
/-- Strict merged rank at each positive observation on the live event.
This uses the compact contact theorem on the original stochastic equations. -/
theorem ae_strict_sourceRank_before_lifetime
    (R : ScalarDiffusionRegularOn a b I)
    (hInd : ∀ i k, IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
    {t : ℝ≥0} (ht : 0 < t)
    {m : ℕ} (rnk : Fin m ≃ Fin nx ⊕ Fin (n+1))
    (hRank : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ),
      (∀ i k, w.lower i = some k → v k < u i) →
      (∀ i k, w.upper i = some k → u i < v k) → StrictMono (Sum.elim u v ∘ rnk)) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → StrictMono (Sum.elim (Z t ω).1 (Z t ω).2 ∘ rnk) := by
  have hstage (j : ℕ) := ae_strict_movingWalls_of_regular F w outer inner R hPad hYIn hy
    (fun j ω i => (G i).initial_mem j ω) hInd j (S j) (κ j)
    (Eventually.of_forall (clock_le_wall F w x outer inner S j)) ht
  filter_upwards [ae_all_iff.mpr hstage,hPatch,RandomInitialDualClock.path_eq_raw_on_common_prefix G]
    with ω hs hx hy' hLive
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x outer inner S ω t).mp hLive
  have hYc := hj.le.trans (clock_le_wall F w x outer inner S j ω)
  have hYeq := hy' j t (hYc.trans (RandomInitialDualClock.stageClock_le_physical F j ω))
  have hXeq : rawX F w x outer S j t ω = X t ω := funext (hx j t hj.le)
  change StrictMono (Sum.elim (X t ω) (Y t ω) ∘ rnk)
  rw [hYeq,← hXeq]
  exact hRank _ _ (hs j hj.le).1 (hs j hj.le).2

section Backward
variable {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {v : ℝ} (hv : v ∈ I)

variable (hMono : ∀ᵐ ω ∂P, Monotone (fun j =>
    clock (RandomInitialDualClock.prefixes G) w x outer inner S j ω))
  (hFace : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
    ¬ (t : WithTop ℝ≥0) < lifetime (RandomInitialDualClock.prefixes G) w x outer inner S ω →
    FellerBlockDeathFace a b I c k v (fun j =>
      rawState B hB ℱ hBa hind (RandomInitialDualClock.prefixes G) w x outer S j
        (min t (clock (RandomInitialDualClock.prefixes G) w x outer inner S j ω)) ω))

include hPatch hy hXIn hPad hYIn hMono hFace hv in
/-- The conditional compact mean needed to identify the random-start killed
transition, with the original time-zero coordinates retained. -/
theorem rankedCompactConditionalMean
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin (n+1))
    {s t : ℝ≥0} (hst : s ≤ t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    ActualRankedCompactConditionalMean (Q₀ := P) F₀ G₀ R hNull hc hk r Z τ s t A₀ := by
  intro K hK hKI f _ ε hε
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let ranks (i : Fin nx) (j : Fin (n+1)) :=
    flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  have hRank : ∀ i j, ranks i j ∈ Icc 0 1 := by
    intro i j
    unfold ranks flowRankShift
    split <;> norm_num
  exact actual_killed_block_setIntegral_increment_zero F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x
    outer inner S hy (fun j ω i => (G i).initial_mem j ω) hXIn hPad hYIn hv hLower hUpper
    hcross hjoint (rankedCompactTerminalMeasure K) ranks hRank
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun i => rankedCompactTerminalCoord_continuous hKI (r.symm (.inl i)))
    (fun j => rankedCompactTerminalCoord_continuous hKI (r.symm (.inr j)))
    (fun z => f z.val) (f.continuous.comp continuous_subtype_val)
    ((t:ℝ) + ε) s t hst (lt_add_of_pos_right _ hε) A₀ hA₀ Z
    (rawState_eq_observation B hB ℱ hBa hind G w x outer inner S hPatch)
    hMono (fun u _ => hFace u)

include hPatch hy hXIn hPad hYIn hMono hFace hv in
/-- The conditional compact mean needed to identify the random-start killed
transition, with the original time-zero coordinates retained. -/
theorem rankedCompactConditionalMean_of_both_primalN
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin (n+1))
    {s t : ℝ≥0} (hst : s ≤ t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    ActualRankedCompactConditionalMean (Q₀ := P) F₀ G₀ R hNull hc hk r Z τ s t A₀ := by
  intro K hK hKI f _ ε hε
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let ranks (i : Fin nx) (j : Fin (n+1)) :=
    flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  have hRank : ∀ i j, ranks i j ∈ Icc 0 1 := by
    intro i j
    unfold ranks flowRankShift
    split <;> norm_num
  exact actual_killed_block_setIntegral_increment_zero_of_endpoint_regime F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x
    outer inner S hy (fun j ω i => (G i).initial_mem j ω) hXIn hPad hYIn hv (Or.inr hLower) (Or.inr ⟨hLower,hUpper⟩)
    hcross hjoint (rankedCompactTerminalMeasure K) ranks hRank
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun i => rankedCompactTerminalCoord_continuous hKI (r.symm (.inl i)))
    (fun j => rankedCompactTerminalCoord_continuous hKI (r.symm (.inr j)))
    (fun z => f z.val) (f.continuous.comp continuous_subtype_val)
    ((t:ℝ) + ε) s t hst (lt_add_of_pos_right _ hε) A₀ hA₀ Z
    (rawState_eq_observation B hB ℱ hBa hind G w x outer inner S hPatch)
    hMono (fun u _ => hFace u)

end Backward

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
