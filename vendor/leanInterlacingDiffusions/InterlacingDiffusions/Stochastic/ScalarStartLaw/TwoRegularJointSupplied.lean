module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRegulators
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedLowerComparison

/-! A supplied original two-wall SDER on the same Brownian basis
agrees with the constructed paths through the genuine lower lifetime. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw

/-- One actual upper stopping prefix with the original physical or
ranked contact support on each side. -/
structure SuppliedTwoRegularRankedReflectedPrefix {Ω ι κ : Type*} [LT κ]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (w : InterlacingWallIndices ι κ) (l u : ℝ)
    (X : ℝ≥0 → Ω → ι → ℝ) (Y : ℝ≥0 → Ω → κ → ℝ) (r : Ω → ℝ≥0) where
  lower : ι → Ω → C(ℝ≥0,ℝ)
  upper : ι → Ω → C(ℝ≥0,ℝ)
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lower i) (upper i) r
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (equation i).path t ω = X t ω i
  lower_support : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).lowerPush ω).measure.restrict (Iic (r ω)),
    (w.lower i = none ∧ X t ω i = l) ∨
      ∃ k, w.lower i = some k ∧ X t ω i = Y t ω k
  upper_support : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂((equation i).upperPush ω).measure.restrict (Iic (r ω)),
    (w.upper i = none ∧ X t ω i = u) ∨
      ∃ k, w.upper i = some k ∧ X t ω i = Y t ω k

section StageComparison

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w x)

local notation "κ" => (fun j => DualInterlacingClock.stageClock F (A.delta j) j)
local notation "q" => (fun j => DualInterlacingClock.stageSensor F (A.delta j) j)
local notation "lo" => lower F w A.delta
local notation "hi" => upper F w A.delta

/-- Both actual individual pushes and the supplied upper state agree
up to each genuine lower compact clock. -/
theorem StageConstruction.supplied_ranked_prefix_agreement
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (j : ℕ) {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
    (U : SuppliedTwoRegularRankedReflectedPrefix P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b w l u X Y (κ j))
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, Y t ω = DualInterlacingClock.raw F j t ω)
    (hInitial : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i)
    (hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, X t ω i ∈ Icc l u)
    (hInc : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      (∀ i k, w.lower i = some k → Y t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ Y t ω k)) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i,
      rawX F w A.delta x A.prefixes j t ω i = X t ω i ∧
        ((A.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((A.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
  obtain ⟨K,hbC,_,hN⟩ := exists_closed_coefficients R hlu Dl Du Lb hb
  have hClock (ω : Ω) : κ j ω = boundedClosedExitTime (q j) (scalarInteriorHorizon j) ω :=
    DualInterlacingClock.stageClock_eq_boundedClosedExitTime F _ j ω
  have hClockFn : κ j = boundedClosedExitTime (q j) (scalarInteriorHorizon j) := funext hClock
  have hl (i : ι) : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → lo j i ω t ≤ (U.equation i).path t ω := by
    filter_upwards [hY,hDom,hInc,U.path_eq] with ω hYω hD hI hX t ht
    rw [hX t ht i]
    cases hw : w.lower i with
    | none =>
      simpa only [lower,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply] using (hD t ht i).1
    | some k =>
      simpa only [lower,InterlacingWallIndices.wall,hw,DualInterlacingClock.wallPath_apply,
        DualInterlacingClock.walls_eq_raw F _ j ω ht,hYω t ht] using (hI t ht).1 i k hw
  have hu (i : ι) : ∀ᵐ ω ∂P, ∀ t, t ≤ κ j ω → (U.equation i).path t ω ≤ hi j i ω t := by
    filter_upwards [hY,hDom,hInc,U.path_eq] with ω hYω hD hI hX t ht
    rw [hX t ht i]
    cases hw : w.upper i with
    | none =>
      simpa only [upper,InterlacingWallIndices.wall,hw,ContinuousMap.const_apply] using (hD t ht i).2
    | some k =>
      simpa only [upper,InterlacingWallIndices.wall,hw,DualInterlacingClock.wallPath_apply,
        DualInterlacingClock.walls_eq_raw F _ j ω ht,hYω t ht] using (hI t ht).2 i k hw
  have hL (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).lowerPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = lo j i ω t := by
    filter_upwards [U.lower_support i,hY,U.path_eq] with ω hs hYω hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    rcases h with ⟨hn,he⟩ | ⟨k,hk,he⟩
    · simpa only [lower,InterlacingWallIndices.wall,hn,ContinuousMap.const_apply] using he
    · simpa only [lower,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,
        DualInterlacingClock.walls_eq_raw F _ j ω ht,hYω t ht] using he
  have hU (i : ι) : ∀ᵐ ω ∂P, ∀ᵐ t ∂((U.equation i).upperPush ω).measure.restrict (Iic (κ j ω)),
      (U.equation i).path t ω = hi j i ω t := by
    filter_upwards [U.upper_support i,hY,U.path_eq] with ω hs hYω hX
    filter_upwards [hs,ae_restrict_mem measurableSet_Iic] with t h ht
    rw [hX t ht i]
    rcases h with ⟨hn,he⟩ | ⟨k,hk,he⟩
    · simpa only [upper,InterlacingWallIndices.wall,hn,ContinuousMap.const_apply] using he
    · simpa only [upper,InterlacingWallIndices.wall,hk,DualInterlacingClock.wallPath_apply,
        DualInterlacingClock.walls_eq_raw F _ j ω ht,hYω t ht] using he
  have hEq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      rawX F w A.delta x A.prefixes j t ω i = (U.equation i).path t ω ∧
        ((A.prefixes j).equation i).lowerPush ω t = (U.equation i).lowerPush ω t ∧
        ((A.prefixes j).equation i).upperPush ω t = (U.equation i).upperPush ω t := by
    let d := boundedClosedExitTime (q j) (scalarInteriorHorizon j)
    let S := ((A.prefixes j).equation i).restrictPrefix d
      (Eventually.of_forall fun ω => boundedClosedExitTime_le _ _ ω)
      (lo j i) (hi j i) (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let V := (U.equation i).restrictPrefixWithSupport d (Eventually.of_forall fun ω => (hClock ω).ge)
      (lo j i) (hi j i)
      (by simpa only [d,← hClockFn] using hl i) (by simpa only [d,← hClockFn] using hu i)
      (by simpa only [d,← hClockFn] using hL i) (by simpa only [d,← hClockFn] using hU i)
    have hVD : ∀ᵐ ω ∂P, ∀ t ≤ d ω, V.path t ω ∈ Icc l u := by
      filter_upwards [hDom,U.path_eq] with ω hD hX t ht
      have htk : t ≤ κ j ω := ht.trans (hClock ω).ge
      change (U.equation i).path t ω ∈ Icc l u
      rw [hX t htk i]
      exact hD t htk i
    have h₀ : S.path 0 =ᵐ[P] V.path 0 := by
      filter_upwards [hInitial,U.path_eq] with ω hInit hX
      change ((A.prefixes j).equation i).path 0 ω = (U.equation i).path 0 ω
      rw [(A.prefixes j).initial i ω,hX 0 bot_le i,hInit i]
    have h := S.path_push_unique_of_contact V
      (DualInterlacingClock.stageSensor_adapted F (A.delta j) j)
      (Eventually.of_forall (DualInterlacingClock.stageSensor_continuous F (A.delta j) j))
      scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv)
      (Eventually.of_forall fun ω t _ => (A.prefixes j).domain i ω t) hVD Lb hbC h₀
      (Eventually.of_forall fun ω t _ => lower_lt_upper F w A.delta hlu A.delta_pos A.gap j ω t i)
    exact h.mono fun ω hω t ht => hω t (ht.trans (hClock ω).le)
  filter_upwards [ae_all_iff.mpr hEq,U.path_eq] with ω h hX t ht i
  exact ⟨(h i t ht).1.trans (hX t ht i),(h i t ht).2⟩

end StageComparison

/-- Original local equations of a supplied pair with the two physical
reflecting primal endpoints and the strict lower killing time. -/
structure SuppliedTwoRegularPredeathSystem {Ω ι : Type*} {n : ℕ}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) (w : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → ℝ) (y : Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → ι → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] fun _ => y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ Ioo l u) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  upper_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ∀ i, upper t ω i ∈ Icc l u
  ranked_incidence : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i k, w.lower i = some k → lower t ω k ≤ upper t ω i) ∧
    (∀ i k, w.upper i = some k → upper t ω i ≤ lower t ω k)
  lower_death : ∀ᵐ ω ∂P, ∀ d : ℝ≥0, lifetime ω = (d : WithTop ℝ≥0) →
    0 < d ∧ IsLowerDeathTrace (Ioo l u) (fun t => lower t ω) d
  lower_prefix : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ V : ∀ i, UnreflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i))
      (hind (.inr i)) (fun z => Real.sqrt (2*a z)) (fun z => deriv a z-b z) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (V i).path t ω = lower t ω i
  upper_prefix : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedTwoRegularRankedReflectedPrefix P (fun i => B (.inl i))
      (fun i => hB (.inl i)) ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      (fun z => Real.sqrt (2*a z)) b w l u upper lower r)

section PairComparison

variable {Ω ι : Type*} [Fintype ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {x : ι → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedTwoRegularPredeathSystem P B hB ℱ hBa hind a b l u w x y)

omit [Fintype ι] in
/-- Observe the supplied pair in the determinant's row order. -/
def SuppliedTwoRegularPredeathSystem.observation (t : ℝ≥0) (ω : Ω) : (ι ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (S.upper t ω) (S.lower t ω)

variable {E : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (A : StageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F w x)

local notation "κ" => (fun j => DualInterlacingClock.stageClock F (A.delta j) j)
local notation "τ" => (DualInterlacingClock.lifetime F A.delta)

include S in
/-- Compare the supplied pair through every lower cutoff and hence
throughout its live lifetime, once the autonomous lower equations agree. -/
theorem supplied_predeath_agreement_of_lower_stages
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hLife : S.lifetime =ᵐ[P] τ)
    (hLower : ∀ j, ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = DualInterlacingClock.raw F j t ω) :
    S.lifetime =ᵐ[P] τ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        S.observation t ω = state F w A.delta x A.prefixes t ω := by
  refine ⟨hLife,?_⟩
  have hA (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω,
      S.observation t ω = rawState F w A.delta x A.prefixes j t ω := by
    obtain ⟨V⟩ := S.upper_prefix (κ j) (DualInterlacingClock.stageClock_isStoppingTime F _ j)
      ⟨scalarInteriorHorizon j,DualInterlacingClock.stageClock_le_horizon F _ j⟩
      ((hLower j).mono fun _ h => h.1)
    have hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ j ω, ∀ i, S.upper t ω i ∈ Icc l u := by
      filter_upwards [S.upper_live,hLower j] with ω hU hL t ht
      exact hU t ((WithTop.coe_le_coe.mpr ht).trans_lt hL.1)
    have hInc := (S.ranked_incidence.and (hLower j)).mono
      (fun ω h t ht => h.1 t ((WithTop.coe_le_coe.mpr ht).trans_lt h.2.1))
    have hEq := StageConstruction.supplied_ranked_prefix_agreement F w x A R hlu Dl Du Lb hb
      j V ((hLower j).mono fun _ h => h.2) S.upper_initial hDom hInc
    filter_upwards [hEq,hLower j] with ω he hL t ht
    change Sum.elim (S.upper t ω) (S.lower t ω) =
      Sum.elim (rawX F w A.delta x A.prefixes j t ω) (DualInterlacingClock.raw F j t ω)
    rw [hL.2 t ht]
    exact congrArg (fun z => Sum.elim z (DualInterlacingClock.raw F j t ω))
      (funext fun i => (he t ht i).1.symm)
  filter_upwards [ae_all_iff.mpr hA,rawState_eq_state F w A.delta x A.prefixes A.patch] with ω hA hEQ t hT
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F A.delta ω t).mp hT
  exact (hA j t hj.le).trans (hEQ j t hj.le)

end PairComparison

section CommonReference

open OneWallRegularTwoLevelStage (recenterLowerExhaustion suppliedFixedLower_agrees_before_death)

variable {Ω ι : Type*} [Fintype ι] {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {x : ι → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedTwoRegularPredeathSystem P B hB ℱ hBa hind a b l u w x y)

local notation "J" => Ioo l u

/-- Construct a reference from the same Brownian drivers and compare both
supplied rows and the lower killing time. The lower comparison uses the
checked common-chart Yamada–Watanabe theorem. -/
theorem SuppliedTwoRegularPredeathSystem.exists_reference_agreement
    (R : ScalarDiffusionRegularOn a b J) (hlu : l < u)
    (Dl : ScalarRegularEndpointLimits a b J l)
    (Du : ScalarRegularEndpointLimits a b J u)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (Lb Ly : ℝ≥0) (hb : LipschitzOnWith Lb b J)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) J)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hN : ∀ v ∈ J, ∀ z ∈ J, v ≠ z →
      (Real.sqrt (a v)-Real.sqrt (a z))^2 ≤ ρ |v-z|)
    (hy : StrictMono y) (hyI : ∀ j, y j ∈ J) (hx : ∀ i, x i ∈ Icc l u)
    (hL₀ : ∀ i j, w.lower i = some j → y j ≤ x i)
    (hU₀ : ∀ i j, w.upper i = some j → x i ≤ y j) :
    ∃ E : ∀ j, ScalarInteriorExhaustion J (y j),
      ∃ F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
        a (fun r => deriv a r-b r) (E j),
      ∃ A : StageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
        (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F w x,
      S.lifetime =ᵐ[P] DualInterlacingClock.lifetime F A.delta ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < DualInterlacingClock.lifetime F A.delta ω →
          S.observation t ω = state F w A.delta x A.prefixes t ω := by
  obtain ⟨D₀⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected (hyI 0)
  obtain ⟨D,hRange⟩ := D₀.exists_with_initial_compact (Set.finite_range y).isCompact
    (Set.range_subset_iff.mpr hyI)
  have hD (j : Fin (n+1)) : y j ∈ Ioo (D.lower 0) (D.upper 0) := hRange ⟨j,rfl⟩
  let E (j : Fin (n+1)) := recenterLowerExhaustion D (hD j)
  let F (j : Fin (n+1)) := (ScalarWeakLaw.exists_regular_family_for_exhaustion
    (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j)) (fun N _ hN => hNull N hN) R.dual (E j)).some
  obtain ⟨A⟩ := exists_stageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    F w x R hlu Dl Du hNull Lb hb hy hx hL₀ hU₀
  obtain ⟨hLife,hLower⟩ := suppliedFixedLower_agrees_before_death D hD F A.delta
    hy A.delta_pos A.delta_zero A.gap S.lower S.lower_adapted S.lifetime S.lifetime_isStoppingTime
    S.lower_initial (fun N _ hN => hNull N hN) S.lower_live S.lower_death S.lower_prefix Ly hyb hρ hN
  exact ⟨E,F,A,supplied_predeath_agreement_of_lower_stages S F A R hlu Dl Du Lb hb hLife hLower⟩

end CommonReference

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
