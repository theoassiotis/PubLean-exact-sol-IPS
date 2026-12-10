module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointDeathFaces
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! The genuine two-wall cutoff may be removed for continuous tests with
zero lower collision and absorbing endpoint traces. Compactness controls
the upper paths even if their pushes cease to have a finite limit at
lower death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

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
local notation "Idx" => (ι ⊕ Fin (n+1))
local notation "Xraw" => rawState F w δ x S
local notation "X" => state F w δ x S

/-- The full compact space-time box used for cutoff values. -/
def observationBox (l u : ℝ) (T : ℝ≥0) : Set (ℝ≥0 × (Idx → ℝ)) :=
  Icc 0 T ×ˢ univ.pi (fun _ => Icc l u)

omit [Fintype ι] in
theorem observationBox_isCompact (l u : ℝ) (T : ℝ≥0) :
    IsCompact (observationBox (ι := ι) (n := n) l u T) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem capped_state_mem_observationBox (T U : ℝ≥0) (hTU : T ≤ U) (j : ℕ) (ω : Ω) :
    (min T (κ j ω), Xraw j (min T (κ j ω)) ω) ∈ observationBox l u U := by
  let r := min T (κ j ω)
  have hm := rawState_mem F w δ x S j ω r (min_le_right _ _)
  refine ⟨⟨zero_le, (min_le_left _ _).trans hTU⟩,mem_univ_pi.mpr ?_⟩
  intro i
  cases i with
  | inl i => exact hm.1 i
  | inr k => exact Ioo_subset_Icc_self ((E k).inside j (hm.2 k))

def cutoffTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  Q (min T (κ j ω)) (Xraw j (min T (κ j ω)) ω)

def killedTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  if (T : WithTop ℝ≥0) < τ ω then Q T (X T ω) else 0

local notation "cut" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.cutoffTest F w δ x S)
local notation "kill" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointStage.killedTest F w δ x S)

variable (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ) (hδ0 : Tendsto δ atTop (𝓝 0))
  (hGap : ∀ j (k : Fin n), 2*δ j ≤ y k.succ-y k.castSucc)
  (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ DualInterlacingClock.stageClock F (δ j) j ω → ∀ i,
    rawX F w δ x S j t ω i = path F w δ x S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w δ x S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w δ x S t ω i)

include hδ hδm hGap hPatch in
theorem cutoffTest_eventually_eq_of_live :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0),
      (T : WithTop ℝ≥0) < τ ω →
      (fun j => cut Q T j ω) =ᶠ[atTop] fun _ => kill Q T ω := by
  filter_upwards [DualInterlacingClock.stageClock_ae_monotone F δ hδ hδm hGap,
    rawState_eq_state F w δ x S hPatch] with ω hm he Q T hT
  obtain ⟨j,hj⟩ := (DualInterlacingClock.lt_lifetime_iff F δ ω T).mp hT
  filter_upwards [eventually_ge_atTop j] with k hk
  have hk' : T ≤ κ k ω := hj.le.trans (hm hk)
  simp only [cutoffTest,killedTest,min_eq_left hk',ite_eq_left hT,he k T hk']

include hδ hδm hδ0 hGap in
/-- The compact cutoff contribution vanishes on the exact dead event.
Only the lower row needs a limit. For the upper row every subsequence
has a further compact subsequence. -/
theorem cutoffTest_tendsto_zero_of_dead
    (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (uncurry Q) (observationBox l u U))
    (hZero : ∀ q ∈ observationBox l u U,
      (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = l ∨ q.2 (.inr k) = u) → uncurry Q q = 0) :
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => cut Q T j ω) atTop (𝓝 0) := by
  filter_upwards [capped_cutoff_death_faces F δ hlu R hNull hδ hδm hδ0 hGap T] with ω hD hDead
  obtain ⟨d,_,_,_,hDeath⟩ := hD hDead
  let c (j : ℕ) : ℝ≥0 × (Idx → ℝ) := (min T (κ j ω), Xraw j (min T (κ j ω)) ω)
  have hMem (j : ℕ) : c j ∈ observationBox l u U :=
    capped_state_mem_observationBox F w δ x S T U hTU j ω
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨v,hV,m,hm,hM⟩ := (observationBox_isCompact (ι := ι) (n := n) l u U).tendsto_subseq
    (x := c ∘ z) (fun i => hMem (z i))
  have hSub : Tendsto (fun i => c (z (m i))) atTop (𝓝 v) := hM
  have hNm : Tendsto (z ∘ m) atTop atTop := hz.comp hm.tendsto_atTop
  have hCoord (k : Fin (n+1)) :
      Tendsto (fun j => (c (z (m j))).2 (.inr k)) atTop (𝓝 (v.2 (.inr k))) :=
    (((continuous_apply (Sum.inr k : Idx)).comp continuous_snd).tendsto v).comp hSub
  have hFace : (¬ Function.Injective (fun k : Fin (n+1) => v.2 (.inr k)) ∨
      ∃ k : Fin (n+1), v.2 (.inr k) = l ∨ v.2 (.inr k) = u) := by
    rcases hDeath with ⟨g,hg,_,hG⟩ | ⟨k,hL⟩ | ⟨k,hU⟩
    · left
      have heq (k : Fin (n+1)) : v.2 (.inr k) = g k := by
        have h := ((continuous_apply k).tendsto g).comp (hG.comp hNm)
        exact tendsto_nhds_unique (hCoord k) h
      exact fun h => hg (fun i j hij => h ((heq i).trans (hij.trans (heq j).symm)))
    · exact Or.inr ⟨k, Or.inl (tendsto_nhds_unique (hCoord k) (hL.comp hNm))⟩
    · exact Or.inr ⟨k, Or.inr (tendsto_nhds_unique (hCoord k) (hU.comp hNm))⟩
  have hLimit := (hQ v hV).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
      (Eventually.of_forall fun i => hMem (z (m i))))
  rw [hZero v hV hFace] at hLimit
  exact ⟨m,hLimit⟩

include hδ hδm hδ0 hGap hPatch in
/-- All compact cutoff zero-increment identities pass to strict survival
on the actual two-wall joint process. -/
theorem killedTest_setIntegral_increment_zero
    (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A₀ : Set Ω)
    (hQ : ContinuousOn (uncurry Q) (observationBox l u t))
    (hZero : ∀ q ∈ observationBox l u t,
      (¬ Function.Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = l ∨ q.2 (.inr k) = u) → uncurry Q q = 0)
    (hMean : ∀ j, Integrable (fun ω => cut Q t j ω-cut Q s j ω) P ∧
      (∫ ω in A₀, cut Q t j ω-cut Q s j ω ∂P) = 0) :
    Integrable (fun ω => kill Q t ω-kill Q s ω) P ∧
      (∫ ω in A₀, kill Q t ω-kill Q s ω ∂P) = 0 := by
  have hv (r : ℝ≥0) (hr : r ≤ t) :
      ∀ᵐ ω ∂P, Tendsto (fun j => cut Q r j ω) atTop (𝓝 (kill Q r ω)) := by
    filter_upwards [cutoffTest_eventually_eq_of_live F w δ x S hδ hδm hGap hPatch,
      cutoffTest_tendsto_zero_of_dead F w δ x S hδ hδm hδ0 hGap hlu R hNull Q r t hr hQ hZero]
      with ω hLive hDead
    by_cases h : (r : WithTop ℝ≥0) < τ ω
    · exact tendsto_const_nhds.congr' (hLive Q r h).symm
    · simpa only [killedTest,ite_eq_right h] using hDead h
  obtain ⟨M,hM⟩ := (observationBox_isCompact (ι := ι) (n := n) l u t).exists_bound_of_continuousOn hQ
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (cut Q t) (cut Q s) (kill Q t) (kill Q s)
    (fun _ => M + M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => ?_) (hv t le_rfl) (hv s hst) (fun j => (hMean j).2)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact hM _ (capped_state_mem_observationBox F w δ x S t t le_rfl j ω)
  · exact hM _ (capped_state_mem_observationBox F w δ x S s t hst j ω)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
