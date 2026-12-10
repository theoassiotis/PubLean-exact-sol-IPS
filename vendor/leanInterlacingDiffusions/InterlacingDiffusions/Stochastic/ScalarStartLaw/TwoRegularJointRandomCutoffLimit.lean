module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Random-start two-wall cutoff limits on the genuine lower clock.
At death a lower row vanishes at a true endpoint or two lower rows
coincide. Compactness is sufficient for the upper rows. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open TwoRegularJointStage (observationBox observationBox_isCompact)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {nx n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u c : ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G w x)

local notation "Idx" => Fin nx ⊕ Fin (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "κ" => RandomInitialDualClock.stageClock F
local notation "τ" => RandomInitialDualClock.lifetime G
local notation "Obs" => StageConstruction.observation G w x A
local notation "Zraw" => rawState G w x A.prefixes
local notation "cut" => cutoffTest G w x A.prefixes

/-- A live killed test of the actual patched rows. -/
def killedTest (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  if (T : WithTop ℝ≥0) < τ ω then Q T (Sum.elim (Obs T ω).1 (Obs T ω).2) else 0

local notation "kill" => (_root_.InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage.killedTest G w x A)

theorem StageConstruction.rawState_eq_state :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → Zraw j t ω = Sum.elim (Obs t ω).1 (Obs t ω).2 := by
  filter_upwards [A.patch,RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hX hY j t ht
  funext i
  cases i with
  | inl i => exact (hX j t ht i).1
  | inr k =>
      change (RandomInitialDualClock.equations F j k).path t ω = RandomInitialDualClock.path G t ω k
      rw [RandomInitialDualClock.equations_path]
      exact congrFun (hY j t (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω))).symm k

variable (hy : ∀ ω, StrictMono (y ω))
include hy

theorem capped_state_mem_observationBox (T U : ℝ≥0) (hTU : T ≤ U) (j : ℕ) (ω : Ω) :
    (min T (κ j ω),Zraw j (min T (κ j ω)) ω) ∈ observationBox l u U := by
  let r := min T (κ j ω)
  have hm := rawState_mem G w x A.prefixes hy j ω r (min_le_right _ _)
  refine ⟨⟨zero_le,(min_le_left _ _).trans hTU⟩,mem_univ_pi.mpr ?_⟩
  intro i
  cases i with
  | inl i => exact hm.1 i
  | inr k => exact Ioo_subset_Icc_self (E.inside j (hm.2 k))

theorem cutoffTest_eventually_eq_of_live :
    ∀ᵐ ω ∂P, ∀ (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T : ℝ≥0),
      (T : WithTop ℝ≥0) < τ ω →
      (fun j => cut Q T j ω) =ᶠ[atTop] fun _ => kill Q T ω := by
  filter_upwards [RandomInitialDualClock.stageClock_ae_monotone G hy,A.rawState_eq_state G w x]
    with ω hm he Q T hT
  obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω T).mp hT
  filter_upwards [eventually_ge_atTop j] with k hk
  have hk' : T ≤ κ k ω := hj.le.trans (hm hk)
  simp only [cutoffTest,killedTest,min_eq_left hk',ite_eq_left hT,he k T hk']

/-- The genuine lower cutoffs approach any finite strict death, with
either coincident limiting lower coordinates or a physical endpoint. -/
theorem capped_cutoff_death_faces (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (T : ℝ≥0) :
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    let Y (j : ℕ) (ω : Ω) := RandomInitialDualClock.raw F j (r j ω) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      ∃ d ≤ T, τ ω = (d : WithTop ℝ≥0) ∧ Tendsto (fun j => r j ω) atTop (𝓝 d) ∧
        ((∃ g : Fin (n+1) → ℝ, ¬ Injective g ∧ Tendsto (fun j => Y j ω) atTop (𝓝 g)) ∨
         (∃ k, Tendsto (fun j => Y j ω k) atTop (𝓝 l)) ∨
         (∃ k, Tendsto (fun j => Y j ω k) atTop (𝓝 u))) := by
  intro r Y
  have hEnds := ae_all_iff.mpr fun k => (G k).finite_lifetime_endpoint_boundary R.dual
  filter_upwards [RandomInitialDualClock.stageClock_ae_monotone G hy,
    RandomInitialDualClock.stageClock_strict_lt_lifetime G hy,
    RandomInitialDualClock.finite_death_cases G hy,RandomInitialDualClock.tendsto_raw_of_live_coordinate_subcutoff G,
    RandomInitialDualClock.tendsto_coordinate_endpoint_at_physical_death_of_subcutoff G R.dual,hEnds]
    with ω hMono hLt hDeaths hRaw hTerm hBoundary hDead
  obtain ⟨d,hdT,hd,hCase⟩ := hDeaths T hDead
  have hK : Tendsto (fun j => κ j ω) atTop (𝓝 d) := by
    apply tendsto_order.mpr
    refine ⟨?_,fun v hv => Eventually.of_forall fun j => ?_⟩
    · intro v hv
      obtain ⟨j,hj⟩ := (RandomInitialDualClock.lt_lifetime_iff G ω v).mp
        ((WithTop.coe_lt_coe.mpr hv).trans_eq hd.symm)
      exact (eventually_ge_atTop j).mono fun k hk => hj.trans_le (hMono hk)
    · exact (WithTop.coe_lt_coe.mp ((hLt j).trans_eq hd)).trans hv
  have hr (j : ℕ) : r j ω ≤ κ j ω := min_le_right _ _
  have hTr : Tendsto (fun j => r j ω) atTop (𝓝 d) := by
    simpa only [r,min_eq_right hdT] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T)).min hK
  refine ⟨d,hdT,hd,hTr,?_⟩
  rcases hCase with ⟨hPhys,hNo⟩ | ⟨i,hAt⟩
  · exact Or.inl ⟨_,hNo,hRaw d hPhys (fun j => r j ω) hr hTr⟩
  · obtain ⟨hCl,hOut⟩ := hBoundary i d hAt
    have hCon := hTerm d i hAt (fun j => r j ω) hr hTr
    obtain ⟨hL,hU⟩ := ScalarTwoRegularSiegmundFamily.physicalAbsorbingEndpoints_eq hlu
    rcases eq_endpoint_of_mem_interior_closure R.ordConnected hCl hOut with he | he
    · have h : Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (l : EReal)) := he.trans hL ▸ hCon
      exact Or.inr (Or.inl ⟨i,by simpa only [Function.comp_def,EReal.toReal_coe]
        using (EReal.tendsto_toReal (EReal.coe_ne_top l) (EReal.coe_ne_bot l)).comp h⟩)
    · have h : Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (u : EReal)) := he.trans hU ▸ hCon
      exact Or.inr (Or.inr ⟨i,by simpa only [Function.comp_def,EReal.toReal_coe]
        using (EReal.tendsto_toReal (EReal.coe_ne_top u) (EReal.coe_ne_bot u)).comp h⟩)

/-- The compact test converges to zero at either genuine lower death. -/
theorem cutoffTest_tendsto_zero_of_dead
    (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (T U : ℝ≥0) (hTU : T ≤ U)
    (hQ : ContinuousOn (uncurry Q) (observationBox l u U))
    (hZero : ∀ q ∈ observationBox l u U,
      (¬ Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = l ∨ q.2 (.inr k) = u) → uncurry Q q = 0) :
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => cut Q T j ω) atTop (𝓝 0) := by
  filter_upwards [capped_cutoff_death_faces G hy hlu R T] with ω hD hDead
  obtain ⟨d,_,_,_,hDeath⟩ := hD hDead
  let c (j : ℕ) : ℝ≥0 × (Idx → ℝ) := (min T (κ j ω),Zraw j (min T (κ j ω)) ω)
  have hMem (j : ℕ) : c j ∈ observationBox l u U :=
    capped_state_mem_observationBox G w x A hy T U hTU j ω
  have hRaw (j : ℕ) (k : Fin (n+1)) :
      (c j).2 (.inr k) = RandomInitialDualClock.raw F j (min T (κ j ω)) ω k := by
    change (RandomInitialDualClock.equations F j k).path (min T (κ j ω)) ω = _
    rw [RandomInitialDualClock.equations_path]
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨v,hV,m,hm,hM⟩ := (observationBox_isCompact (ι := Fin nx) (n := n) l u U).tendsto_subseq
    (x := c ∘ z) (fun i => hMem (z i))
  have hSub : Tendsto (fun i => c (z (m i))) atTop (𝓝 v) := hM
  have hNm : Tendsto (z ∘ m) atTop atTop := hz.comp hm.tendsto_atTop
  have hCoord (k : Fin (n+1)) :
      Tendsto (fun j => RandomInitialDualClock.raw F (z (m j)) (min T (κ (z (m j)) ω)) ω k)
        atTop (𝓝 (v.2 (.inr k))) := by
    have h := (((continuous_apply (Sum.inr k : Idx)).comp continuous_snd).tendsto v).comp hSub
    exact h.congr' (Eventually.of_forall fun j => hRaw (z (m j)) k)
  have hFace : (¬ Injective (fun k : Fin (n+1) => v.2 (.inr k)) ∨
      ∃ k : Fin (n+1), v.2 (.inr k) = l ∨ v.2 (.inr k) = u) := by
    rcases hDeath with ⟨g,hg,hG⟩ | ⟨k,hL⟩ | ⟨k,hU⟩
    · left
      have heq (k : Fin (n+1)) : v.2 (.inr k) = g k :=
        tendsto_nhds_unique (hCoord k) (((continuous_apply k).tendsto g).comp (hG.comp hNm))
      exact fun h => hg (fun i j hij => h ((heq i).trans (hij.trans (heq j).symm)))
    · exact Or.inr ⟨k,Or.inl (tendsto_nhds_unique (hCoord k) (hL.comp hNm))⟩
    · exact Or.inr ⟨k,Or.inr (tendsto_nhds_unique (hCoord k) (hU.comp hNm))⟩
  have hLimit := (hQ v hV).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSub
      (Eventually.of_forall fun i => hMem (z (m i))))
  rw [hZero v hV hFace] at hLimit
  exact ⟨m,hLimit⟩

/-- The actual compact stopped means pass to strict killing for the
random-start pair and each earlier event. -/
theorem killedTest_setIntegral_increment_zero
    (hlu : l < u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (Q : ℝ≥0 → (Idx → ℝ) → ℝ) (s t : ℝ≥0) (hst : s ≤ t) (A₀ : Set Ω)
    (hQ : ContinuousOn (uncurry Q) (observationBox l u t))
    (hZero : ∀ q ∈ observationBox l u t,
      (¬ Injective (fun k : Fin (n+1) => q.2 (.inr k)) ∨
        ∃ k : Fin (n+1), q.2 (.inr k) = l ∨ q.2 (.inr k) = u) → uncurry Q q = 0)
    (hMean : ∀ j, Integrable (fun ω => cut Q t j ω-cut Q s j ω) P ∧
      (∫ ω in A₀, cut Q t j ω-cut Q s j ω ∂P) = 0) :
    Integrable (fun ω => kill Q t ω-kill Q s ω) P ∧
      (∫ ω in A₀, kill Q t ω-kill Q s ω ∂P) = 0 := by
  have hv (r : ℝ≥0) (hr : r ≤ t) :
      ∀ᵐ ω ∂P, Tendsto (fun j => cut Q r j ω) atTop (𝓝 (kill Q r ω)) := by
    filter_upwards [cutoffTest_eventually_eq_of_live G w x A hy,
      cutoffTest_tendsto_zero_of_dead G w x A hy hlu R Q r t hr hQ hZero]
      with ω hLive hDead
    by_cases h : (r : WithTop ℝ≥0) < τ ω
    · exact tendsto_const_nhds.congr' (hLive Q r h).symm
    · simpa only [killedTest,ite_eq_right h] using hDead h
  obtain ⟨M,hM⟩ := (observationBox_isCompact (ι := Fin nx) (n := n) l u t).exists_bound_of_continuousOn hQ
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (cut Q t) (cut Q s) (kill Q t) (kill Q s)
    (fun _ => M + M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => ?_) (hv t le_rfl) (hv s hst) (fun j => (hMean j).2)
  exact (norm_sub_le _ _).trans (add_le_add
    (hM _ (capped_state_mem_observationBox G w x A hy t t le_rfl j ω))
    (hM _ (capped_state_mem_observationBox G w x A hy s t hst j ω)))

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
