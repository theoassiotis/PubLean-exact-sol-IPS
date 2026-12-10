module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierClock
public import LaguerreEvolution.Internal.ClosedExitClockControl
import Mathlib.Tactic

/-! Actual bounded closed stopping prefixes before the literal first barrier
collision in §3.1 (32). Positive sensor thresholds are removed along increasing
time caps. No deterministic positive initial gap is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*}
local instance (N : ℕ) : Fintype (BarrierRow N) := Fintype.ofFinite _

/-- The empty barrier set has sensor1; otherwise this vanishes exactly when
one of the literal internal rows has a collision. -/
def gtBarrierCollisionSensor (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ n : BarrierRow N, collisionSensor (X n.val t ω)

theorem gtBarrierCollisionSensor_nonneg
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ gtBarrierCollisionSensor X N t ω := by
  classical
  exact Finset.prod_nonneg fun n _ => sq_nonneg _

theorem gtBarrierCollisionSensor_pos_iff
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 < gtBarrierCollisionSensor X N t ω ↔
      ∀ n : BarrierRow N, Function.Injective (X n.val t ω) := by
  classical
  constructor
  · intro h n
    have hn : collisionSensor (X n.val t ω) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (ne_of_gt h)) n (Finset.mem_univ _)
    exact (collisionSensor_pos_iff _).mp
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
  · intro h
    exact Finset.prod_pos fun n _ => (collisionSensor_pos_iff _).mpr (h n)

theorem gtBarrierCollisionSensor_continuous
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω)) :
    Continuous (fun t => gtBarrierCollisionSensor X N t ω) := by
  classical
  exact continuous_finsetProd _ fun n _ => continuous_collisionSensor.comp (hC n)

/-- Closed-prefix positivity is exactly the literal pre-collision event. -/
theorem lt_gtFirstBarrierCollisionTime_iff_sensor
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω)) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω ↔
      ∀ s ≤ t, 0 < gtBarrierCollisionSensor X N s ω := by
  constructor
  · intro h s hs
    apply (gtBarrierCollisionSensor_pos_iff X N s ω).mpr
    intro n
    have ht := h.trans_le (iInf_le (fun n : BarrierRow N =>
      reflectedFirstCollisionTime (X n.val) ω) n)
    have hn := (lt_reflectedFirstCollisionTime_iff_of_continuous (X n.val) t ω (hC n)).mp ht
    by_contra hi
    exact hn ⟨s,hs,hi⟩
  · intro h
    have hn (n : BarrierRow N) : (t : WithTop ℝ≥0) < reflectedFirstCollisionTime (X n.val) ω := by
      apply (lt_reflectedFirstCollisionTime_iff_of_continuous (X n.val) t ω (hC n)).mpr
      rintro ⟨s,hs,hi⟩
      exact hi ((gtBarrierCollisionSensor_pos_iff X N s ω).mp (h s hs) n)
    cases isEmpty_or_nonempty (BarrierRow N) with
    | inl hE =>
        let _ := hE
        simpa [gtFirstBarrierCollisionTime] using WithTop.coe_lt_top t
    | inr hN =>
        let _ := hN
        let clock (n : BarrierRow N) := reflectedFirstCollisionTime (X n.val) ω
        obtain ⟨n,_,hmin⟩ := Set.exists_min_image (Set.univ : Set (BarrierRow N)) clock
          Set.finite_univ Set.univ_nonempty
        exact (hn n).trans_le (le_iInf fun k => hmin k trivial)

/-- The actual bounded closed prefix; a small initial sensor can give cutoff0. -/
def gtBarrierPrefixStop (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (N j : ℕ) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (fun t ω => gtBarrierCollisionSensor X N t ω - 1/(j+1 : ℝ))
    (j+1 : ℝ≥0) ω

theorem gtBarrierPrefixStop_le_cap
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N j : ℕ) (ω : Ω) :
    gtBarrierPrefixStop X N j ω ≤ (j+1 : ℝ≥0) := boundedClosedExitTime_le _ _ _

private theorem exit_mono_sensor (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (h : ∀ t, f t ω ≤ g t ω) : boundedClosedExitTime f T ω ≤ boundedClosedExitTime g T ω := by
  apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
  intro r hr
  rcases hr with ⟨hr,hg⟩ | hr
  · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hr,(h r).trans hg⟩)
  · rw [mem_singleton_iff.mp hr]
    exact boundedClosedExitTime_le _ _ _

theorem gtBarrierPrefixStop_monotone
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω) :
    Monotone (fun j => gtBarrierPrefixStop X N j ω) := by
  intro i j hij
  have he : 1/(j+1 : ℝ) ≤ 1/(i+1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  exact (exit_mono_sensor _ _ (i+1) ω (fun t => by linarith only [he])).trans
    (boundedClosedExitTime_mono _ (i+1) (j+1) (by exact_mod_cast Nat.add_le_add_right hij 1) ω)

/-- Every closed prefix is strictly before the true barrier collision, even
when the initial random gap is too small for its positive threshold. -/
theorem gtBarrierPrefixStop_lt_collision
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N j : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω))
    (hInit : ∀ n : BarrierRow N, Function.Injective (X n.val 0 ω)) :
    (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω := by
  have hf := gtBarrierCollisionSensor_continuous X N ω hC
  have h0 := (gtBarrierCollisionSensor_pos_iff X N 0 ω).mpr hInit
  apply (lt_gtFirstBarrierCollisionTime_iff_sensor X N ω hC _).mpr
  by_cases hq : 0 ≤ gtBarrierCollisionSensor X N 0 ω-1/(j+1 : ℝ)
  · intro s hs
    have hp := closedExit_sensor_nonneg_through
      (fun t ω => gtBarrierCollisionSensor X N t ω-1/(j+1 : ℝ)) (j+1) ω
      (hf.sub continuous_const) hq s hs
    have he : (0 : ℝ) < 1/(j+1 : ℝ) := by positivity
    linarith only [hp,he]
  · have hz : gtBarrierPrefixStop X N j ω = 0 := by
      apply le_antisymm _ bot_le
      apply csInf_le ⟨0,fun _ _ => bot_le⟩
      exact Or.inl ⟨bot_le,le_of_lt (lt_of_not_ge hq)⟩
    intro s hs
    have hs0 : s=0 := le_antisymm (hz ▸ hs) bot_le
    simpa only [hs0] using h0

/-- Positive thresholds and increasing deterministic caps exhaust every
closed prefix strictly before the literal barrier collision. -/
theorem gtBarrierPrefixStop_eventually_gt
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω))
    (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) :
    ∀ᶠ j : ℕ in atTop, t < gtBarrierPrefixStop X N j ω := by
  have hf := gtBarrierCollisionSensor_continuous X N ω hC
  have hp := (lt_gtFirstBarrierCollisionTime_iff_sensor X N ω hC t).mp ht
  obtain ⟨δ,hδ,hd⟩ := isCompact_Icc.exists_forall_le' hf.continuousOn
    (fun s hs => hp s hs.2)
  have he : ∀ᶠ j : ℕ in atTop, 1/(j+1 : ℝ) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  obtain ⟨k,hk⟩ := exists_nat_gt t
  filter_upwards [he,eventually_ge_atTop k] with j hj hkj
  have hcap : t < (j+1 : ℝ≥0) :=
    hk.trans_le (by exact_mod_cast (show k ≤ j+1 from hkj.trans (Nat.le_succ j)))
  by_contra! hs
  have hhit := boundedClosedExitTime_touch
    (fun r ω => gtBarrierCollisionSensor X N r ω-1/(j+1 : ℝ)) (j+1) ω
    (hf.sub continuous_const) (hs.trans_lt hcap)
  have hlow := hd (gtBarrierPrefixStop X N j ω) ⟨bot_le,hs⟩
  change gtBarrierCollisionSensor X N (gtBarrierPrefixStop X N j ω) ω-1/(j+1 : ℝ) ≤ 0 at hhit
  linarith only [hlow,hhit,hj]


/-- The actual increasing bounded clocks have supremum equal to the literal
barrier collision, including an infinite collision time. -/
theorem gtBarrierPrefixStop_iSup_eq_collision
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ) (ω : Ω)
    (hC : ∀ n : BarrierRow N, Continuous (fun t => X n.val t ω))
    (hInit : ∀ n : BarrierRow N, Function.Injective (X n.val 0 ω)) :
    (⨆ j, (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0)) =
      gtFirstBarrierCollisionTime X N ω := by
  apply le_antisymm (iSup_le fun j => (gtBarrierPrefixStop_lt_collision X N j ω hC hInit).le)
  by_contra! h
  obtain ⟨t,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← he] at h
  obtain ⟨j,hj⟩ := (gtBarrierPrefixStop_eventually_gt X N ω hC t h).exists
  have hu : (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
    (le_iSup (fun j => (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0)) j).trans_eq he.symm
  exact (not_lt_of_ge (WithTop.coe_le_coe.mp hu)) hj

section Measurable
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem gtBarrierCollisionSensor_adapted
    (ℱ : Filtration ℝ≥0 mΩ)
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val)) :
    StronglyAdapted ℱ (gtBarrierCollisionSensor X N) := by
  classical
  intro t
  have he : (∏ n : BarrierRow N, fun ω => collisionSensor (X n.val t ω)) =
      gtBarrierCollisionSensor X N t := by
    funext ω
    simp only [Finset.prod_apply,gtBarrierCollisionSensor]
  rw [← he]
  exact Finset.stronglyMeasurable_prod Finset.univ fun n _ =>
    continuous_collisionSensor.comp_stronglyMeasurable (hA n t)

/-- The unchanged raw closed-exit function is a genuine stopping time when
all null sets are already in the initial sigma algebra. -/
theorem gtBarrierPrefixStop_isStoppingTime
    (ℱ : Filtration ℝ≥0 mΩ)
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N j : ℕ)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val))
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => X n.val t ω))
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z) :
    IsStoppingTime ℱ (fun ω => (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0)) := by
  intro t
  let f := fun t ω => gtBarrierCollisionSensor X N t ω-1/(j+1 : ℝ)
  have hfa : StronglyAdapted ℱ f :=
    fun t => (gtBarrierCollisionSensor_adapted ℱ X N hA t).sub stronglyMeasurable_const
  by_cases ht : t < (j+1 : ℝ≥0)
  · let good : Set Ω := {ω | Continuous (fun r => f r ω)}
    let S : Set Ω := {ω | (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    let D := closedPrefixEvent f t
    have hc : ∀ᵐ ω ∂μ, ω ∈ good := (ae_all_iff.mpr hC).mono fun ω hω =>
      (gtBarrierCollisionSensor_continuous X N ω hω).sub continuous_const
    have hN : μ goodᶜ=0 := ae_iff.mp hc
    have hG : MeasurableSet[ℱ t] good :=
      ((ℱ.mono (zero_le : 0≤t)) _ (hNull _ hN)).of_compl
    have hD : MeasurableSet[ℱ t] D := closedPrefixEvent_measurable ℱ f hfa t
    have hSplit : S=(D∩good)∪(S∩goodᶜ) := by
      ext ω
      by_cases hω : ω ∈ good
      · have he : ω ∈ S ↔ ω ∈ D := by
          change (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ _
          rw [WithTop.coe_le_coe]
          exact boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous f _ t ht ω hω
        simp only [mem_union,mem_inter_iff,mem_compl_iff,hω,and_true,not_true_eq_false,and_false,or_false,he]
      · simp only [mem_union,mem_inter_iff,mem_compl_iff,hω,and_false,not_false_eq_true,and_true,false_or]
    change MeasurableSet[ℱ t] S
    rw [hSplit]
    exact (hD.inter hG).union ((ℱ.mono (zero_le : 0≤t)) _
      (hNull _ (measure_mono_null inter_subset_right hN)))
  · have he : {ω | (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}=univ := by
      ext ω
      simp only [mem_ofPred_eq,mem_univ,iff_true,WithTop.coe_le_coe]
      exact (gtBarrierPrefixStop_le_cap X N j ω).trans (le_of_not_gt ht)
    rw [he]
    exact MeasurableSet.univ

/-- One full event supplies all strict predeath stops and their cofinality. -/
theorem ae_gtBarrierPrefixStop_strict_cofinal
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ)
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => X n.val t ω))
    (hInit : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, StrictMono (X n.val 0 ω)) :
    ∀ᵐ ω ∂μ,
      (∀ j, (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
        ∀ᶠ j : ℕ in atTop, t < gtBarrierPrefixStop X N j ω := by
  filter_upwards [ae_all_iff.mpr hC,ae_all_iff.mpr hInit] with ω hc hi
  exact ⟨fun j => gtBarrierPrefixStop_lt_collision X N j ω hc (fun n => (hi n).injective),
    fun t ht => gtBarrierPrefixStop_eventually_gt X N ω hc t ht⟩


/-- Constructed bounded stopping prefixes on one common full event. The
clock identity and strict inequality refer to the supplied literal array. -/
theorem gtBarrierPrefixStop_contract
    (ℱ : Filtration ℝ≥0 mΩ)
    (X : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ) (N : ℕ)
    (hA : ∀ n : BarrierRow N, StronglyAdapted ℱ (X n.val))
    (hC : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => X n.val t ω))
    (hInit : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, StrictMono (X n.val 0 ω))
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z) :
    (∀ j, IsStoppingTime ℱ (fun ω => (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0))) ∧
    (∀ j ω, gtBarrierPrefixStop X N j ω ≤ (j+1 : ℝ≥0)) ∧
    ∀ᵐ ω ∂μ,
      Monotone (fun j => gtBarrierPrefixStop X N j ω) ∧
      gtFirstBarrierCollisionTime X N ω = ⨆ j, (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) ∧
      (∀ j, (gtBarrierPrefixStop X N j ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
        ∀ᶠ j : ℕ in atTop, t < gtBarrierPrefixStop X N j ω := by
  refine ⟨fun j => gtBarrierPrefixStop_isStoppingTime ℱ X N j hA hC hNull,
    gtBarrierPrefixStop_le_cap X N,?_⟩
  filter_upwards [ae_all_iff.mpr hC,ae_all_iff.mpr hInit] with ω hc hi
  exact ⟨gtBarrierPrefixStop_monotone X N ω,
    (gtBarrierPrefixStop_iSup_eq_collision X N ω hc (fun n => (hi n).injective)).symm,
    fun j => gtBarrierPrefixStop_lt_collision X N j ω hc (fun n => (hi n).injective),
    fun t ht => gtBarrierPrefixStop_eventually_gt X N ω hc t ht⟩

end Measurable
end InterlacingDiffusions.Stochastic.ScalarStartLaw
