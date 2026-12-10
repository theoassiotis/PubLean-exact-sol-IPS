module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperAlternating

/-! The actual first closed collision of the independent reflected
reference paths is an original-filtration stopping time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Actual first collision, obtained as the supremum of the literal
closed-hit clocks with increasing finite time caps. -/
def reflectedFirstCollisionTime (X : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j : ℕ, (cappedCollisionTime X (scalarInteriorHorizon j) ω : WithTop ℝ≥0)

theorem lt_reflectedFirstCollisionTime_iff_of_continuous
    (X : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) (hXc : Continuous (fun r => X r ω)) :
    (t : WithTop ℝ≥0) < reflectedFirstCollisionTime X ω ↔ ω ∉ collisionEvent X t := by
  rw [reflectedFirstCollisionTime,lt_iSup_iff]
  constructor
  · rintro ⟨j,hj⟩ ⟨s,hs,hColl⟩
    exact hColl (injective_before_cappedCollisionTime X (scalarInteriorHorizon j) ω
      (hs.trans_lt (WithTop.coe_lt_coe.mp hj)))
  · intro hLive
    obtain ⟨j,hj⟩ := exists_nat_ge t
    refine ⟨j,WithTop.coe_lt_coe.mpr ?_⟩
    by_contra! h
    have ht : t < scalarInteriorHorizon j := hj.trans_lt (lt_add_one _)
    have hc := boundedClosedExitTime_touch (fun r ω => collisionSensor (X r ω))
      (scalarInteriorHorizon j) ω (continuous_collisionSensor.comp hXc) (h.trans_lt ht)
    exact hLive ⟨_,h,(collisionSensor_nonpos_iff _).mp hc⟩

/-- On a common continuous-path event the exact raw collision clock
tests absence of collision throughout the closed observation prefix. -/
theorem ae_lt_reflectedFirstCollisionTime_iff
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < reflectedFirstCollisionTime X ω ↔ ω ∉ collisionEvent X t :=
  hXc.mono fun ω hω t => lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hω

/-- The raw collision clock is a stopping time on a basis whose null
sets already belong to the initial sigma-algebra. -/
theorem reflectedFirstCollisionTime_isStoppingTime
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) :
    IsStoppingTime ℱ (reflectedFirstCollisionTime X) := by
  intro t
  let good : Set Ω := {ω | Continuous (fun r => X r ω)}
  let S : Set Ω := {ω | reflectedFirstCollisionTime X ω ≤ (t : WithTop ℝ≥0)}
  let g (r : ℝ≥0) (ω : Ω) := collisionSensor (X r ω)
  let D := closedPrefixEvent g t
  have hN : P goodᶜ = 0 := ae_iff.mp hXc
  have hGood : MeasurableSet[ℱ t] good :=
    ((ℱ.mono (zero_le : 0 ≤ t)) _ (hNull _ hN)).of_compl
  have hD : MeasurableSet[ℱ t] D :=
    closedPrefixEvent_measurable ℱ g
      (fun r => continuous_collisionSensor.comp_stronglyMeasurable (hXa r)) t
  have hSplit : S = (D ∩ good) ∪ (S ∩ goodᶜ) := by
    ext ω
    by_cases hω : ω ∈ good
    · have hC : Continuous (fun r => X r ω) := hω
      have h1 := lt_reflectedFirstCollisionTime_iff_of_continuous X t ω hC
      have h2 : ω ∈ D ↔ ω ∈ collisionEvent X t := by
        change ω ∈ closedPrefixEvent g t ↔ _
        rw [closedPrefixEvent_iff g t ω (continuous_collisionSensor.comp hC)]
        simp only [collisionEvent,mem_ofPred_eq,g,collisionSensor_nonpos_iff]
      have hS : ω ∈ S ↔ ω ∈ D := by
        change reflectedFirstCollisionTime X ω ≤ (t : WithTop ℝ≥0) ↔ ω ∈ D
        rw [← not_lt,h1,not_not,h2]
      simp only [mem_union,mem_inter_iff,mem_compl_iff,hω,and_true,not_true_eq_false,
        and_false,or_false,hS]
    · simp only [mem_union,mem_inter_iff,mem_compl_iff,hω,and_false,not_false_eq_true,
        and_true,false_or]
  change MeasurableSet[ℱ t] S
  rw [hSplit]
  exact (hD.inter hGood).union
    ((ℱ.mono (zero_le : 0 ≤ t)) _ (hNull _ (measure_mono_null inter_subset_right hN)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
