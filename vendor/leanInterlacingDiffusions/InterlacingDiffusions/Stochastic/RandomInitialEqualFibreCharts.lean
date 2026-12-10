module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibre
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts

/-! Countable initial localization for the actual equal-size fibre. Each
initial branch is pasted with a deterministic strict fallback elsewhere,
so it can use the same probability space and the same Brownian drivers. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace InterlacingDiffusions

namespace ScalarInteriorExhaustion

variable {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)

def shift (k : ℕ) : ScalarInteriorExhaustion I c :=
  E.reindex (fun j => k+j) (fun _ _ h => Nat.add_le_add_left h k) (fun j => Nat.le_add_left j k)

end ScalarInteriorExhaustion

namespace Stochastic

variable {I : Set ℝ} {n : ℕ} {c : ℝ} {x : interiorStrictChamber I n}

namespace StrictEqualInitialFibre

variable (E : ScalarInteriorExhaustion I c)

/-- Membership of the entire initial lower row in one open scalar chart. -/
def fits (z : StrictEqualInitialFibre x) (j : ℕ) : Prop :=
  ∀ i, z.lowerState i ∈ Ioo (E.lower j) (E.upper j)

theorem exists_fits (z : StrictEqualInitialFibre x) : ∃ j, fits E z j := by
  obtain ⟨j,hj⟩ := E.eventually_contains_compact (Set.finite_range z.lowerState).isCompact
    (Set.range_subset_iff.mpr z.lower_mem_interval)
  exact ⟨j, fun i => hj j le_rfl (mem_range_self i)⟩

/-- First chart containing the entire actual initial lower row. -/
def chartIndex (z : StrictEqualInitialFibre x) : ℕ := by
  classical
  exact Nat.find (exists_fits E z)

theorem chartIndex_fits (z : StrictEqualInitialFibre x) : fits E z (chartIndex E z) := by
  classical
  exact Nat.find_spec (exists_fits E z)

theorem chartIndex_measurable : Measurable (chartIndex E : StrictEqualInitialFibre x → ℕ) := by
  classical
  apply measurable_find (exists_fits E)
  intro j
  have hSet : {z : StrictEqualInitialFibre x | fits E z j} =
      ⋂ i : Fin n, (fun z : StrictEqualInitialFibre x => z.lowerState i) ⁻¹' Ioo (E.lower j) (E.upper j) := by
    ext z
    simp only [fits, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hSet]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
    ((measurable_pi_apply i).comp lowerState_measurable)

end StrictEqualInitialFibre

/-- Deterministic common charts. The base contains X and a strict fallback;
the actual initial Y may lie in any of the countably many shifted charts. -/
structure EqualInitialCharts (fallback : StrictEqualInitialFibre x) (c : ℝ) where
  dual : ScalarInteriorExhaustion I c
  inner : ScalarInteriorExhaustion I c
  outer : ScalarInteriorExhaustion I c
  upper_mem : ∀ i, x.val i ∈ Ioo (dual.lower 0) (dual.upper 0)
  fallback_mem : StrictEqualInitialFibre.fits dual fallback 0
  dual_padding : ∀ j, inner.lower j < dual.lower j ∧ dual.upper j < inner.upper j
  outer_padding : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j

theorem exists_equalInitialCharts (E : ScalarInteriorExhaustion I c) (fallback : StrictEqualInitialFibre x) :
    Nonempty (EqualInitialCharts fallback c) := by
  let K := range x.val ∪ range fallback.lowerState
  have hK : IsCompact K := ((Set.finite_range x.val).union (Set.finite_range fallback.lowerState)).isCompact
  have hKI : K ⊆ I := union_subset (range_subset_iff.mpr x.property.2)
    (range_subset_iff.mpr fallback.lower_mem_interval)
  obtain ⟨dual,hHull⟩ := E.exists_with_initial_compact hK hKI
  obtain ⟨inner,hInner⟩ := dual.exists_strictly_padded
  obtain ⟨outer,hOuter⟩ := inner.exists_strictly_padded
  exact ⟨⟨dual,inner,outer,fun i => hHull (Or.inl (mem_range_self i)),
    fun i => hHull (Or.inr (mem_range_self i)),hInner,hOuter⟩⟩

namespace EqualInitialCharts

variable {fallback : StrictEqualInitialFibre x} (D : EqualInitialCharts fallback c)

/-- The branch bounds are strictly padded at every index. -/
theorem dual_in_inner (k j : ℕ) :
    Icc ((D.dual.shift k).lower j) ((D.dual.shift k).upper j) ⊆
      Ioo ((D.inner.shift k).lower j) ((D.inner.shift k).upper j) :=
  fun _ h => ⟨(D.dual_padding (k+j)).1.trans_le h.1,h.2.trans_lt (D.dual_padding (k+j)).2⟩

theorem branch_outer_padding (k j : ℕ) :
    (D.outer.shift k).lower j < (D.inner.shift k).lower j ∧
      (D.inner.shift k).upper j < (D.outer.shift k).upper j :=
  D.outer_padding (k+j)

theorem upper_mem_inner (k j : ℕ) (i : Fin n) :
    x.val i ∈ Ioo ((D.inner.shift k).lower j) ((D.inner.shift k).upper j) := by
  apply D.dual_in_inner k j
  apply Ioo_subset_Icc_self
  exact Ioo_subset_Ioo (D.dual.lower_antitone (Nat.zero_le (k+j)))
    (D.dual.upper_monotone (Nat.zero_le (k+j))) (D.upper_mem i)

variable {Ω : Type*}

/-- Branch k keeps the actual sample only on its own initial chart event;
off the event it uses the strict fallback valid in every shifted chart. -/
def branch (Y : Ω → StrictEqualInitialFibre x) (k : ℕ) (ω : Ω) : StrictEqualInitialFibre x :=
  if StrictEqualInitialFibre.chartIndex D.dual (Y ω) = k then Y ω else fallback

theorem branch_eq_of_index (Y : Ω → StrictEqualInitialFibre x) (ω : Ω) :
    D.branch Y (StrictEqualInitialFibre.chartIndex D.dual (Y ω)) ω = Y ω := by
  simp only [branch, ite_true]

theorem branch_measurable {mΩ : MeasurableSpace Ω}
    {Y : Ω → StrictEqualInitialFibre x} (hY : Measurable Y) (k : ℕ) :
    Measurable (D.branch Y k) := by
  have hIdx : Measurable (fun ω => StrictEqualInitialFibre.chartIndex D.dual (Y ω)) :=
    (StrictEqualInitialFibre.chartIndex_measurable D.dual).comp hY
  exact Measurable.ite (measurableSet_eq_fun hIdx measurable_const) hY measurable_const

theorem branch_contains (Y : Ω → StrictEqualInitialFibre x) (k j : ℕ) (ω : Ω) (i : Fin n) :
    (D.branch Y k ω).lowerState i ∈ Ioo ((D.dual.shift k).lower j) ((D.dual.shift k).upper j) := by
  by_cases hk : StrictEqualInitialFibre.chartIndex D.dual (Y ω) = k
  · have hi := StrictEqualInitialFibre.chartIndex_fits D.dual (Y ω) i
    rw [hk] at hi
    rw [branch, ite_eq_left hk]
    exact Ioo_subset_Ioo (D.dual.lower_antitone (Nat.le_add_right k j))
      (D.dual.upper_monotone (Nat.le_add_right k j)) hi
  · rw [branch, ite_eq_right hk]
    exact Ioo_subset_Ioo (D.dual.lower_antitone (Nat.zero_le (k+j)))
      (D.dual.upper_monotone (Nat.zero_le (k+j))) (D.fallback_mem i)

end EqualInitialCharts
end Stochastic
end InterlacingDiffusions
