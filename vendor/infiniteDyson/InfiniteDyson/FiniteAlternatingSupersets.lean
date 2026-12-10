module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! The exact finite Boolean-lattice coefficient used in marked-measure and
principal-minor inclusion–exclusion. -/

@[expose] public section
open scoped BigOperators Classical
namespace InfiniteDyson

/-- The alternating sum over supersets is the indicator of the full set. -/
theorem sum_alternating_supersets_int {ℓ : Type*} (U T : Finset ℓ) (hT : T ⊆ U) :
    (∑ S ∈ U.powerset with T ⊆ S, (-1 : ℤ) ^ (U.card - S.card)) =
      if T = U then 1 else 0 := by
  have hsum : (∑ S ∈ U.powerset with T ⊆ S, (-1 : ℤ) ^ (U.card - S.card)) =
      ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card := by
    apply Finset.sum_bij (fun S _ => U \ S)
    · intro S hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (Finset.mem_filter.mp hS).2)
    · intro S hS S' hS' he
      have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hs' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
      have hh := congrArg (fun R => U \ R) he
      simpa only [Finset.sdiff_sdiff_eq_self hs, Finset.sdiff_sdiff_eq_self hs'] using hh
    · intro R hR
      have hr := Finset.mem_powerset.mp hR
      have hrU : R ⊆ U := hr.trans Finset.sdiff_subset
      refine ⟨U \ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hrU⟩
      intro j hj
      exact Finset.mem_sdiff.mpr ⟨hT hj, fun hjR => (Finset.mem_sdiff.mp (hr hjR)).2 hj⟩
    · intro S hS
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  rw [hsum, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  exact propext ⟨fun h => Finset.Subset.antisymm hT (Finset.sdiff_eq_empty_iff_subset.mp h),
    fun h => by rw [h]; exact Finset.sdiff_self U⟩

theorem sum_alternating_supersets_real {ℓ : Type*} (U T : Finset ℓ) (hT : T ⊆ U) :
    (∑ S ∈ U.powerset with T ⊆ S, (-1 : ℝ) ^ (U.card - S.card)) =
      if T = U then 1 else 0 := by
  exact_mod_cast sum_alternating_supersets_int U T hT

end InfiniteDyson
