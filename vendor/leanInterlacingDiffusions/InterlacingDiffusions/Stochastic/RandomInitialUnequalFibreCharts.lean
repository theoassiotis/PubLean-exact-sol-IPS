module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibre
public import InterlacingDiffusions.Stochastic.RandomInitialDualTraceGeometry

/-! One deterministic interior hull contains the entire unequal initial
fibre. The three nested chart families needed for the actual moving-wall
construction are obtained from any given scalar interior exhaustion. -/

@[expose] public section
noncomputable section
open Set
namespace InterlacingDiffusions

namespace ScalarInteriorExhaustion

variable {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)

/-- Reindex by a monotone cofinal sequence of deterministic chart indices. -/
def reindex (κ : ℕ → ℕ) (hκ : Monotone κ) (hcofinal : ∀ j, j ≤ κ j) :
    ScalarInteriorExhaustion I c where
  lower j := E.lower (κ j)
  upper j := E.upper (κ j)
  lower_antitone := fun _ _ h => E.lower_antitone (hκ h)
  upper_monotone := fun _ _ h => E.upper_monotone (hκ h)
  lower_initial j := E.lower_initial (κ j)
  upper_initial j := E.upper_initial (κ j)
  inside j := E.inside (κ j)
  covers y hy := by
    obtain ⟨j, hj⟩ := E.covers y hy
    exact ⟨j, (E.lower_antitone (hcofinal j)).trans_lt hj.1,
      hj.2.trans_le (E.upper_monotone (hcofinal j))⟩

/-- Every closed chart is strictly inside the corresponding open chart of
a second exhaustion of the same interval. -/
theorem exists_strictly_padded :
    ∃ D : ScalarInteriorExhaustion I c, ∀ j,
      D.lower j < E.lower j ∧ E.upper j < D.upper j := by
  have hBounds (j : ℕ) : ∃ k, ∀ m, k ≤ m →
      Icc (E.lower j) (E.upper j) ⊆ Ioo (E.lower m) (E.upper m) :=
    E.eventually_contains_compact isCompact_Icc (E.inside j)
  choose k hk using hBounds
  let κ := fun j : ℕ => max j ((Finset.range (j+1)).sup k)
  have hκ : Monotone κ := fun _ _ h =>
    max_le_max h (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1)))
  have hcofinal (j : ℕ) : j ≤ κ j := le_max_left _ _
  refine ⟨E.reindex κ hκ hcofinal, fun j => ?_⟩
  have hle : E.lower j ≤ E.upper j := ((E.lower_initial j).trans (E.upper_initial j)).le
  have hIndex : k j ≤ κ j := (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
    (le_max_right _ _)
  exact ⟨(hk j (κ j) hIndex ⟨le_rfl,hle⟩).1,
    (hk j (κ j) hIndex ⟨hle,le_rfl⟩).2⟩

end ScalarInteriorExhaustion

namespace Stochastic

variable {n : ℕ} {I : Set ℝ} {c : ℝ}

/-- One set of localizations for fixed strict X and the entire strict
unequal fibre. The dual charts supply the Y paths, the inner charts give
the X exit clocks, and the outer charts give auxiliary wall padding. -/
structure UnequalInitialCharts (x : interiorStrictChamber I (n+1)) (c : ℝ) where
  dual : ScalarInteriorExhaustion I c
  inner : ScalarInteriorExhaustion I c
  outer : ScalarInteriorExhaustion I c
  initial_hull : Icc (x.val 0) (x.val (Fin.last n)) ⊆ Ioo (dual.lower 0) (dual.upper 0)
  dual_padding : ∀ j, inner.lower j < dual.lower j ∧ dual.upper j < inner.upper j
  outer_padding : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j

variable {x : interiorStrictChamber I (n+1)}

theorem exists_unequalInitialCharts (hConn : OrdConnected I) (E : ScalarInteriorExhaustion I c)
    (x : interiorStrictChamber I (n+1)) : Nonempty (UnequalInitialCharts x c) := by
  obtain ⟨dual,hHull⟩ := E.exists_with_initial_compact isCompact_Icc
    (hConn.out (x.property.2 0) (x.property.2 (Fin.last n)))
  obtain ⟨inner,hInner⟩ := dual.exists_strictly_padded
  obtain ⟨outer,hOuter⟩ := inner.exists_strictly_padded
  exact ⟨⟨dual,inner,outer,hHull,hInner,hOuter⟩⟩

namespace UnequalInitialCharts

variable (D : UnequalInitialCharts x c)

theorem dual_contains_hull (j : ℕ) :
    Icc (x.val 0) (x.val (Fin.last n)) ⊆ Ioo (D.dual.lower j) (D.dual.upper j) :=
  D.initial_hull.trans (Ioo_subset_Ioo (D.dual.lower_antitone (Nat.zero_le j))
    (D.dual.upper_monotone (Nat.zero_le j)))

theorem dual_in_inner (j : ℕ) :
    Icc (D.dual.lower j) (D.dual.upper j) ⊆ Ioo (D.inner.lower j) (D.inner.upper j) :=
  fun _ h => ⟨(D.dual_padding j).1.trans_le h.1,h.2.trans_lt (D.dual_padding j).2⟩

theorem upper_mem_inner (j : ℕ) (i : Fin (n+1)) :
    x.val i ∈ Ioo (D.inner.lower j) (D.inner.upper j) :=
  D.dual_in_inner j (Ioo_subset_Icc_self (D.dual_contains_hull j
    ⟨x.property.1.monotone (Fin.zero_le i),x.property.1.monotone (Fin.le_last i)⟩))

theorem lower_mem_dual (j : ℕ) (y : StrictUnequalInitialFibre x) (i : Fin n) :
    y.val i ∈ Ioo (D.dual.lower j) (D.dual.upper j) :=
  D.dual_contains_hull j (y.hull i)

end UnequalInitialCharts
end Stochastic
end InterlacingDiffusions
