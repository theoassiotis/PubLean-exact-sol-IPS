module

public import InterlacingDiffusions.Stochastic.DualInterlacingStageGeometry

/-! Two nested deterministic coordinate exhaustions for constructing the X
stages. The inner chart encloses the actual frozen Y walls and the fixed X
starts. The outer chart supplies strictly wider artificial reflecting walls. -/

@[expose] public section
noncomputable section
open Set

namespace InterlacingDiffusions.Stochastic.DualInterlacingClock

private def cofinalIndex (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  max j ((Finset.range (j+1)).sup f)

private theorem cofinalIndex_mono (f : ℕ → ℕ) : Monotone (cofinalIndex f) := by
  intro i j hij
  exact max_le_max hij (Finset.sup_mono (Finset.range_subset_range.mpr (Nat.succ_le_succ hij)))

private theorem index_le_cofinalIndex (f : ℕ → ℕ) (j : ℕ) : j ≤ cofinalIndex f j :=
  le_max_left _ _

private theorem value_le_cofinalIndex (f : ℕ → ℕ) (j : ℕ) : f j ≤ cofinalIndex f j :=
  (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (le_max_right _ _)

private def cofinalReindex {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x)
    (f : ℕ → ℕ) : ScalarInteriorExhaustion I x where
  lower j := E.lower (cofinalIndex f j)
  upper j := E.upper (cofinalIndex f j)
  lower_antitone := E.lower_antitone.comp_monotone (cofinalIndex_mono f)
  upper_monotone := E.upper_monotone.comp (cofinalIndex_mono f)
  lower_initial j := E.lower_initial (cofinalIndex f j)
  upper_initial j := E.upper_initial (cofinalIndex f j)
  inside j := E.inside (cofinalIndex f j)
  covers z hz := by
    obtain ⟨j,hj⟩ := E.covers z hz
    exact ⟨j,ScalarStartLaw.stage_inside (index_le_cofinalIndex f j) hj⟩

private theorem exists_stage_enclosing_interval {I : Set ℝ} {x : ℝ}
    (E : ScalarInteriorExhaustion I x) {L U : ℝ} (hL : L ∈ I) (hU : U ∈ I) :
    ∃ k, L ∈ Ioo (E.lower k) (E.upper k) ∧ U ∈ Ioo (E.lower k) (E.upper k) := by
  obtain ⟨i,hi⟩ := E.covers L hL
  obtain ⟨j,hj⟩ := E.covers U hU
  exact ⟨max i j,ScalarStartLaw.stage_inside (le_max_left _ _) hi,
    ScalarStartLaw.stage_inside (le_max_right _ _) hj⟩

theorem exists_nested_stage_charts {n : ℕ} {I : Set ℝ} {y : Fin (n+1) → ℝ}
    (E : ∀ i, ScalarInteriorExhaustion I (y i)) {ι : Type*} [Fintype ι] (X₀ : ι → I) :
    ∃ inner outer : ScalarInteriorExhaustion I (y 0),
      (∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j) ∧
      (∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j)) ∧
      ∀ j i, (X₀ i).val ∈ Ioo (inner.lower j) (inner.upper j) := by
  let D := E 0
  choose L U hLU hI hY hX using exists_stage_outerChart E X₀
  choose s hs using fun j => exists_stage_enclosing_interval D
    (hI j ⟨le_rfl,(hLU j).le⟩) (hI j ⟨(hLU j).le,le_rfl⟩)
  let inner := cofinalReindex D s
  have hSmall (j : ℕ) : Icc (L j) (U j) ⊆ Ioo (inner.lower j) (inner.upper j) := by
    intro q hq
    have hL := ScalarStartLaw.stage_inside (value_le_cofinalIndex s j) (hs j).1
    have hU := ScalarStartLaw.stage_inside (value_le_cofinalIndex s j) (hs j).2
    exact ⟨hL.1.trans_le hq.1,hq.2.trans_lt hU.2⟩
  have hNon (j : ℕ) : inner.lower j ≤ inner.upper j :=
    ((inner.lower_initial j).trans (inner.upper_initial j)).le
  choose v hv using fun j => exists_stage_enclosing_interval D
    (inner.inside j ⟨le_rfl,hNon j⟩) (inner.inside j ⟨hNon j,le_rfl⟩)
  let outer := cofinalReindex D v
  refine ⟨inner,outer,?_,fun j i => (hY j i).trans (Ioo_subset_Icc_self.trans (hSmall j)),
    fun j i => hSmall j (Ioo_subset_Icc_self (hX j i))⟩
  intro j
  exact ⟨(ScalarStartLaw.stage_inside (value_le_cofinalIndex v j) (hv j).1).1,
    (ScalarStartLaw.stage_inside (value_le_cofinalIndex v j) (hv j).2).2⟩

end InterlacingDiffusions.Stochastic.DualInterlacingClock
