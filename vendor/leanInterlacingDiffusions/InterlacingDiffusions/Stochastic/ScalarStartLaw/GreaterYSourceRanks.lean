module

public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Ranked walls for the source orientation with the larger autonomous row. -/

@[expose] public section

open Function

namespace InterlacingDiffusions.Stochastic.InterlacingWallIndices

/-- In the source `W^{n+1,n}` orientation, each X coordinate has both
adjacent Y walls. Neither exterior X coordinate uses a fixed wall. -/
def greaterY (n : ℕ) : InterlacingWallIndices (Fin n) (Fin (n+1)) where
  lower i := some i.castSucc
  upper i := some i.succ
  ordered i j k hl hu := by
    have hL : i.castSucc = j := Option.some.inj hl
    have hU : i.succ = k := Option.some.inj hu
    rw [← hL, ← hU]
    exact Fin.castSucc_lt_succ

@[simp] theorem greaterY_lower {n : ℕ} (i : Fin n) :
    (greaterY n).lower i = some i.castSucc := rfl

@[simp] theorem greaterY_upper {n : ℕ} (i : Fin n) :
    (greaterY n).upper i = some i.succ := rfl

theorem greaterY_weak_incidence_iff {n : ℕ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ} :
    greaterYInterlaces x y ↔
      (∀ i j, (greaterY n).lower i = some j → y j ≤ x i) ∧
        (∀ i j, (greaterY n).upper i = some j → x i ≤ y j) := by
  constructor
  · intro h
    exact ⟨fun i j hj => (Option.some.inj hj : i.castSucc = j) ▸ (h i).1,
      fun i j hj => (Option.some.inj hj : i.succ = j) ▸ (h i).2⟩
  · rintro ⟨hl,hu⟩ i
    exact ⟨hl i i.castSucc rfl,hu i i.succ rfl⟩

end InterlacingDiffusions.Stochastic.InterlacingWallIndices

namespace InterlacingDiffusions

/-- Physical weak greater-Y carrier with strict autonomous order. -/
abbrev GreaterYInitialLive (I : Set ℝ) (n : ℕ) :=
  ↥(interlacingLiveSet {p : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces p.1 p.2} I I)

/-- The merged source rank starts and ends in Y. -/
noncomputable def greaterYFlowRankEquiv (n : ℕ) : Fin (2 * n + 1) ≃ Fin n ⊕ Fin (n+1) :=
  (unequalFlowRankEquiv n).trans (Equiv.sumComm _ _)

private theorem greaterYFlowRank_eval {n : ℕ} (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) :
    Sum.elim x y ∘ greaterYFlowRankEquiv n = Sum.elim y x ∘ unequalFlowRankEquiv n := by
  funext i
  change Sum.elim x y (Sum.swap (unequalFlowRankEquiv n i)) =
    Sum.elim y x (unequalFlowRankEquiv n i)
  cases unequalFlowRankEquiv n i <;> rfl

theorem monotone_greaterYFlowRankEquiv {n : ℕ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
    (h : greaterYInterlaces x y) : Monotone (Sum.elim x y ∘ greaterYFlowRankEquiv n) := by
  rw [greaterYFlowRank_eval]
  exact monotone_unequalFlowRankEquiv (show unequalInterlaces y x from h)

theorem strictMono_greaterYFlowRankEquiv {n : ℕ} (x : Fin n → ℝ) (y : Fin (n+1) → ℝ)
    (h : ∀ i, y i.castSucc < x i ∧ x i < y i.succ) :
    StrictMono (Sum.elim x y ∘ greaterYFlowRankEquiv n) := by
  rw [greaterYFlowRank_eval]
  exact strictMono_unequalFlowRankEquiv y x h

/-- The upper-right indicator comes from the checked source order. -/
theorem greaterYFlowRankShift_upperRight {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    flowRankShift (fun k => ((greaterYFlowRankEquiv n).symm k).val) (.inl i) (.inr j) =
      if i.val < j.val then 1 else 0 := by
  change (if ((unequalFlowRankEquiv n).symm (.inr i)).val <
    ((unequalFlowRankEquiv n).symm (.inl j)).val then (1 : ℝ) else 0) = _
  have h : 2*i.val+1 < 2*j.val ↔ i.val < j.val := by omega
  simp only [unequalFlowRankEquiv_symm_val,unequalFlowRank,h]

/-- The lower row is ordered whenever the pair weakly interlaces. -/
theorem monotone_greaterYInterlaces_Y {n : ℕ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
    (h : greaterYInterlaces x y) : Monotone y := by
  cases n with
  | zero => intro i j hij; have hEq : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega); exact hEq ▸ le_rfl
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact (h i).1.trans (h i).2

end InterlacingDiffusions
