module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStages
public import InterlacingDiffusions.Kernel.TerminalInverseFibreRanks

/-! Source conventions for the genuine moving-wall indices and the
strict rank of the corresponding X/Y configuration. -/

@[expose] public section
noncomputable section
open Function

namespace InterlacingDiffusions.Stochastic.InterlacingWallIndices

def unequalLower {n : ℕ} (i : Fin (n+1)) : Option (Fin n) :=
  Fin.cases none some i

def unequalUpper {n : ℕ} (i : Fin (n+1)) : Option (Fin n) :=
  Fin.lastCases none some i

private lemma unequalLower_eq_some {n : ℕ} {i : Fin (n+1)} {j : Fin n}
    (h : unequalLower i = some j) : i = j.succ := by
  refine Fin.cases ?_ (fun k => ?_) i h
  · simp [unequalLower]
  · simp only [unequalLower,Fin.cases_succ,Option.some.injEq]
    exact fun he => congrArg Fin.succ he

private lemma unequalUpper_eq_some {n : ℕ} {i : Fin (n+1)} {j : Fin n}
    (h : unequalUpper i = some j) : i = j.castSucc := by
  refine Fin.lastCases ?_ (fun k => ?_) i h
  · simp [unequalUpper]
  · simp only [unequalUpper,Fin.lastCases_castSucc,Option.some.injEq]
    exact fun he => congrArg Fin.castSucc he

/-- Unequal source order. X₁ has no genuine lower wall and Xₙ₊₁ has
no genuine upper wall. Each Y coordinate lies between the adjacent X slots. -/
def unequal (n : ℕ) : InterlacingWallIndices (Fin (n+1)) (Fin n) where
  lower := unequalLower
  upper := unequalUpper
  ordered i j k hL hU := by
    have h := congrArg Fin.val ((unequalLower_eq_some hL).symm.trans (unequalUpper_eq_some hU))
    simp only [Fin.val_succ,Fin.val_castSucc] at h
    exact Fin.lt_def.mpr (by omega)

@[simp] theorem unequal_lower_zero (n : ℕ) : (unequal n).lower 0 = none := rfl

@[simp] theorem unequal_lower_succ {n : ℕ} (i : Fin n) :
    (unequal n).lower i.succ = some i := rfl

@[simp] theorem unequal_upper_last (n : ℕ) : (unequal n).upper (Fin.last n) = none := by
  simp [unequal,unequalUpper]

@[simp] theorem unequal_upper_castSucc {n : ℕ} (i : Fin n) :
    (unequal n).upper i.castSucc = some i := by
  simp [unequal,unequalUpper]

def equalUpper {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val+1 < n then some ⟨i.val+1,h⟩ else none

/-- Equal source order. Each X coordinate has the corresponding Y
coordinate as its lower wall. Only the final X slot has no genuine upper wall. -/
def equal (n : ℕ) : InterlacingWallIndices (Fin n) (Fin n) where
  lower := some
  upper := equalUpper
  ordered i j k hL hU := by
    have hj : i = j := Option.some.inj hL
    subst j
    by_cases h : i.val+1 < n
    · have hk : (⟨i.val+1,h⟩ : Fin n) = k := Option.some.inj (by simpa only [equalUpper,dite_eq_left h] using hU)
      exact Fin.lt_def.mpr (by rw [← hk]; simp)
    · simp [equalUpper,h] at hU

@[simp] theorem equal_lower {n : ℕ} (i : Fin n) : (equal n).lower i = some i := rfl

theorem equal_upper_of_succ {n : ℕ} {i j : Fin n} (h : i.val+1 = j.val) :
    (equal n).upper i = some j := by
  have hi : i.val+1 < n := h ▸ j.isLt
  simp only [equal,equalUpper,dite_eq_left hi,Option.some.injEq]
  exact Fin.ext h

theorem equal_upper_eq_none_of_last {n : ℕ} {i : Fin n} (h : i.val+1 = n) :
    (equal n).upper i = none := by
  simp [equal,equalUpper,h]

/-- The source weak unequal interlacing inequalities give exactly the
initial inequalities for the specified moving walls. -/
theorem unequal_weak_incidence {n : ℕ} {x : Fin (n+1) → ℝ} {y : Fin n → ℝ}
    (h : unequalInterlaces x y) :
    (∀ i j, (unequal n).lower i = some j → y j ≤ x i) ∧
    (∀ i j, (unequal n).upper i = some j → x i ≤ y j) := by
  constructor
  · intro i j hij
    rw [unequalLower_eq_some hij]
    exact (h j).2
  · intro i j hij
    rw [unequalUpper_eq_some hij]
    exact (h j).1

/-- The source weak equal interlacing inequalities give exactly the
initial inequalities for the specified moving walls. -/
theorem equal_weak_incidence {n : ℕ} {x y : Fin n → ℝ}
    (h : equalInterlaces x y) :
    (∀ i j, (equal n).lower i = some j → y j ≤ x i) ∧
    (∀ i j, (equal n).upper i = some j → x i ≤ y j) := by
  constructor
  · intro i j hij
    rw [show i = j from Option.some.inj hij]
    exact h.1 j
  · intro i j hij
    by_cases hSucc : i.val+1 < n
    · have he : (⟨i.val+1,hSucc⟩ : Fin n) = j := Option.some.inj
        (by simpa only [equal,equalUpper,dite_eq_left hSucc] using hij)
      exact h.2 i j (congrArg Fin.val he)
    · simp [equal,equalUpper,hSucc] at hij

theorem unequalInterlaces_of_incidence {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hL : ∀ i j, (unequal n).lower i = some j → y j ≤ x i)
    (hU : ∀ i j, (unequal n).upper i = some j → x i ≤ y j) :
    unequalInterlaces x y :=
  fun j => ⟨hU j.castSucc j (unequal_upper_castSucc j),hL j.succ j (unequal_lower_succ j)⟩

theorem equalInterlaces_of_incidence {n : ℕ} (x y : Fin n → ℝ)
    (hL : ∀ i j, (equal n).lower i = some j → y j ≤ x i)
    (hU : ∀ i j, (equal n).upper i = some j → x i ≤ y j) :
    equalInterlaces x y :=
  ⟨fun i => hL i i (equal_lower i),fun i j h => hU i j (equal_upper_of_succ h)⟩

/-- Weak moving-wall inequalities give the literal unequal source rank. -/
theorem monotone_unequal_rank_of_incidence {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hL : ∀ i j, (unequal n).lower i = some j → y j ≤ x i)
    (hU : ∀ i j, (unequal n).upper i = some j → x i ≤ y j) :
    Monotone (Sum.elim x y ∘ unequalFlowRankEquiv n) :=
  monotone_unequalFlowRankEquiv (unequalInterlaces_of_incidence x y hL hU)

/-- Weak moving-wall inequalities give the literal equal source rank. -/
theorem monotone_equal_rank_of_incidence {n : ℕ} (x y : Fin n → ℝ)
    (hL : ∀ i j, (equal n).lower i = some j → y j ≤ x i)
    (hU : ∀ i j, (equal n).upper i = some j → x i ≤ y j) :
    Monotone (Sum.elim x y ∘ equalFlowRankEquiv n) :=
  monotone_equalFlowRankEquiv (equalInterlaces_of_incidence x y hL hU)

/-- Strict moving-wall inequalities give the literal unequal source rank. -/
theorem strictMono_unequal_rank_of_incidence {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hL : ∀ i j, (unequal n).lower i = some j → y j < x i)
    (hU : ∀ i j, (unequal n).upper i = some j → x i < y j) :
    StrictMono (Sum.elim x y ∘ unequalFlowRankEquiv n) := by
  apply strictMono_unequalFlowRankEquiv x y
  intro j
  exact ⟨hU j.castSucc j (unequal_upper_castSucc j),hL j.succ j (unequal_lower_succ j)⟩

/-- Strict moving-wall inequalities give the literal equal source rank. -/
theorem strictMono_equal_rank_of_incidence {n : ℕ} (x y : Fin n → ℝ)
    (hL : ∀ i j, (equal n).lower i = some j → y j < x i)
    (hU : ∀ i j, (equal n).upper i = some j → x i < y j) :
    StrictMono (Sum.elim x y ∘ equalFlowRankEquiv n) :=
  strictMono_equalFlowRankEquiv x y (fun i => hL i i (equal_lower i))
    (fun i j h => hU i j (equal_upper_of_succ h))

end InterlacingDiffusions.Stochastic.InterlacingWallIndices
