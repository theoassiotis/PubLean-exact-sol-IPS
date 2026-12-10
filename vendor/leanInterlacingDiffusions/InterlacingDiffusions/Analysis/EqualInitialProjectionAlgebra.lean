module

public import InterlacingDiffusions.Analysis.DiffusionBlockProjectionFTC
import Mathlib.Tactic

/-! Equal-size initial-Y determinant algebra with the physical left
primitive values 0 for A and 1 for the full cumulative. -/

@[expose] public section
noncomputable section

open Matrix
open scoped BigOperators

namespace InterlacingDiffusions

/-- Integrated equal-size lower-left block after taking the left trace. -/
def equalInitialProjectionC {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun j => -A 0 j) (fun i j => A i.castSucc j - A i.succ j))

/-- Integrated equal-size lower-right block after taking the left trace. -/
def equalInitialProjectionD {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (w : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun j => w j * (1 - U 0 j))
    (fun i j => w j * (U i.castSucc j - U i.succ j)))

private def equalInitialRowDifference (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => (if j.val + 1 = i.val then 1 else 0) - (if j = i then 1 else 0)

private theorem equalInitialRowDifference_mul_zero {n k : ℕ}
    (A : Matrix (Fin (n+1)) (Fin k) ℝ) (j : Fin k) :
    (equalInitialRowDifference n * A) 0 j = -A 0 j := by
  simp [Matrix.mul_apply, equalInitialRowDifference]

private theorem equalInitialRowDifference_mul_succ {n k : ℕ}
    (A : Matrix (Fin (n+1)) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    (equalInitialRowDifference n * A) i.succ j = A i.castSucc j - A i.succ j := by
  have he (l : Fin (n+1)) : l.val = i.val ↔ l = i.castSucc :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp [Matrix.mul_apply, equalInitialRowDifference, he, sub_mul, Finset.sum_sub_distrib]

/-- Consecutive lower-row subtraction and the two exact left primitive
values leave the terminal speed product times the upper determinant. -/
theorem det_diffusionBlock_equal_initial_rows {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) :
    (Matrix.fromBlocks A (fun i j => w j * (U i j - if i.val < j.val then 1 else 0))
      (equalInitialProjectionC A) (equalInitialProjectionD U w)).det =
      (∏ j, w j) * A.det := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => w j * (U i j - if i.val < j.val then 1 else 0)
  let R := equalInitialRowDifference n
  let E := Matrix.fromBlocks (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 (-R)
    (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hC : R * A = equalInitialProjectionC A := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · exact equalInitialRowDifference_mul_zero A j
    · exact equalInitialRowDifference_mul_succ A i j
  have hD : -(R * B) + equalInitialProjectionD U w = Matrix.diagonal w := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Matrix.add_apply, Matrix.neg_apply, R, equalInitialRowDifference_mul_zero,
        neg_neg, equalInitialProjectionD, Matrix.of_apply, Fin.cons_zero]
      by_cases hj : j = 0
      · subst j
        simp [B]
        ring
      · have hval : 0 < j.val := by
          have : j.val ≠ 0 := fun h => hj (Fin.ext h)
          omega
        have hj' := Ne.symm hj
        have hk : (0 : Fin (n+1)) < j := hval
        simp [B, hj', hk]
        ring
    · simp only [Matrix.add_apply, Matrix.neg_apply, R, equalInitialRowDifference_mul_succ,
        equalInitialProjectionD, Matrix.of_apply, Fin.cons_succ]
      by_cases hij : i.succ = j
      · subst j
        simp [B]
        ring
      · have hval : i.succ.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hlt : i.val < j.val
        · have hlt' : i.succ.val < j.val := by simp only [Fin.val_succ] at hval ⊢; omega
          have h₁ : i.castSucc < j := hlt
          have h₂ : i.succ < j := hlt'
          simp [B, hij, h₁, h₂]
          ring
        · have hlt' : ¬ i.succ.val < j.val := by simp only [Fin.val_succ]; omega
          have h₁ : ¬ i.castSucc < j := hlt
          have h₂ : ¬ i.succ < j := hlt'
          simp [B, hij, h₁, h₂]
          ring
  have hmul : E * Matrix.fromBlocks A B (equalInitialProjectionC A) (equalInitialProjectionD U w) =
      Matrix.fromBlocks A B 0 (Matrix.diagonal w) := by
    dsimp [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul]
    rw [hD, hC, neg_add_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, mul_comm] at hdet
  exact hdet

end InterlacingDiffusions
