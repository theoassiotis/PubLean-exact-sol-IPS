module

public import InterlacingDiffusions.Analysis.DiffusionBlockProjectionFTC
public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection

/-! Finite row algebra for the source orientation with an extra Y
coordinate. The first and last integrated rows use both exterior
primitive traces. -/

@[expose] public section
noncomputable section

open Matrix Set MeasureTheory
open scoped BigOperators

namespace InterlacingDiffusions

/-- Signed consecutive endpoint differences for the outer Y row. -/
def greaterYDifference (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  fun i k => (if k.succ = i then 1 else 0) - (if k.castSucc = i then 1 else 0)

/-- Source indicator for the upper-right block in the greater-Y convention. -/
def greaterYRankStep (n : ℕ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun k j => if k.val < j.val then 1 else 0

/-- The first integrated Y row includes the left CDF trace. -/
def greaterYLeftCDFTrace (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i _ => if i = 0 then 1 else 0

private theorem greaterYDifference_mul_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (n+1)) (j : Fin m) :
    (greaterYDifference n * A) i j =
      (∑ k : Fin n, if k.succ = i then A k j else 0) -
        ∑ k : Fin n, if k.castSucc = i then A k j else 0 := by
  simp only [Matrix.mul_apply,greaterYDifference,sub_mul,Finset.sum_sub_distrib,
    ite_mul,one_mul,zero_mul]

private theorem greaterYDifference_mul_rank (n : ℕ) :
    greaterYLeftCDFTrace n + greaterYDifference n * greaterYRankStep n = 1 := by
  ext i j
  cases n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    simp [hi,hj,greaterYLeftCDFTrace,Matrix.one_apply]
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change (1 : ℝ) + (greaterYDifference (n+1) * greaterYRankStep (n+1)) 0 j = _
      have hRow : (greaterYDifference (n+1) * greaterYRankStep (n+1)) 0 j =
          -(if 0 < j.val then (1:ℝ) else 0) := by
        have hz (k : Fin (n+1)) : k.castSucc = 0 ↔ k = 0 := by
          simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_zero]
        simp [greaterYDifference_mul_apply,greaterYRankStep,hz]
      rw [hRow,Matrix.one_apply]
      by_cases hj : j = 0
      · subst j
        simp
      · have hjp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        simp [hjp,Ne.symm hj]
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.succ_last]
        have hRow : (greaterYDifference (n+1) * greaterYRankStep (n+1)) (Fin.last (n+1)) j =
            if n < j.val then 1 else 0 := by
          have he (k : Fin (n+1)) : k.succ = Fin.last (n+1) ↔ k = Fin.last n := by
            rw [← Fin.succ_last,Fin.succ_inj]
          simp [greaterYDifference_mul_apply,greaterYRankStep,Fin.castSucc_ne_last,he]
        rw [Matrix.add_apply,hRow,greaterYLeftCDFTrace,Matrix.one_apply]
        have h₀ : Fin.last (n+1) ≠ 0 := by simp
        have he : n < j.val ↔ Fin.last (n+1) = j := by
          constructor
          · intro h
            apply Fin.ext
            have := j.isLt
            simp only [Fin.val_last]
            omega
          · rintro rfl
            simp
        simp [h₀,he]
      · have hRow : (greaterYDifference (n+1) * greaterYRankStep (n+1)) k.castSucc.succ j =
            (if k.val < j.val then 1 else 0) - (if k.val + 1 < j.val then 1 else 0) := by
          have he (i : Fin (n+1)) : i.castSucc = k.castSucc.succ ↔ i = k.succ := by
            simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
          simp [greaterYDifference_mul_apply,greaterYRankStep,he]
        rw [Matrix.add_apply,hRow,greaterYLeftCDFTrace,Matrix.one_apply]
        have h₀ : k.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
        have he : k.castSucc.succ = j ↔ k.val+1 = j.val := Fin.ext_iff
        by_cases hj : k.val < j.val
        · by_cases hh : k.val+1 < j.val
          · have hne : k.val+1 ≠ j.val := by omega
            simp [h₀,he,hj,hh,hne]
          · have heq : k.val+1 = j.val := by omega
            simp [h₀,he,hj,heq]
        · have hh : ¬ k.val+1 < j.val := by omega
          have hne : k.val+1 ≠ j.val := by omega
          simp [h₀,he,hj,hh,hne]

/-- Once the lower scalar rows have been integrated with zero exterior
density traces and full-CDF traces one and zero, they give the source
weighted upper determinant in the greater-Y convention. -/
theorem det_diffusionBlock_greaterY_initial_rows {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n+1)) ℝ)
    (w : Fin (n+1) → ℝ) :
    (Matrix.fromBlocks A ((U - greaterYRankStep n) * Matrix.diagonal w)
      (greaterYDifference n * A) ((greaterYLeftCDFTrace n + greaterYDifference n * U) * Matrix.diagonal w)).det =
        (∏ j, w j) * A.det := by
  let B := (U - greaterYRankStep n) * Matrix.diagonal w
  let C := greaterYDifference n * A
  let D := (greaterYLeftCDFTrace n + greaterYDifference n * U) * Matrix.diagonal w
  let E := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
    0 (-greaterYDifference n) (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hE : E.det = 1 := by
    simp [E]
  have hD : -(greaterYDifference n * B) + D = Matrix.diagonal w := by
    have h : -(greaterYDifference n * (U - greaterYRankStep n)) +
        (greaterYLeftCDFTrace n + greaterYDifference n * U) = 1 := by
      rw [Matrix.mul_sub,← greaterYDifference_mul_rank n]
      abel
    rw [← one_mul (Matrix.diagonal w),← h,add_mul,neg_mul,Matrix.mul_assoc]
  have hmul : E * Matrix.fromBlocks A B C D = Matrix.fromBlocks A B 0 (Matrix.diagonal w) := by
    dsimp only [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul]
    rw [hD]
    simp [C]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul,hE,one_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal,mul_comm] at hdet
  exact hdet

theorem mul_greaterYDifference_apply {n m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℝ)
    (i : Fin m) (j : Fin n) :
    (A * greaterYDifference n) i j = A i j.succ - A i j.castSucc := by
  simp [Matrix.mul_apply,greaterYDifference,mul_sub,Finset.sum_sub_distrib,mul_ite,eq_comm]

/-- Integrated exterior rows retain the first CDF trace and no right trace. -/
theorem greaterYDifference_mul_endpointValues {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (n+1)) (j : Fin m) :
    (greaterYDifference n * A) i j =
      (@Fin.cons n (fun _ => ℝ) 0 (fun k => A k j)) i - (@Fin.snoc n (fun _ => ℝ) (fun k => A k j) 0) i := by
  cases n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst i
    rw [greaterYDifference_mul_apply,Fin.cons_zero]
    have hs : (@Fin.snoc 0 (fun _ => ℝ) (fun k => A k j) 0) (0 : Fin 1) = 0 :=
      Fin.snoc_last _ _
    rw [hs]
    simp
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have hz (k : Fin (n+1)) : k.castSucc = 0 ↔ k = 0 := by
        simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_zero]
      rw [Fin.cons_zero]
      have hs : (@Fin.snoc (n+1) (fun _ => ℝ) (fun k => A k j) 0) (0 : Fin (n+2)) = A 0 j :=
        @Fin.snoc_castSucc (n+1) (fun _ => ℝ) 0 (fun k => A k j) (0 : Fin (n+1))
      rw [hs]
      simp [greaterYDifference_mul_apply,Fin.succ_ne_zero,hz]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.succ_last,Fin.snoc_last]
        have h (k : Fin (n+1)) : k.succ = Fin.last (n+1) ↔ k = Fin.last n := by
          rw [← Fin.succ_last,Fin.succ_inj]
        simp [greaterYDifference_mul_apply,Fin.castSucc_ne_last,h]
      · rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,Fin.snoc_castSucc]
        have hz (i : Fin (n+1)) : i.castSucc = k.castSucc.succ ↔ i = k.succ := by
          rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,Fin.castSucc_inj]
        simp [greaterYDifference_mul_apply,hz]

theorem greaterYLeftCDFTrace_add_mul_endpointValues {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) ℝ) (i j : Fin (n+1)) :
    (greaterYLeftCDFTrace n + greaterYDifference n * A) i j =
      (@Fin.cons n (fun _ => ℝ) 1 (fun k => A k j)) i - (@Fin.snoc n (fun _ => ℝ) (fun k => A k j) 0) i := by
  rw [Matrix.add_apply,greaterYDifference_mul_endpointValues]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [greaterYLeftCDFTrace,sub_eq_add_neg]
  · simp [greaterYLeftCDFTrace,Fin.succ_ne_zero]

private theorem rank_mul_greaterYDifference (n : ℕ) :
    greaterYRankStep n * greaterYDifference n = 1 := by
  ext i j
  rw [mul_greaterYDifference_apply,Matrix.one_apply]
  change (if i.val < j.val+1 then (1:ℝ) else 0) -
    (if i.val < j.val then 1 else 0) = if i=j then 1 else 0
  by_cases h : i.val < j.val
  · have hs : i.val < j.val+1 := by omega
    have hne : i ≠ j := fun he => Nat.ne_of_lt h (congrArg Fin.val he)
    simp [h,hs,hne]
  · by_cases he : i = j
    · subst j
      simp
    · have hs : ¬i.val < j.val+1 := by
        have hv : i.val ≠ j.val := fun hv => he (Fin.ext hv)
        omega
      simp [h,he,hs]

/-- Integrating each upper terminal column between its two adjacent
lower coordinates leaves the lower determinant. The scalar primitive
differences are represented by multiplication with `greaterYDifference`. -/
theorem det_diffusionBlock_greaterY_terminal_columns {n : ℕ}
    (U : Matrix (Fin n) (Fin (n+1)) ℝ) (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (w : Fin (n+1) → ℝ) :
    (Matrix.fromBlocks (U * greaterYDifference n) ((U - greaterYRankStep n) * Matrix.diagonal w)
      (G * greaterYDifference n) (G * Matrix.diagonal w)).det = (G * Matrix.diagonal w).det := by
  let M := Matrix.fromBlocks (U * greaterYDifference n) (U - greaterYRankStep n)
    (G * greaterYDifference n) G
  let E := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-greaterYDifference n)
    (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hE : E.det = 1 := by simp [E]
  have hM : M * E = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
      (U - greaterYRankStep n) 0 G := by
    dsimp only [M,E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.sub_mul,
      rank_mul_greaterYDifference, add_neg_cancel]
    abel_nf
  have hDet := congrArg Matrix.det hM
  rw [Matrix.det_mul,hE,mul_one,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hDet
  let W := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (Matrix.diagonal w)
  have hW : W.det = (Matrix.diagonal w).det := by simp [W]
  have hWeighted : M * W = Matrix.fromBlocks (U * greaterYDifference n)
      ((U - greaterYRankStep n) * Matrix.diagonal w)
      (G * greaterYDifference n) (G * Matrix.diagonal w) := by
    dsimp only [M,W]
    simp [Matrix.fromBlocks_multiply]
  rw [← hWeighted,Matrix.det_mul,hDet,hW,Matrix.det_mul]

/-- Terminal X coordinates lie between adjacent Y coordinates, so every
terminal integral in this convention is over a compact gap. -/
theorem integral_diffusionGreaterYDensity_terminal_of_primitives {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hp : ∀ (i j : Fin n), IntegrableOn (p (x i)) (Icc (z j.castSucc) (z j.succ)))
    (hC : ∀ (i : Fin (n+1)) (j : Fin n), IntegrableOn (diffusionTerminalC p mhat (y i)) (Icc (z j.castSucc) (z j.succ)))
    (hPInt : ∀ (i j : Fin n), (∫ r in Icc (z j.castSucc) (z j.succ), p (x i) r) =
      F (x i) (z j.succ) - F (x i) (z j.castSucc))
    (hCInt : ∀ (i : Fin (n+1)) (j : Fin n), (∫ r in Icc (z j.castSucc) (z j.succ), diffusionTerminalC p mhat (y i) r) =
      diffusionTerminalPrimitive F mhat (y i) (z j.succ) -
        diffusionTerminalPrimitive F mhat (y i) (z j.castSucc))
    (hD : ∀ (i : Fin (n+1)) (j : Fin (n+1)), mhat (z j) * diffusionTerminalPrimitive F mhat (y i) (z j) = phat (y i) (z j)) :
    IntegrableOn (fun xp => diffusionBlockDensity (greaterYRankStep n) p F phat mhat x xp y z) (fibre z) ∧
    (∫ xp in fibre z, diffusionBlockDensity (greaterYRankStep n) p F phat mhat x xp y z) =
      determinantKernel phat y z := by
  let μ (j : Fin n) := (volume : Measure ℝ).restrict (Icc (z j.castSucc) (z j.succ))
  have hMeasure : (volume : Measure (Fin n → ℝ)).restrict (fibre z) = Measure.pi μ := by
    rw [fibre, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  rw [IntegrableOn,hMeasure]
  refine ⟨integrable_diffusionBlockDensity_terminal μ _ p F phat mhat x y z hp hC,?_⟩
  rw [integral_diffusionBlockDensity_terminal μ _ p F phat mhat x y z hp hC]
  let U : Matrix (Fin n) (Fin (n+1)) ℝ := fun i j => F (x i) (z j)
  let G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => diffusionTerminalPrimitive F mhat (y i) (z j)
  let w : Fin (n+1) → ℝ := fun j => mhat (z j)
  have hMatrix : Matrix.fromCols
      (Matrix.of (fun i j => ∫ r, diffusionTerminalColumns p mhat x y i j r ∂μ j))
      (diffusionTerminalFixedColumns (greaterYRankStep n) F phat mhat x y z) =
      Matrix.fromBlocks (U * greaterYDifference n) ((U-greaterYRankStep n) * Matrix.diagonal w)
        (G * greaterYDifference n) (G * Matrix.diagonal w) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (∫ r, p (x i) r ∂μ j) = (U * greaterYDifference n) i j
        rw [hPInt,mul_greaterYDifference_apply]
      | inr j =>
        change mhat (z j) * (F (x i) (z j)-greaterYRankStep n i j) =
          ((U-greaterYRankStep n) * Matrix.diagonal w) i j
        rw [Matrix.mul_diagonal]
        exact mul_comm _ _
    | inr i =>
      cases j with
      | inl j =>
        change (∫ r, diffusionTerminalC p mhat (y i) r ∂μ j) = (G * greaterYDifference n) i j
        rw [hCInt,mul_greaterYDifference_apply]
      | inr j =>
        change phat (y i) (z j) = (G * Matrix.diagonal w) i j
        rw [Matrix.mul_diagonal, mul_comm]
        exact (hD i j).symm
  rw [hMatrix,det_diffusionBlock_greaterY_terminal_columns]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact hD i j

end InterlacingDiffusions
