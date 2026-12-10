import InfiniteDyson.FiniteMarkedTransfer

open scoped BigOperators Matrix

noncomputable section

/-- The finite marked transfer read in the paper's order of arguments in
(89). The free term is subtracted when the column time precedes the row
time. At equal levels it is zero. -/
theorem markedTransfer_in_source_kernel_order {m n k : ℕ} (level : Fin k → Fin m)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) :
    let K := Matrix.of (fun i j : Fin k =>
      (∑ a : Fin n, U a i * V j a) - if level j < level i then W j i else 0)
    (1 + U * ((1 - Matrix.diagonal d * W)⁻¹ * Matrix.diagonal d) * V).det =
      (1 + K * Matrix.diagonal d).det := by
  let K := Matrix.of (fun i j : Fin k =>
    (∑ a : Fin n, U a i * V j a) - if level j < level i then W j i else 0)
  have hK : (V * U - W)ᵀ = K := by
    ext i j
    have hsum : (∑ a : Fin n, V j a * U a i) = ∑ a : Fin n, U a i * V j a := by
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _
    simp only [K, Matrix.of_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply, hsum]
    by_cases ht : level j < level i
    · simp only [ht, ite_true]
    · simp only [ht, ite_false, hW j i ht]
  change _ = (1 + K * Matrix.diagonal d).det
  rw [InfiniteDyson.det_marked_pairing_eq_extended level U V W d hW]
  have hT : (1 + Matrix.diagonal d * (V * U - W))ᵀ = 1 + K * Matrix.diagonal d := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.diagonal_transpose, hK]
  rw [← hT, Matrix.det_transpose]

#print axioms markedTransfer_in_source_kernel_order
