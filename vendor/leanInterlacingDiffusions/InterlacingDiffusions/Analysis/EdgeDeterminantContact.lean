module

public import InterlacingDiffusions.Analysis.BrownianBlockHeat

/-! Row differentiation and the reflecting-face cancellation for the edge
determinants (53) and (57) of arXiv:1607.07182v3. The adjacent scalar row
identity is supplied as a hypothesis. -/

@[expose] public section
noncomputable section

namespace InterlacingDiffusions

/-- The edge entry uses the scalar family belonging to its row and
integer index `i-j`. The same indexing is used at either edge. -/
def edgeKernelRow {n : ℕ} (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ) (y : Fin n → ℝ)
    (i : Fin n) (t x : ℝ) (j : Fin n) : ℝ :=
  S i ((i.val : ℤ) - j.val) t x (y j)

/-- The source edge determinant, with the scalar family made explicit. -/
def edgeDeterminant {n : ℕ} (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  rowKernelDet (edgeKernelRow S y) t x

/-- In the coordinate derivative, a row proportional to any other row
annihilates the determinant. -/
private theorem hasDerivAt_rowKernelDet_zero_of_proportional
    {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ)
    {i k : I} (hik : i ≠ k) (q : ℝ)
    (hrow : ∀ j, HasDerivAt (fun r => K i t r j) (q * K k t (w k) j) (w i)) :
    HasDerivAt (fun r => rowKernelDet K t (Function.update w i r)) 0 (w i) := by
  let M : Matrix I I ℝ := fun a b => K a t (w a) b
  have hmatrix (r : ℝ) :
      (fun a b => K a t ((Function.update w i r) a) b : Matrix I I ℝ) =
        M.updateRow i (fun j => K i t r j) := by
    ext a b
    by_cases ha : a = i
    · subst a
      simp [M, Matrix.updateRow]
    · simp [M, Matrix.updateRow, ha]
  have hd := hasDerivAt_det_updateRow M i (fun r j => K i t r j)
    (q • M k) (w i) hrow
  have hzero : (M.updateRow i (q • M k)).det = 0 := by
    rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hik.symm, mul_zero]
  rw [hzero] at hd
  convert hd using 1
  funext r
  exact congrArg Matrix.det (hmatrix r)

/-- At an adjacent contact the partial derivative in the reflected
coordinate vanishes. The scalar proportionality factor is
`-exp (c * t)` from the identities for the lower and signed
upper primitives. The scalar identity is required here only at the
relevant integer indices and observed target points. -/
theorem hasDerivAt_edgeDeterminant_adjacent_contact {n : ℕ}
    (S : Fin (n + 1) → ℤ → ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x y : Fin (n + 1) → ℝ) (i : Fin n) (q : ℝ)
    (hcontact : x i.succ = x i.castSucc)
    (hrow : ∀ j : Fin (n + 1),
      HasDerivAt
        (fun r => S i.succ ((i.succ.val : ℤ) - j.val) t r (y j))
        (q * S i.castSucc ((i.succ.val : ℤ) - j.val - 1) t (x i.castSucc) (y j))
        (x i.castSucc)) :
    HasDerivAt
      (fun r => edgeDeterminant S t (Function.update x i.succ r) y) 0 (x i.succ) := by
  unfold edgeDeterminant
  apply hasDerivAt_rowKernelDet_zero_of_proportional (edgeKernelRow S y) t x
    (ne_of_gt i.castSucc_lt_succ) q
  intro j
  have hindex : (i.succ.val : ℤ) - j.val - 1 = (i.castSucc.val : ℤ) - j.val := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    omega
  simpa only [edgeKernelRow, hcontact, hindex] using hrow j

end InterlacingDiffusions
