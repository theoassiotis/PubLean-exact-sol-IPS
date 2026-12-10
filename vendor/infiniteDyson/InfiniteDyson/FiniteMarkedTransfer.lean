module

public import DetStructures.EynardMehta.PrincipalMinors
public import InfiniteDyson.FiniteAlternatingSupersets
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Finite algebra used to read the coefficients of the continuous Dyson
generating identity. The transfer occurs only between strictly ordered
observation levels. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace InfiniteDyson

variable {R ι α : Type*} [CommRing R] [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]

/-- Every step of a strictly forward transfer increases the level by at
least one, so its `m`-th power vanishes on `m` levels. -/
theorem strictLevelTransfer_pow_eq_zero {m : ℕ} (level : ι → Fin m) (W : Matrix ι ι R)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) : W^m = 0 := by
  have hp (k : ℕ) (i j : ι) (h : (level j).val < (level i).val + k) : (W^k) i j = 0 := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro he
      subst j
      omega
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq : (level q).val < (level i).val + k
      · rw [ih q hq, zero_mul]
      · rw [hW q j (by intro hv; have := Fin.lt_def.mp hv; omega), mul_zero]
  ext i j
  exact hp m i j (by have := (level j).isLt; omega)

/-- The block-triangular transfer resolvent has determinant one. -/
theorem strictLevelTransfer_det_one_sub {m : ℕ} (level : ι → Fin m) (W : Matrix ι ι R)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) : (1-W).det = 1 := by
  have htri : Matrix.BlockTriangular (1-W) level := by
    intro i j hij
    have hne : i ≠ j := fun e => lt_irrefl _ (e ▸ hij)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, hW i j (not_lt_of_ge hij.le), sub_zero]
  rw [htri.det_fintype]
  have hd (j : Fin m) : (1-W).toSquareBlock level j = 1 := by
    ext i k
    have hlevel : level i.val = level k.val := i.property.trans k.property.symm
    change (1-W) i.val k.val = (1 : Matrix _ _ R) i k
    rw [Matrix.sub_apply, hW _ _ (not_lt_of_ge hlevel.ge), sub_zero]
    simp [Matrix.one_apply, Subtype.ext_iff]
  simp_rw [hd, Matrix.det_one, Finset.prod_const_one]

theorem strictLevelTransfer_nonsingInv_eq_sum {m : ℕ} (level : ι → Fin m) (W : Matrix ι ι R)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) :
    (1-W)⁻¹ = ∑ k ∈ Finset.range m, W^k := by
  let A := 1-W
  let S := ∑ k ∈ Finset.range m, W^k
  have hd : IsUnit A.det := strictLevelTransfer_det_one_sub level W hW ▸ isUnit_one
  have hs : S * A = 1 := by
    dsimp [S, A]
    rw [geom_sum_mul_neg, strictLevelTransfer_pow_eq_zero level W hW, sub_zero]
  calc
    A⁻¹ = (S*A)*A⁻¹ := by rw [hs, one_mul]
    _ = S := by rw [mul_assoc, Matrix.mul_nonsing_inv A hd, mul_one]

/-- Finite determinant reduction for observation marks with diagonal weights.
The rank part `V*U` and the forward heat subtraction appear in the transpose
of the source correlation kernel. -/
theorem det_marked_pairing_eq_extended {m : ℕ} (level : ι → Fin m)
    (U : Matrix α ι R) (V : Matrix ι α R) (W : Matrix ι ι R) (d : ι → R)
    (hW : ∀ i j, ¬ level i < level j → W i j = 0) :
    (1 + U * ((1 - Matrix.diagonal d * W)⁻¹ * Matrix.diagonal d) * V).det =
      (1 + Matrix.diagonal d * (V*U-W)).det := by
  let D := Matrix.diagonal d
  let A := 1 - D*W
  have hDW (i j : ι) (h : ¬ level i < level j) : (D*W) i j = 0 := by
    simp [D, hW i j h]
  have hd : A.det = 1 := strictLevelTransfer_det_one_sub level (D*W) hDW
  have hAu : IsUnit A.det := hd ▸ isUnit_one
  change (1+U*(A⁻¹*D)*V).det = (1+D*(V*U-W)).det
  rw [Matrix.mul_assoc U, Matrix.det_one_add_mul_comm U]
  have he : A * (1 + ((A⁻¹*D)*V)*U) = 1+D*(V*U-W) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A,
      ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A hAu, Matrix.one_mul]
    dsimp [A]
    rw [Matrix.mul_sub, Matrix.mul_assoc D V U]
    abel
  rw [← he, Matrix.det_mul, hd, one_mul]

/-- Turning off all observation marks outside `S` leaves exactly the
principal-minor expansion over subsets of `S`. -/
theorem det_marked_indicator_eq_powerset (K : Matrix ι ι ℝ) (S : Finset ι) :
    (1 + Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) * K).det =
      ∑ T ∈ S.powerset, DetStructures.EynardMehta.principalMinor K T := by
  classical
  rw [DetStructures.EynardMehta.det_generating_expansion]
  have hp (T : Finset ι) : (∏ j ∈ T, (if j ∈ S then (1 : ℝ) else 0)) =
      if T ⊆ S then 1 else 0 := by
    by_cases hTS : T ⊆ S
    · rw [ite_eq_left hTS]
      exact Finset.prod_eq_one fun j hj => ite_eq_left (hTS hj)
    · rw [ite_eq_right hTS]
      obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hTS
      exact Finset.prod_eq_zero hjT (ite_eq_right hjS)
  simp_rw [hp, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have he : Finset.univ.filter (· ⊆ S) = S.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  rw [he]

/-- Alternating over all ways of turning marks on extracts the single
full marked principal determinant. -/
theorem sum_alternating_det_marked_indicator (K : Matrix ι ι ℝ) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ)^(Fintype.card ι - S.card) *
      (1 + Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) * K).det) = K.det := by
  classical
  let U : Finset ι := Finset.univ
  let d (T : Finset ι) := DetStructures.EynardMehta.principalMinor K T
  let w (S : Finset ι) := (-1 : ℝ)^(U.card - S.card)
  simp_rw [det_marked_indicator_eq_powerset]
  change (∑ S ∈ U.powerset, (-1 : ℝ)^(Fintype.card ι - S.card) * (∑ T ∈ S.powerset, d T)) = _
  simp_rw [← Finset.card_univ, ← show U = Finset.univ from rfl]
  change (∑ S ∈ U.powerset, w S * (∑ T ∈ S.powerset, d T)) = _
  calc
    _ = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset, if T ⊆ S then w S * d T else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have he : U.powerset.filter (· ⊆ S) = S.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hsub, h⟩⟩
      rw [he]
    _ = ∑ T ∈ U.powerset, (if T = U then (1 : ℝ) else 0) * d T := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      unfold w
      convert sum_alternating_supersets_real U T (Finset.mem_powerset.mp hT) using 2
      ext S
      simp only [Finset.mem_filter]
    _ = d U := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_powerset_self U)]
    _ = K.det := by
      let e : {j : ι // j ∈ U} ≃ ι :=
        ⟨Subtype.val, fun j => ⟨j, Finset.mem_univ j⟩, fun j => Subtype.ext rfl, fun _ => rfl⟩
      exact Matrix.det_submatrix_equiv_self e K

end InfiniteDyson
