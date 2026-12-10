module

public import InterlacingDiffusions.Geometry
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Triangular row operations for the coalesced-start determinant in
Appendix 6 of *Interlacing Diffusions* (arXiv:1607.07182v3). -/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- At row `i` the operation forms the barycentric divided difference
on the prefix of the nodes ending at `i`. -/
def confluentRowTransform {n : ℕ} (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if j ≤ i then (∏ l ∈ (Iic i).erase j, (z j - z l))⁻¹ else 0

theorem det_confluentRowTransform {n : ℕ} (z : Fin n → ℝ) :
    (confluentRowTransform z).det = (vandermonde z)⁻¹ := by
  classical
  have htri : (confluentRowTransform z).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [confluentRowTransform, not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ htri, vandermonde_eq_prod]
  simp only [confluentRowTransform, Matrix.of_apply, le_refl, ite_true, Finset.Iic_erase]
  rw [Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_comm'
  intro i j
  simp only [mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]

/-- The ordered prefix of the nodes through row `i`. -/
def confluentPrefix {n : ℕ} (i : Fin n) : Fin (i.val + 1) ↪ Fin n :=
  Fin.castLEEmb i.isLt

private theorem map_univ_confluentPrefix {n : ℕ} (i : Fin n) :
    (Finset.univ.map (confluentPrefix i)) = Iic i := by
  ext j
  simp only [mem_map, mem_univ, true_and, Finset.mem_Iic]
  constructor
  · rintro ⟨k, rfl⟩
    exact Nat.le_of_lt_succ k.isLt
  · intro h
    exact ⟨⟨j.val, Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩

theorem confluentRowTransform_mul_apply {n : ℕ} (z : Fin n → ℝ)
    (g : Fin n → ℝ → ℝ) (i j : Fin n) :
    (confluentRowTransform z * of (fun a b => g b (z a))) i j =
      ∑ a : Fin (i.val + 1), g j (z (confluentPrefix i a)) /
        ∏ b ∈ Finset.univ.erase a, (z (confluentPrefix i a) - z (confluentPrefix i b)) := by
  classical
  rw [Matrix.mul_apply]
  simp only [confluentRowTransform, Matrix.of_apply]
  let summand (a : Fin n) :=
    (if a ≤ i then (∏ l ∈ (Iic i).erase a, (z a - z l))⁻¹ else 0) * g j (z a)
  change ∑ a, summand a = _
  rw [← Finset.sum_subset (Finset.subset_univ (Iic i)) (fun a _ ha => by
    have h : ¬ a ≤ i := fun h => ha (Finset.mem_Iic.mpr h)
    simp [summand, h])]
  rw [← map_univ_confluentPrefix i, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  have hai : confluentPrefix i a ≤ i := Nat.le_of_lt_succ a.isLt
  dsimp only [summand]
  rw [ite_eq_left hai, ← map_univ_confluentPrefix i, ← Finset.map_erase, Finset.prod_map,
    div_eq_mul_inv, mul_comm]

/-- Normalizing an evaluation determinant by the Vandermonde is
the determinant of the triangularly transformed evaluation matrix. -/
theorem det_confluentRowTransform_mul {n : ℕ} (z : Fin n → ℝ) (g : Fin n → ℝ → ℝ) :
    (confluentRowTransform z * of (fun a b => g b (z a))).det =
      (of (fun a b => g b (z a))).det / vandermonde z := by
  rw [Matrix.det_mul, det_confluentRowTransform, div_eq_mul_inv, mul_comm]

end InterlacingDiffusions
