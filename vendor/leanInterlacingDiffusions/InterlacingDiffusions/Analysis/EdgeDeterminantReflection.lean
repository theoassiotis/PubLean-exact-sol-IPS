module

public import InterlacingDiffusions.Analysis.EdgeDeterminantContact
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! Scalar entry formulas and spatial reflection for the edge determinants
(53) and (57) of arXiv:1607.07182v3. For a reflected scalar diffusion, the
identification of its actual density with the reflected density is a
separate probabilistic step. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace InterlacingDiffusions

/-- The scalar entry of (53), using the part of the state interval below
the target coordinate. Its index counts terminal primitives for positive
indices and terminal derivatives for nonpositive indices. -/
def edgeLowerScalarEntry (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (m : ℤ) (t x y : ℝ) : ℝ :=
  if 0 < m then
    ∫ z in I ∩ Iic y, (y - z) ^ (m - 1).toNat / ((m - 1).toNat.factorial : ℝ) * p t x z
  else
    iteratedDeriv (-m).toNat (p t x) y

/-- The scalar entry of (57). The sign and orientation of the upper
primitive are those in the displayed formula. -/
def edgeUpperScalarEntry (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (m : ℤ) (t x y : ℝ) : ℝ :=
  if 0 < m then
    -(∫ z in I ∩ Ici y, (y - z) ^ (m - 1).toNat / ((m - 1).toNat.factorial : ℝ) * p t x z)
  else
    iteratedDeriv (-m).toNat (p t x) y

/-- Changing both space coordinates by (x \mapsto -x) in a
Lebesgue density. -/
def edgeReflectDensity (p : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  p t (-x) (-y)

private theorem edge_negOne_zpow_neg (m : ℤ) :
    (-1 : ℝ) ^ (-m) = (-1 : ℝ) ^ m := by
  simp only [zpow_neg, neg_one_zpow_eq_ite]
  split <;> simp

/-- A reflected lower scalar entry gives the upper scalar entry, with
the parity factor dictated by its integer index. The proof covers both
the Bochner set integral and the iterated derivative. -/
theorem edgeUpperScalarEntry_eq_reflected (I : Set ℝ) (p : ℝ → ℝ → ℝ → ℝ)
    (m : ℤ) (t x y : ℝ) :
    edgeUpperScalarEntry I p m t x y =
      (-1 : ℝ) ^ m * edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
        (edgeReflectDensity p) m t (-x) (-y) := by
  by_cases hm : 0 < m
  · let d := (m - 1).toNat
    let f : ℝ → ℝ := fun z => (z - y)^d / (d.factorial : ℝ) * p t x z
    have hemb : MeasurableEmbedding (fun z : ℝ => -z) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have h := hemb.setIntegral_map (μ := (volume : Measure ℝ)) f (I ∩ Ici y)
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq] at h
    have hset : (fun z : ℝ => -z) ⁻¹' (I ∩ Ici y) =
        ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic (-y) := by
      ext z
      simp only [mem_preimage, mem_inter_iff, mem_Ici, mem_Iic]
      constructor
      · intro ⟨ha, hb⟩
        exact ⟨ha, by linarith⟩
      · intro ⟨ha, hb⟩
        exact ⟨ha, by linarith⟩
    rw [hset] at h
    have hsign : (-1 : ℝ) ^ m = -((-1 : ℝ)^d) := by
      have hindex : (d : ℤ) + 1 = m := by
        dsimp [d]
        omega
      rw [← hindex, zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num), zpow_natCast,
        zpow_one]
      ring
    simp only [edgeUpperScalarEntry, edgeLowerScalarEntry, ite_eq_left hm, hsign]
    change -(∫ z in I ∩ Ici y, (y - z)^d / (d.factorial : ℝ) * p t x z) =
      -((-1 : ℝ)^d) * (∫ z in ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic (-y),
        (-y - z)^d / (d.factorial : ℝ) * edgeReflectDensity p t (-x) z)
    have hneg (z : ℝ) :
        (y - z)^d / (d.factorial : ℝ) * p t x z = (-1 : ℝ)^d * f z := by
      rw [show y - z = (-1 : ℝ) * (z - y) by ring, mul_pow]
      simp only [f]
      ring
    simp_rw [hneg, integral_const_mul]
    rw [h]
    have hfun : (fun z => f (-z)) =
        (fun z => (-y-z)^d / (d.factorial : ℝ) * edgeReflectDensity p t (-x) z) := by
      funext z
      simp only [f, edgeReflectDensity, neg_neg]
      rw [show -z - y = -y - z by ring]
    rw [hfun, neg_mul]
  · have hfun : edgeReflectDensity p t (-x) = fun r => p t x (-r) := by
      funext r
      simp [edgeReflectDensity]
    simp only [edgeUpperScalarEntry, edgeLowerScalarEntry, ite_eq_right hm, hfun,
      iteratedDeriv_comp_neg, neg_neg, smul_eq_mul]
    let d := (-m).toNat
    have hindex : (d : ℤ) = -m := by
      dsimp [d]
      omega
    have hsign : (-1 : ℝ)^m = (-1 : ℝ)^d := by
      rw [← zpow_natCast, hindex, edge_negOne_zpow_neg]
    rw [hsign, ← mul_assoc, ← mul_pow]
    norm_num

/-- All parity factors cancel in the determinant. Rows supply powers
indexed by `i` and columns supply their inverse powers indexed by `j`. -/
theorem edgeDeterminant_eq_of_reflected_entries {n : ℕ}
    (S R : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x y : Fin n → ℝ)
    (hreflect : ∀ i j : Fin n,
      S i ((i.val : ℤ) - j.val) t (x i) (y j) =
        (-1 : ℝ) ^ ((i.val : ℤ) - j.val) *
          R i ((i.val : ℤ) - j.val) t (-x i) (-y j)) :
    edgeDeterminant S t x y = edgeDeterminant R t (-x) (-y) := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => R i ((i.val : ℤ) - j.val) t (-x i) (-y j)
  let d : Fin n → ℝ := fun i => (-1 : ℝ) ^ (i.val : ℤ)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d i * A i j
  have hn1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hd : (∏ i, d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ hn1)
  calc
    edgeDeterminant S t x y = (Matrix.of fun i j => (d j)⁻¹ * C i j).det := by
      unfold edgeDeterminant rowKernelDet edgeKernelRow
      congr 1
      ext i j
      change S i ((i.val : ℤ) - j.val) t (x i) (y j) = (d j)⁻¹ * (d i * A i j)
      rw [hreflect, zpow_sub₀ hn1, div_eq_mul_inv]
      simp only [d, A]
      ring
    _ = (∏ j, (d j)⁻¹) * ((∏ i, d i) * A.det) := by
      rw [Matrix.det_mul_row, Matrix.det_mul_column]
    _ = A.det := by
      rw [Finset.prod_inv_distrib, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    _ = edgeDeterminant R t (-x) (-y) := rfl

/-- The full upper-tail determinant in (57) is the lower-tail determinant
in (53) for the spatially reflected density and configurations. -/
theorem edgeUpperDeterminant_eq_spatial_reflection {n : ℕ} (I : Set ℝ)
    (p : Fin n → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x y : Fin n → ℝ) :
    edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) t x y =
      edgeDeterminant
        (fun i => edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
          (edgeReflectDensity (p i))) t (-x) (-y) := by
  apply edgeDeterminant_eq_of_reflected_entries
  intro i j
  exact edgeUpperScalarEntry_eq_reflected I (p i) _ t (x i) (y j)

/-- Reflection transports the right-edge contact derivative result to
the actual upper-tail determinant. The supplied row identity is for
the spatially reflected lower entries. -/
theorem hasDerivAt_edgeUpperDeterminant_adjacent_contact {n : ℕ} (I : Set ℝ)
    (p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x y : Fin (n + 1) → ℝ)
    (i : Fin n) (q : ℝ) (hcontact : x i.succ = x i.castSucc)
    (hrow :
      let R := fun k => edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
        (edgeReflectDensity (p k))
      ∀ j : Fin (n + 1),
        HasDerivAt
          (fun r => R i.succ ((i.succ.val : ℤ) - j.val) t r (-y j))
          (q * R i.castSucc ((i.succ.val : ℤ) - j.val - 1) t (-x i.castSucc) (-y j))
          (-x i.castSucc)) :
    HasDerivAt
      (fun r => edgeDeterminant (fun k => edgeUpperScalarEntry I (p k)) t
        (Function.update x i.succ r) y) 0 (x i.succ) := by
  let R := fun k => edgeLowerScalarEntry ((fun z : ℝ => -z) ⁻¹' I)
    (edgeReflectDensity (p k))
  have hr := hasDerivAt_edgeDeterminant_adjacent_contact R t (-x) (-y) i q
    (congrArg Neg.neg hcontact) hrow
  have hc := hr.comp (x i.succ) (hasDerivAt_neg' (x i.succ))
  rw [zero_mul] at hc
  convert hc using 1
  funext r
  rw [edgeUpperDeterminant_eq_spatial_reflection]
  have hu : -(Function.update x i.succ r) = Function.update (-x) i.succ (-r) := by
    funext k
    by_cases hk : k = i.succ
    · subst k
      simp
    · simp [hk]
  rw [hu]
  rfl

end InterlacingDiffusions
