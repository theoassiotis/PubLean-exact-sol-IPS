module

public import InfiniteDyson.FiniteGapDrift
public import LaguerreEvolution.Internal.JacobiGapRegularization

/-! Explicit globally bounded Lipschitz coefficients for the finite Dyson
cutoff equation. The scalar reciprocal cutoff is the literal pinned Laguerre
`jacobiGapRegularization δ r = r / max (δ²) (r²)`, with new global estimates.
Agreement with (1.1) holds whenever every active pair distance is at least δ. -/

@[expose] public section

open Set
open scoped BigOperators NNReal
open LaguerreGeneral.Internal

namespace InfiniteDyson

noncomputable section

/-- The pinned reciprocal cutoff is globally bounded, without restricting its argument to a cube. -/
theorem jacobiGapRegularization_global_bound (δ : ℝ) (hδ : 0 < δ) (u : ℝ) :
    |jacobiGapRegularization δ u| ≤ 1 / δ := by
  have hA : 0 < max (δ ^ 2) (u ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_left _ _)
  have hb : |u| * δ ≤ max (δ ^ 2) (u ^ 2) := by
    by_cases hu : |u| ≤ δ
    · have hm : |u| * δ ≤ δ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hu hδ.le]
      exact hm.trans (le_max_left _ _)
    · have hu' : δ ≤ |u| := le_of_not_ge hu
      calc
        |u| * δ ≤ |u| * |u| := mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
        _ = u ^ 2 := by rw [← pow_two, sq_abs]
        _ ≤ _ := le_max_right _ _
  rw [jacobiGapRegularization, abs_div, abs_of_pos hA]
  exact (div_le_div_iff₀ hA hδ).mpr (by simpa only [one_mul] using hb)

/-- A global Lipschitz estimate for the literal reciprocal cutoff. The
constant `3/δ²` follows from a denominator-max estimate and requires no
spatial clipping of the particle positions. -/
theorem jacobiGapRegularization_global_abs_sub_le (δ : ℝ) (hδ : 0 < δ) (u v : ℝ) :
    |jacobiGapRegularization δ u - jacobiGapRegularization δ v| ≤
      (3 / δ ^ 2) * |u - v| := by
  let A := max (δ ^ 2) (u ^ 2)
  let B := max (δ ^ 2) (v ^ 2)
  have hA : δ ^ 2 ≤ A := le_max_left _ _
  have hB : δ ^ 2 ≤ B := le_max_left _ _
  have hU : u ^ 2 ≤ A := le_max_right _ _
  have hV : v ^ 2 ≤ B := le_max_right _ _
  have hA0 : 0 < A := (sq_pos_of_pos hδ).trans_le hA
  have hB0 : 0 < B := (sq_pos_of_pos hδ).trans_le hB
  have hden : |A - B| ≤ |u - v| * (|u| + |v|) := by
    have hm : |A - B| ≤ |u ^ 2 - v ^ 2| := by
      simpa only [A, B, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_max (δ ^ 2)).dist_le_mul (u ^ 2) (v ^ 2)
    calc
      _ ≤ |u ^ 2 - v ^ 2| := hm
      _ = |u - v| * |u + v| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  have huv : 2 * |u| * |v| ≤ A + B := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have hDA : δ ^ 2 * A ≤ A * B := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hB hA0.le
  have hDB : δ ^ 2 * B ≤ A * B := mul_le_mul_of_nonneg_right hA hB0.le
  have hcross : δ ^ 2 * (|u| * |v|) ≤ A * B := by
    have hm := mul_le_mul_of_nonneg_left huv (sq_nonneg δ)
    nlinarith
  have hv2 : δ ^ 2 * v ^ 2 ≤ A * B :=
    (mul_le_mul_of_nonneg_left hV (sq_nonneg δ)).trans hDB
  have hratio : (|v| * (|u| + |v|)) / (A * B) ≤ 2 / δ ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos hA0 hB0) (sq_pos_of_pos hδ)).mpr
    nlinarith [sq_abs v]
  have he : u / A - v / B = (u - v) / A + v * (B - A) / (A * B) := by
    field_simp
    ring
  change |u / A - v / B| ≤ _
  rw [he]
  calc
    _ ≤ |(u - v) / A| + |v * (B - A) / (A * B)| := abs_add_le _ _
    _ = |u - v| / A + |v| * |A - B| / (A * B) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hA0, abs_of_pos (mul_pos hA0 hB0), abs_sub_comm B A]
    _ ≤ |u - v| / δ ^ 2 + |v| * (|u - v| * (|u| + |v|)) / (A * B) :=
      add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hA)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hden (abs_nonneg v)) (mul_pos hA0 hB0).le)
    _ = (1 / δ ^ 2) * |u - v| + |u - v| * ((|v| * (|u| + |v|)) / (A * B)) := by ring
    _ ≤ (1 / δ ^ 2) * |u - v| + |u - v| * (2 / δ ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (abs_nonneg _))
    _ = _ := by ring

/-- Global scalar Lipschitz coefficient for the reused reciprocal cutoff. -/
theorem jacobiGapRegularization_global_lipschitz (δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (3 / δ ^ 2)) (jacobiGapRegularization δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, Real.coe_toNNReal (3 / δ ^ 2) (by positivity)]
  exact jacobiGapRegularization_global_abs_sub_le δ hδ u v

/-- Finite-vector Dyson cutoff drift, with its zero diagonal included in the sum. -/
def dysonCutoffDrift {ι : Type*} [Fintype ι] (β δ : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  β / 2 * ∑ j, jacobiGapRegularization δ (z i - z j)

/-- Identity Brownian diffusion for the finite-vector Dyson cutoff equation. -/
def dysonUnitDiffusion {ι : Type*} [DecidableEq ι] (_z : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 1 else 0

/-- Every cutoff drift coordinate is uniformly bounded on the whole state space. -/
theorem dysonCutoffDrift_coordinate_bound {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) (z : ι → ℝ) (i : ι) :
    ‖dysonCutoffDrift β δ z i‖ ≤ |β| / 2 * (Fintype.card ι : ℝ) / δ := by
  rw [dysonCutoffDrift, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ |β| / 2 * ∑ j, |jacobiGapRegularization δ (z i - z j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ |β| / 2 * ∑ _j : ι, 1 / δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => jacobiGapRegularization_global_bound δ hδ _)) (by positivity)
    _ = _ := by simp; ring

/-- Uniform bound for the entire cutoff vector in the finite sup norm. -/
theorem dysonCutoffDrift_vector_bound {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) (z : ι → ℝ) :
    ‖dysonCutoffDrift β δ z‖ ≤ |β| / 2 * (Fintype.card ι : ℝ) / δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => dysonCutoffDrift_coordinate_bound β δ hδ z i

/-- Global coordinate Lipschitz bound suitable for finite-dimensional Picard iteration. -/
theorem dysonCutoffDrift_coordinate_lipschitz {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) (i : ι) :
    LipschitzWith (Real.toNNReal (3 * |β| * (Fintype.card ι : ℝ) / δ ^ 2))
      (fun z : ι → ℝ => dysonCutoffDrift β δ z i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hcoord (j : ι) : |x j - y j| ≤ dist x y := by
    simpa only [Real.dist_eq] using dist_le_pi_dist x y j
  have hgap (j : ι) : |(x i - x j) - (y i - y j)| ≤ 2 * dist x y := by
    rw [show (x i - x j) - (y i - y j) = (x i - y i) - (x j - y j) from by ring]
    exact (abs_sub _ _).trans (by linarith [hcoord i, hcoord j])
  have hterm (j : ι) :
      |jacobiGapRegularization δ (x i - x j) - jacobiGapRegularization δ (y i - y j)| ≤
        (3 / δ ^ 2) * (2 * dist x y) :=
    (jacobiGapRegularization_global_abs_sub_le δ hδ _ _).trans
      (mul_le_mul_of_nonneg_left (hgap j) (by positivity))
  rw [dysonCutoffDrift, dysonCutoffDrift, ← mul_sub, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib]
  calc
    _ ≤ |β| / 2 * ∑ j, |jacobiGapRegularization δ (x i - x j) - jacobiGapRegularization δ (y i - y j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ |β| / 2 * ∑ _j : ι, (3 / δ ^ 2) * (2 * dist x y) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hterm j)) (by positivity)
    _ = _ := by simp; ring

/-- Global finite-vector Lipschitz bound for the full cutoff drift. -/
theorem dysonCutoffDrift_vector_lipschitz {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (3 * |β| * (Fintype.card ι : ℝ) / δ ^ 2))
      (dysonCutoffDrift (ι := ι) β δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  exact fun i => (dysonCutoffDrift_coordinate_lipschitz β δ hδ i).dist_le_mul x y

/-- The cutoff agrees exactly with the unit-diffusion Dyson interaction away from collisions. -/
theorem dysonCutoffDrift_eq_reciprocal_sum {ι : Type*} [Fintype ι]
    (β δ : ℝ) (hδ : 0 < δ) (z : ι → ℝ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) (i : ι) :
    dysonCutoffDrift β δ z i = β / 2 * ∑ j, (z i - z j)⁻¹ := by
  classical
  unfold dysonCutoffDrift
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [jacobiGapRegularization_zero]
  · simpa only [one_div] using jacobiGapRegularization_eq_reciprocal δ hδ (z i - z j) (hgap i j hij)

/-- Agreement with the integer-labelled finite drift on any active finite row. -/
theorem dysonCutoffDrift_eq_finiteDrift (I : Finset ℤ) (β δ : ℝ) (hδ : 0 < δ)
    (x : ℤ → ℝ) (hgap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ |x i - x j|) (i : I) :
    dysonCutoffDrift β δ (fun j : I => x j) i = β / 2 * finiteDrift I x i := by
  rw [dysonCutoffDrift_eq_reciprocal_sum (ι := I) β δ hδ (fun j : I => x j)
    (fun (j k : I) hjk => hgap j j.property k k.property (fun he => hjk (Subtype.ext he))), finiteDrift_eq_sum]
  congr 1
  simpa only [Finset.attach_eq_univ] using Finset.sum_attach I (fun j => (x i - x j)⁻¹)

/-- Identity diffusion coordinates are globally Lipschitz with constant zero. -/
theorem dysonUnitDiffusion_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    LipschitzWith 0 (fun z : ι → ℝ => dysonUnitDiffusion z i j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [dysonUnitDiffusion]

/-- Identity diffusion coordinates are uniformly bounded by one. -/
theorem dysonUnitDiffusion_bound {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (i j : ι) :
    ‖dysonUnitDiffusion z i j‖ ≤ 1 := by
  unfold dysonUnitDiffusion
  split_ifs <;> norm_num

/-- These are exactly the four coefficient hypotheses of the pinned
`MatrixBougerol.GeneralL2PicardSDE.exists_general_sde`: coordinate Lipschitz
bounds and linear growth for the actual drift and diffusion functions.
No stochastic existence theorem is imported or asserted here. -/
theorem dysonCutoff_picard_coefficients (n : ℕ) (β δ : ℝ) (hδ : 0 < δ) :
    ∃ Lb Lσ Cb Cσ : ℝ≥0,
      (∀ i : Fin n, LipschitzWith Lb (fun z : Fin n → ℝ => dysonCutoffDrift β δ z i)) ∧
      (∀ i j : Fin n, LipschitzWith Lσ (fun z : Fin n → ℝ => dysonUnitDiffusion z i j)) ∧
      (∀ (z : Fin n → ℝ) i, ‖dysonCutoffDrift β δ z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖)) ∧
      (∀ (z : Fin n → ℝ) i j, ‖dysonUnitDiffusion z i j‖ ≤ (Cσ : ℝ) * (1 + ‖z‖)) := by
  let C := |β| / 2 * (n : ℝ) / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.toNNReal (3 * |β| * (n : ℝ) / δ ^ 2), 0, Real.toNNReal C, 1, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Fintype.card_fin] using dysonCutoffDrift_coordinate_lipschitz β δ hδ i
  · exact fun i j => dysonUnitDiffusion_lipschitz i j
  · intro z i
    rw [Real.coe_toNNReal C hC]
    have hb : ‖dysonCutoffDrift β δ z i‖ ≤ C := by
      simpa only [Fintype.card_fin] using dysonCutoffDrift_coordinate_bound β δ hδ z i
    exact hb.trans (by nlinarith [mul_nonneg hC (norm_nonneg z)])
  · intro z i j
    simpa only [NNReal.coe_one, one_mul] using
      (dysonUnitDiffusion_bound z i j).trans (le_add_of_nonneg_right (norm_nonneg z))

end
end InfiniteDyson
