module

public import InfiniteDyson.FiniteGapDrift
public import LaguerreEvolution.Internal.JacobiLogVandermondeSourceJets

/-! Deterministic finite Dyson generator identities for the square radius
and logarithmic Vandermonde barriers used for the finite equation (1.1).
The smooth logarithmic test and its source jets are reused from the pinned
Laguerre package; the Dyson pair/triple cancellations are proved here. -/

@[expose] public section

open Set
open scoped BigOperators

namespace InfiniteDyson

noncomputable section

/-- The ordered-pair reciprocal interaction has exact weighted sum N(N−1)/2. -/
theorem sum_weighted_reciprocal_eq_card {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hx : Set.InjOn x (↑I : Set ι)) :
    (∑ i ∈ I, ∑ j ∈ I, x i * (x i - x j)⁻¹) = (I.card : ℝ) * ((I.card : ℝ) - 1) / 2 := by
  classical
  let q := fun i j => x i * (x i - x j)⁻¹
  have hp (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      q i j + q j i = if i = j then 0 else 1 := by
    by_cases hij : i = j
    · subst j
      simp [q]
    · have hd : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx hi hj h))
      have hd' : x j - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
      simp only [hij, ↓reduceIte]
      dsimp [q]
      field_simp
      ring
  have hcount : (∑ i ∈ I, ∑ j ∈ I, if i = j then (0 : ℝ) else 1) =
      (I.card : ℝ) * ((I.card : ℝ) - 1) := by
    have hf (i j : ι) : (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
      split_ifs <;> norm_num
    simp_rw [hf, Finset.sum_sub_distrib]
    simp
    ring
  have hs := Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hp i hi j hj))
  simp only [Finset.sum_add_distrib] at hs
  have hswap : (∑ i ∈ I, ∑ j ∈ I, q j i) = ∑ i ∈ I, ∑ j ∈ I, q i j := Finset.sum_comm
  rw [hswap, hcount] at hs
  change (∑ i ∈ I, ∑ j ∈ I, q i j) = _
  linarith

/-- The reciprocal triple cycle cancels exactly for distinct particles. -/
theorem reciprocal_triple_cycle (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a - b)⁻¹ * (a - c)⁻¹ + (b - c)⁻¹ * (b - a)⁻¹ +
      (c - a)⁻¹ * (c - b)⁻¹ = 0 := by
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]
  ring

/-- Triple reciprocal cancellation identifies the interaction's squared
norm with the sum of squared inverse distances. -/
theorem sum_sq_reciprocal_sum_eq_sum_reciprocal_sq {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (hx : Set.InjOn x (↑I : Set ι)) :
    (∑ i ∈ I, (∑ j ∈ I, (x i - x j)⁻¹) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, ((x i - x j)⁻¹) ^ 2 := by
  classical
  let r := fun i j => (x i - x j)⁻¹
  let R := fun i j k => if j = k then (0 : ℝ) else r i j * r i k
  let S := ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, R i j k
  have hcyc (Q : ι → ι → ι → ℝ) :
      (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, Q j k i) = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, Q i j k := by
    change (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, Q j k i) = ∑ j ∈ I, ∑ k ∈ I, ∑ i ∈ I, Q j k i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hc1 : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, R j k i) = S := hcyc R
  have hc2 : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, R k i j) = S :=
    (hcyc (fun i j k => R j k i)).trans hc1
  have hp (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (k : ι) (hk : k ∈ I) :
      R i j k + R j k i + R k i j = 0 := by
    by_cases hij : i = j
    · subst j
      simp [R, r]
    by_cases hik : i = k
    · subst k
      simp [R, r]
    by_cases hjk : j = k
    · subst k
      simp [R, r]
    simpa only [R, r, hjk, Ne.symm hik, hij, ↓reduceIte] using
      reciprocal_triple_cycle (x i) (x j) (x k)
        (fun h => hij (hx hi hj h)) (fun h => hik (hx hi hk h)) (fun h => hjk (hx hj hk h))
  have hs := Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
    Finset.sum_congr rfl (fun k hk => hp i hi j hj k hk)))
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at hs
  rw [hc1, hc2] at hs
  have hS : S = 0 := by change S + S + S = 0 at hs; linarith
  have hrow (i : ι) : (∑ j ∈ I, ∑ k ∈ I, R i j k) =
      (∑ j ∈ I, r i j) ^ 2 - ∑ j ∈ I, r i j ^ 2 := by
    have he (j k : ι) : R i j k = r i j * r i k - (if j = k then r i j ^ 2 else 0) := by
      by_cases hjk : j = k
      · subst k
        simp only [R, ↓reduceIte]
        ring
      · simp only [R, hjk, ↓reduceIte, sub_zero]
    have hdiag : (∑ j ∈ I, ∑ k ∈ I, if j = k then r i j ^ 2 else 0) = ∑ j ∈ I, r i j ^ 2 := by simp
    have hprod : (∑ j ∈ I, ∑ k ∈ I, r i j * r i k) = (∑ j ∈ I, r i j) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
    simp_rw [he, Finset.sum_sub_distrib]
    rw [hdiag, hprod]
  have he : (∑ i ∈ I, (∑ j ∈ I, r i j) ^ 2) - (∑ i ∈ I, ∑ j ∈ I, r i j ^ 2) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← hrow]
    exact hS
  exact sub_eq_zero.mp he

/-- Square-radius drift coefficient of the finite equation (1.1). -/
theorem finiteDyson_square_radius_drift (I : Finset ℤ) (x : ℤ → ℝ) (β : ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) :
    (∑ i ∈ I, ((2 * x i) * (β / 2 * finiteDrift I x i) + (1 / 2 : ℝ) * 2)) =
      (I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1) := by
  have hpair : (∑ i ∈ I, x i * finiteDrift I x i) = (I.card : ℝ) * ((I.card : ℝ) - 1) / 2 := by
    simpa only [finiteDrift_eq_sum, Finset.mul_sum] using sum_weighted_reciprocal_eq_card I x hx.injOn
  calc
    _ = β * (∑ i ∈ I, x i * finiteDrift I x i) + (I.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · simp
    _ = _ := by rw [hpair]; ring

/-- Exact sum-of-squares identity in the existing integer-labelled interaction. -/
theorem sum_finiteDrift_sq_eq_inverse_sq (I : Finset ℤ) (x : ℤ → ℝ)
    (hx : Set.InjOn x (↑I : Set ℤ)) :
    (∑ i ∈ I, finiteDrift I x i ^ 2) = ∑ i ∈ I, ∑ j ∈ I.erase i, ((x i - x j)⁻¹) ^ 2 := by
  have he := sum_sq_reciprocal_sum_eq_sum_reciprocal_sq I x hx
  simp only [← finiteDrift_eq_sum] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Finset.sum_erase I (a := i) (f := fun j => ((x i - x j)⁻¹) ^ 2) (by simp)).symm

/-- The finite log-Vandermonde generator coefficient, including the critical
β=1 cancellation, is exactly `(β−1)/2 * Σ μᵢ²`. -/
theorem finiteDyson_log_vandermonde_drift (I : Finset ℤ) (x : ℤ → ℝ) (β : ℝ)
    (hx : Set.InjOn x (↑I : Set ℤ)) :
    (∑ i ∈ I, finiteDrift I x i * (β / 2 * finiteDrift I x i)) +
      (1 / 2 : ℝ) * (∑ i ∈ I, -(∑ j ∈ I.erase i, ((x i - x j)⁻¹) ^ 2)) =
      (β - 1) / 2 * ∑ i ∈ I, finiteDrift I x i ^ 2 := by
  have he := sum_finiteDrift_sq_eq_inverse_sq I x hx
  rw [Finset.sum_neg_distrib, ← he]
  have hm : (∑ i ∈ I, finiteDrift I x i * (β / 2 * finiteDrift I x i)) =
      β / 2 * ∑ i ∈ I, finiteDrift I x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hm]
  ring

/-- The pinned literal C² log-Vandermonde cutoff has exactly the finite
Dyson generator at every state whose minimum pair distance is at least δ.
This consumes actual first and second source jets, rather than assuming them. -/
theorem smooth_log_vandermonde_dyson_generator (n : ℕ) (δ β : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    (∑ i, LaguerreGeneral.Internal.vectorPartial
      (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i z *
        (β / 2 * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹)) +
      (1 / 2 : ℝ) * (∑ i, LaguerreGeneral.Internal.vectorSecondPartial
        (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i i z) =
      (β - 1) / 2 * ∑ i, (∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) ^ 2 := by
  let g := fun i => ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹
  let H := fun i => ∑ j ∈ Finset.univ.erase i, ((z i - z j)⁻¹) ^ 2
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have h := hgap i j hij
    rw [he, sub_self, abs_zero] at h
    exact (not_le_of_gt hδ) h
  have hj (i : Fin n) := LaguerreGeneral.Internal.jacobiSmoothLogVandermonde_source_jets n δ hδ z hgap i
  have hg (i : Fin n) : LaguerreGeneral.Internal.vectorPartial
      (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i z = g i := by
    simpa only [g, one_div] using (hj i).1
  have hH (i : Fin n) : LaguerreGeneral.Internal.vectorSecondPartial
      (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i i z = -H i := by
    simpa only [H, one_div, ← inv_pow] using (hj i).2
  have herase (i : Fin n) : (∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) = ∑ j, (z i - z j)⁻¹ :=
    Finset.sum_erase _ (a := i) (f := fun j => (z i - z j)⁻¹) (by simp)
  have herase2 (i : Fin n) : (∑ j ∈ Finset.univ.erase i, ((z i - z j)⁻¹) ^ 2) =
      ∑ j, ((z i - z j)⁻¹) ^ 2 :=
    Finset.sum_erase _ (a := i) (f := fun j => ((z i - z j)⁻¹) ^ 2) (by simp)
  have he : (∑ i, g i ^ 2) = ∑ i, H i := by
    simp only [g, H, herase, herase2]
    exact sum_sq_reciprocal_sum_eq_sum_reciprocal_sq Finset.univ z (fun _ _ _ _ h => hinj h)
  simp only [hg, hH, Finset.sum_neg_distrib]
  change (∑ i, g i * (β / 2 * g i)) + (1 / 2 : ℝ) * -(∑ i, H i) = _
  rw [← he]
  have hm : (∑ i, g i * (β / 2 * g i)) = β / 2 * ∑ i, g i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hm]
  ring

/-- The same imported global C² cutoff agrees with the literal pair-log
Vandermonde barrier at every separated state. -/
theorem smooth_log_vandermonde_eq_pair_log (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ z =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |z i - z j| := by
  unfold LaguerreGeneral.Internal.jacobiSmoothLogVandermonde
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  exact (LaguerreGeneral.Internal.jacobiSmoothLogGap_log_jets δ hδ (z i - z j)
    (hgap i j (Finset.ne_of_mem_erase hj).symm)).1

/-- For β ≥ 1, the exact logarithmic barrier drift is nonnegative. -/
theorem finiteDyson_log_vandermonde_drift_nonneg (I : Finset ℤ) (x : ℤ → ℝ) (β : ℝ)
    (hβ : 1 ≤ β) (hx : Set.InjOn x (↑I : Set ℤ)) :
    0 ≤ (∑ i ∈ I, finiteDrift I x i * (β / 2 * finiteDrift I x i)) +
      (1 / 2 : ℝ) * (∑ i ∈ I, -(∑ j ∈ I.erase i, ((x i - x j)⁻¹) ^ 2)) := by
  rw [finiteDyson_log_vandermonde_drift I x β hx]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hβ) (by norm_num))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The actual global C² cutoff test has nonnegative Dyson generator above
the gap threshold, including the critical β=1 case. -/
theorem smooth_log_vandermonde_dyson_generator_nonneg (n : ℕ) (δ β : ℝ)
    (hδ : 0 < δ) (hβ : 1 ≤ β) (z : Fin n → ℝ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    0 ≤ (∑ i, LaguerreGeneral.Internal.vectorPartial
      (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i z *
        (β / 2 * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹)) +
      (1 / 2 : ℝ) * (∑ i, LaguerreGeneral.Internal.vectorSecondPartial
        (LaguerreGeneral.Internal.jacobiSmoothLogVandermonde n δ) i i z) := by
  rw [smooth_log_vandermonde_dyson_generator n δ β hδ z hgap]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hβ) (by norm_num))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

end
end InfiniteDyson
