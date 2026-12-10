import VandermondeWeightedTestsConsumer

open ExactSolIPS
open scoped BigOperators

noncomputable section

namespace ExactSolIPS

/-- Weighting the coordinates by their ranks makes the total reciprocal
drift nonnegative. This gives a local occupation bound without assuming a
single collision cluster at the initial time. -/
theorem inverse_gap_le_rank_weighted_reciprocal_sum {N : ℕ} {x : Fin N → ℝ}
    (hx : StrictMono x) (i j : Fin N) (hij : i < j) :
    (x j-x i)⁻¹ ≤ 2 * ∑ k : Fin N, (k.val : ℝ) *
      ∑ l ∈ Finset.univ.erase k, (x k-x l)⁻¹ := by
  let F (k l : Fin N) := (k.val : ℝ) / (x k-x l)
  let G (k l : Fin N) := ((k.val : ℝ) - (l.val : ℝ)) / (x k-x l)
  have hF (k : Fin N) :
      (k.val : ℝ) * ∑ l ∈ Finset.univ.erase k, (x k-x l)⁻¹ = ∑ l : Fin N, F k l := by
    simp_rw [Finset.mul_sum,← div_eq_mul_inv]
    unfold F
    apply Finset.sum_erase (f := fun l : Fin N => (k.val : ℝ)/(x k-x l))
    simp
  have hSwap : (∑ k : Fin N, ∑ l : Fin N, F l k) = ∑ k : Fin N, ∑ l : Fin N, F k l :=
    Finset.sum_comm
  have hG (k l : Fin N) : G k l = F k l + F l k := by
    unfold G F
    rw [show x l-x k = -(x k-x l) by ring,div_neg,sub_div]
    ring
  have hSum : (∑ k : Fin N, ∑ l : Fin N, G k l) =
      2 * ∑ k : Fin N, (k.val : ℝ) * ∑ l ∈ Finset.univ.erase k, (x k-x l)⁻¹ := by
    simp_rw [hG,hF,Finset.sum_add_distrib]
    rw [hSwap,two_mul]
  have hPos (k l : Fin N) : 0 ≤ G k l := by
    unfold G
    rcases lt_trichotomy k l with h | rfl | h
    · exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h.le)) (sub_nonpos.mpr (hx h).le)
    · simp
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)) (sub_nonneg.mpr (hx h).le)
  have hPart : G j i ≤ ∑ k : Fin N, ∑ l : Fin N, G k l := by
    apply (Finset.single_le_sum (f := G j) (fun l _ => hPos j l) (Finset.mem_univ i)).trans
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hPos k l) (Finset.mem_univ j)
  have hCoef : (1:ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have hh : i.val + 1 ≤ j.val := hij
    have hh' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hh
    linarith
  rw [← hSum]
  apply le_trans _ hPart
  simpa only [G,one_div] using div_le_div_of_nonneg_right hCoef (sub_pos.mpr (hx hij)).le

def rankWeightedCoordinateTest {N : ℕ} (φ : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (i.val : ℝ) * φ (x i)

private theorem deriv_rankWeightedCoordinateTest {N : ℕ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (x : Fin N → ℝ) (i : Fin N) :
    deriv (coordinateSection (rankWeightedCoordinateTest φ) x i) (x i) =
      (i.val : ℝ) * deriv φ (x i) := by
  have he (s : ℝ) : coordinateSection (rankWeightedCoordinateTest φ) x i s =
      (i.val : ℝ) * φ s + ∑ j ∈ Finset.univ.erase i, (j.val : ℝ) * φ (x j) := by
    unfold coordinateSection rankWeightedCoordinateTest
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [funext he]
  exact (((hφ (x i)).hasDerivAt.const_mul (i.val : ℝ)).add_const _).deriv

/-- On a compact chart the derivative of the scale test can be chosen
as (1/a). Its positive repulsive generator part controls every gap. -/
theorem inverse_gap_le_rankWeightedCoordinateTest_generator {N : ℕ}
    (C : Coefficients) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {x : Fin N → ℝ}
    (hx : StrictMono x) (ha : ∀ k, 0 < C.a (x k)) (hScale : ∀ k, deriv φ (x k) = (C.a (x k))⁻¹)
    (i j : Fin N) (hij : i < j) :
    (x j-x i)⁻¹ ≤ realRepulsiveGenerator C (rankWeightedCoordinateTest φ) x -
      realVectorGenerator C (rankWeightedCoordinateTest φ) x := by
  have hEq : realRepulsiveGenerator C (rankWeightedCoordinateTest φ) x -
      realVectorGenerator C (rankWeightedCoordinateTest φ) x =
      2 * ∑ k : Fin N, (k.val : ℝ) * ∑ l ∈ Finset.univ.erase k, (x k-x l)⁻¹ := by
    unfold realRepulsiveGenerator realVectorGenerator
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [deriv_rankWeightedCoordinateTest hφ x k,hScale k]
    unfold repulsiveDrift
    simp only [one_div]
    field_simp [(ha k).ne']
    ring
  rw [hEq]
  exact inverse_gap_le_rank_weighted_reciprocal_sum hx i j hij

#print axioms inverse_gap_le_rank_weighted_reciprocal_sum
#print axioms inverse_gap_le_rankWeightedCoordinateTest_generator

end ExactSolIPS
