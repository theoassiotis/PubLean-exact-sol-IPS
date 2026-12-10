import VandermondeWeightedTestsConsumer

open Function
open scoped BigOperators ContDiff

noncomputable section

namespace ExactSolIPS

private theorem deriv_real_square_fun : deriv (fun r : ℝ => r*r) = fun r => 2*r := by
  funext r
  have hd : HasDerivAt (fun v : ℝ => v*v) (1*r+r*1) r :=
    (hasDerivAt_id r).mul (hasDerivAt_id r)
  rw [hd.deriv]
  ring

private theorem deriv_real_coord_section {N : ℕ} (x : Fin N → ℝ) (i k : Fin N) :
    deriv (coordinateSection (fun y => y i) x k) = fun _ => if k = i then 1 else 0 := by
  by_cases hki : k = i
  · subst k
    have he : coordinateSection (fun y => y i) x i = id := by
      funext r
      simp [coordinateSection]
    simp [he]
  · have he : coordinateSection (fun y => y i) x k = fun _ => x i := by
      funext r
      simp [coordinateSection,Ne.symm hki]
    simp [he,hki]

/-- The linear coordinate identifies the singular first-order term in (25). -/
theorem realRepulsiveGenerator_coordinate {N : ℕ} (C : Coefficients) (x : Fin N → ℝ) (i : Fin N) :
    realRepulsiveGenerator C (fun y => y i) x = repulsiveDrift C i x := by
  simp [realRepulsiveGenerator,deriv_real_coord_section,mul_ite]

/-- The quadratic coordinate test identifies the diagonal variance rate
`2a`; the two distinct coordinates have zero cross variance. -/
theorem realRepulsiveGenerator_coordinate_product {N : ℕ} (C : Coefficients) (x : Fin N → ℝ)
    (i j : Fin N) :
    realRepulsiveGenerator C (fun y => y i * y j) x =
      repulsiveDrift C i x * x j + x i * repulsiveDrift C j x +
        if i = j then 2 * C.a (x i) else 0 := by
  unfold realRepulsiveGenerator
  calc
    _ = ∑ k : Fin N, ((if k = i then repulsiveDrift C i x * x j else 0) +
        (if k = j then x i * repulsiveDrift C j x else 0) +
        if i = j ∧ k = i then 2 * C.a (x i) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst i
        subst j
        have he : coordinateSection (fun y => y k * y k) x k = fun r => r*r := by
          funext r
          simp [coordinateSection]
        rw [he,deriv_real_square_fun]
        have hd : deriv (fun r : ℝ => 2*r) (x k) = 2 := by
          simpa only [id_eq,mul_one] using ((hasDerivAt_id (x k)).const_mul 2).deriv
        rw [hd]
        simp only [and_self,ite_true]
        ring
      · subst k
        have he : coordinateSection (fun y => y i * y j) x i = fun r => r * x j := by
          funext r
          simp [coordinateSection,Ne.symm hkj]
        have hd : deriv (fun r : ℝ => r * x j) = fun _ => x j := by
          funext r
          simpa only [id_eq,one_mul] using ((hasDerivAt_id r).mul_const (x j)).deriv
        rw [he,hd]
        simp [hkj]
      · subst k
        have he : coordinateSection (fun y => y i * y j) x j = fun r => x i * r := by
          funext r
          simp [coordinateSection,Ne.symm hki]
        have hd : deriv (fun r : ℝ => x i * r) = fun _ => x i := by
          funext r
          simpa only [id_eq,mul_one] using ((hasDerivAt_id r).const_mul (x i)).deriv
        rw [he,hd]
        simp [hki,mul_comm]
      · have he : coordinateSection (fun y => y i * y j) x k = fun _ => x i * x j := by
          funext r
          simp [coordinateSection,Ne.symm hki,Ne.symm hkj]
        rw [he]
        simp [hki,hkj]
    _ = _ := by
      by_cases hij : i = j <;> simp [Finset.sum_add_distrib,hij]

#print axioms realRepulsiveGenerator_coordinate
#print axioms realRepulsiveGenerator_coordinate_product

end ExactSolIPS
