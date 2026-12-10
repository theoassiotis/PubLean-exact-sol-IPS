module

public import InfiniteDyson.Stieltjes
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Deterministic finite-resolvent algebra for Assiotis–Li, Lemma 8.22,
(8.68)–(8.71). No stochastic-calculus assumptions enter these identities. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A real pole cannot meet the upper half-plane, as used in (8.68)–(8.71). -/
theorem real_sub_ne_zero_of_mem_upperHalfPlane (x : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : (x : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im (sub_eq_zero.mp h)
  have hz' : 0 < z.im := hz
  simp only [Complex.ofReal_im] at him
  exact (ne_of_gt hz') him.symm

/-- The spectral derivative of one resolvent in (8.68)–(8.71). -/
theorem hasDerivAt_resolvent (x : ℝ) {z : ℂ} (hz : (x : ℂ) - z ≠ 0) :
    HasDerivAt (resolvent x) (resolvent x z ^ 2) z := by
  have h := ((hasDerivAt_const z (x : ℂ)).sub (hasDerivAt_id z)).inv hz
  convert! h using 1
  simp [resolvent, inv_pow]

/-- First derivative of the finite transform, used in (8.70)–(8.71). -/
theorem hasDerivAt_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    HasDerivAt (finiteStieltjes I x) (∑ i ∈ I, resolvent (x i) z ^ 2) z := by
  convert! (HasDerivAt.fun_sum (u := I)
    (fun i hi => hasDerivAt_resolvent (x i) (hz i hi))) using 1

/-- First derivative identity in the finite algebra of (8.70)–(8.71). -/
theorem deriv_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    deriv (finiteStieltjes I x) z = ∑ i ∈ I, resolvent (x i) z ^ 2 :=
  (hasDerivAt_finiteStieltjes I x hz).deriv

/-- Derivative of the square-resolvent sum in (8.70)–(8.71). -/
theorem hasDerivAt_sum_resolvent_sq (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    HasDerivAt (fun w => ∑ i ∈ I, resolvent (x i) w ^ 2)
      (2 * ∑ i ∈ I, resolvent (x i) z ^ 3) z := by
  convert (HasDerivAt.fun_sum (u := I)
    (fun i hi => (hasDerivAt_resolvent (x i) (hz i hi)).pow 2)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Second derivative of the finite transform in (8.70)–(8.71). -/
theorem deriv_deriv_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    deriv (deriv (finiteStieltjes I x)) z =
      2 * ∑ i ∈ I, resolvent (x i) z ^ 3 := by
  have he : deriv (finiteStieltjes I x) =ᶠ[𝓝 z]
      (fun w => ∑ i ∈ I, resolvent (x i) w ^ 2) := by
    have hn : ∀ᶠ w in 𝓝 z, ∀ i ∈ I, (x i : ℂ) - w ≠ 0 := by
      apply (eventually_all_finset I).2
      intro i hi
      filter_upwards [eventually_ne_nhds (Ne.symm (sub_ne_zero.mp (hz i hi)))] with w hw
      exact sub_ne_zero.mpr (Ne.symm hw)
    filter_upwards [hn] with w hw using deriv_finiteStieltjes I x hw
  rw [he.deriv_eq]
  exact (hasDerivAt_sum_resolvent_sq I x hz).deriv

/-- The square-transform derivative in (8.70)–(8.71). -/
theorem deriv_sq_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    deriv (fun w => finiteStieltjes I x w ^ 2) z =
      2 * finiteStieltjes I x z * (∑ i ∈ I, resolvent (x i) z ^ 2) := by
  convert! ((hasDerivAt_finiteStieltjes I x hz).pow 2).deriv using 1
  simp

/-- Avoidance of the finitely many poles persists in a neighborhood. -/
theorem eventually_finiteStieltjes_no_poles (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0) :
    ∀ᶠ w in 𝓝 z, ∀ i ∈ I, (x i : ℂ) - w ≠ 0 := by
  apply (eventually_all_finset I).2
  intro i hi
  filter_upwards [eventually_ne_nhds (Ne.symm (sub_ne_zero.mp (hz i hi)))] with w hw
  exact sub_ne_zero.mpr (Ne.symm hw)

/-- The finite divided difference is the product-resolvent sum, including
its diagonal extension in (8.71) and (8.75)–(8.77). -/
theorem dividedDifference_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z w : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0)
    (hw : ∀ i ∈ I, (x i : ℂ) - w ≠ 0) :
    dividedDifference (finiteStieltjes I x) z w =
      ∑ i ∈ I, resolvent (x i) z * resolvent (x i) w := by
  classical
  by_cases hzw : z = w
  · subst w
    simp only [dividedDifference, ↓reduceIte, deriv_finiteStieltjes I x hz, pow_two]
  · simp only [dividedDifference, hzw, ↓reduceIte, finiteStieltjes,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [resolvent]
    field_simp [hz i hi, hw i hi, sub_ne_zero.mpr hzw]
    ring

/-- The derivative in the second variable of the finite divided difference;
this remains valid on the diagonal in (8.75)–(8.77). -/
theorem hasDerivAt_dividedDifference_finiteStieltjes_right
    (I : Finset ℤ) (x : ℤ → ℝ) {z w : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0)
    (hw : ∀ i ∈ I, (x i : ℂ) - w ≠ 0) :
    HasDerivAt (dividedDifference (finiteStieltjes I x) z)
      (∑ i ∈ I, resolvent (x i) z * resolvent (x i) w ^ 2) w := by
  have hk : HasDerivAt (fun v => ∑ i ∈ I, resolvent (x i) z * resolvent (x i) v)
      (∑ i ∈ I, resolvent (x i) z * resolvent (x i) w ^ 2) w := by
    convert! (HasDerivAt.fun_sum (u := I) (fun i hi =>
      (hasDerivAt_resolvent (x i) (hw i hi)).const_mul (resolvent (x i) z))) using 1
  apply hk.congr_of_eventuallyEq
  filter_upwards [eventually_finiteStieltjes_no_poles I x hw] with v hv
  exact dividedDifference_finiteStieltjes I x hz hv

/-- Reflection across the real line fixes a finite real-pole Stieltjes
transform, justifying both arguments of (8.76)–(8.77). -/
theorem reflected_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) :
    reflected (finiteStieltjes I x) = finiteStieltjes I x := by
  funext z
  by_cases hz : z.im < 0
  · simp [reflected, hz, finiteStieltjes, resolvent]
  · simp [reflected, hz]

/-- Finite mixed divided-difference derivative in (8.75)–(8.77), including
coincident arguments and the reflected argument used for the conjugate bracket. -/
theorem covarianceDensity_finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) {z w : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0)
    (hw : ∀ i ∈ I, (x i : ℂ) - w ≠ 0) :
    covarianceDensity (finiteStieltjes I x) z w =
      ∑ i ∈ I, resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2 := by
  rw [covarianceDensity, reflected_finiteStieltjes]
  have he : (fun v => deriv (dividedDifference (finiteStieltjes I x) v) w) =ᶠ[𝓝 z]
      (fun v => ∑ i ∈ I, resolvent (x i) v * resolvent (x i) w ^ 2) := by
    filter_upwards [eventually_finiteStieltjes_no_poles I x hz] with v hv
    exact (hasDerivAt_dividedDifference_finiteStieltjes_right I x hv hw).deriv
  rw [he.deriv_eq]
  have hk : HasDerivAt
      (fun v => ∑ i ∈ I, resolvent (x i) v * resolvent (x i) w ^ 2)
      (∑ i ∈ I, resolvent (x i) z ^ 2 * resolvent (x i) w ^ 2) z := by
    convert! (HasDerivAt.fun_sum (u := I) (fun i hi =>
      (hasDerivAt_resolvent (x i) (hz i hi)).mul_const (resolvent (x i) w ^ 2))) using 1
  exact hk.deriv

/-- Symmetrization of the ordered interaction sum in (8.70). The erased
inner index set is the paper's sum over distinct active labels. -/
theorem finite_resolvent_interaction (I : Finset ℤ) (x : ℤ → ℝ) {z : ℂ}
    (hz : ∀ i ∈ I, (x i : ℂ) - z ≠ 0)
    (hx : Set.InjOn x (↑I : Set ℤ)) :
    (∑ i ∈ I, ∑ j ∈ I.erase i,
      resolvent (x i) z ^ 2 / ((x i : ℂ) - (x j : ℂ))) =
      (∑ i ∈ I, resolvent (x i) z ^ 3) -
        finiteStieltjes I x z * (∑ i ∈ I, resolvent (x i) z ^ 2) := by
  classical
  let r : ℤ → ℂ := fun i => resolvent (x i) z
  let q : ℤ → ℤ → ℂ := fun i j => r i ^ 2 / ((x i : ℂ) - (x j : ℂ))
  have hpair (i : ℤ) (hi : i ∈ I) (j : ℤ) (hj : j ∈ I) :
      q i j + q j i = (if i = j then 2 * r i ^ 3 else 0) -
        r i ^ 2 * r j - r j ^ 2 * r i := by
    by_cases hij : i = j
    · subst j
      simp [q]
      ring
    · have hdiff : (x i : ℂ) - (x j : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (fun he => hij (hx hi hj he)))
      have hdiff' : (x j : ℂ) - (x i : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hdiff))
      simp only [hij, ↓reduceIte]
      dsimp [q, r, resolvent]
      field_simp [hz i hi, hz j hj, hdiff, hdiff']
      ring
  have hsum := Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => hpair i hi j hj))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hdiag : (∑ i ∈ I, ∑ j ∈ I, if i = j then 2 * r i ^ 3 else 0) =
      2 * ∑ i ∈ I, r i ^ 3 := by
    simp only [Finset.sum_ite_eq]
    simpa using (Finset.mul_sum I (fun i => r i ^ 3) 2).symm
  have hprod : (∑ i ∈ I, ∑ j ∈ I, r i ^ 2 * r j) =
      (∑ i ∈ I, r i ^ 2) * (∑ i ∈ I, r i) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hprod' : (∑ i ∈ I, ∑ j ∈ I, r j ^ 2 * r i) =
      (∑ i ∈ I, r i ^ 2) * (∑ i ∈ I, r i) := by
    rw [Finset.sum_comm]
    exact hprod
  have hswap : (∑ i ∈ I, ∑ j ∈ I, q j i) = ∑ i ∈ I, ∑ j ∈ I, q i j :=
    Finset.sum_comm
  rw [hdiag, hprod, hprod', hswap] at hsum
  have hfull : (∑ i ∈ I, ∑ j ∈ I, q i j) =
      (∑ i ∈ I, r i ^ 3) - (∑ i ∈ I, r i) * (∑ i ∈ I, r i ^ 2) := by
    apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num))
    calc
      2 * (∑ i ∈ I, ∑ j ∈ I, q i j) =
          (∑ i ∈ I, ∑ j ∈ I, q i j) + (∑ i ∈ I, ∑ j ∈ I, q i j) := by ring
      _ = 2 * (∑ i ∈ I, r i ^ 3) -
          (∑ i ∈ I, r i ^ 2) * (∑ i ∈ I, r i) -
          (∑ i ∈ I, r i ^ 2) * (∑ i ∈ I, r i) := hsum
      _ = _ := by ring
  change (∑ i ∈ I, ∑ j ∈ I.erase i, q i j) =
    (∑ i ∈ I, r i ^ 3) - (∑ i ∈ I, r i) * (∑ i ∈ I, r i ^ 2)
  rw [← hfull]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi]
  simp [q]

/-- Deterministic drift identity in (8.68)–(8.71), with precisely the sign
and factor from the finite Dyson interaction and the Itô correction. -/
theorem finiteStieltjes_burgersDrift (I : Finset ℤ) (x : ℤ → ℝ) (β : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) (hx : Set.InjOn x (↑I : Set ℤ)) :
    (∑ i ∈ I, resolvent (x i) z ^ 3) - (β : ℂ) / 2 *
      (∑ i ∈ I, ∑ j ∈ I.erase i,
        resolvent (x i) z ^ 2 / ((x i : ℂ) - (x j : ℂ))) =
      burgersDrift β (finiteStieltjes I x) z := by
  have hn : ∀ i ∈ I, (x i : ℂ) - z ≠ 0 :=
    fun i _ => real_sub_ne_zero_of_mem_upperHalfPlane (x i) hz
  rw [finite_resolvent_interaction I x hn hx, burgersDrift,
    deriv_sq_finiteStieltjes I x hn, deriv_deriv_finiteStieltjes I x hn]
  ring

end
end InfiniteDyson
