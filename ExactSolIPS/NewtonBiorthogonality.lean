module

public import ExactSolIPS.VandermondeFlow
public import ExactSolIPS.TransitionExpectations
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

open Polynomial MeasureTheory
open scoped BigOperators

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Real monic Newton polynomials have the prescribed degree. -/
theorem monic_realNewtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (realNewtonTerminalPolynomial x j).Monic := by
  apply monic_prod_of_monic
  intro k _
  exact monic_X_sub_C _

@[simp] theorem natDegree_realNewtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (realNewtonTerminalPolynomial x j).natDegree = j.val := by
  unfold realNewtonTerminalPolynomial
  rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hs : Finset.univ.filter (fun k : Fin N => k < j) = Finset.Iio j := by
    ext k
    simp
  rw [hs, Fin.card_Iio]

/-- Ordinary prefix divided-difference evaluation at distinct real nodes. -/
def newtonPrefixEvaluation {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≤ i),
    f (x m) / ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m - x k)

/-- Newton divided differences extract the matching Newton basis coefficient. -/
theorem newtonPrefixEvaluation_realNewtonTerminalPolynomial {N : ℕ} (x : Fin N → ℝ)
    (hx : Function.Injective x) (i j : Fin N) :
    newtonPrefixEvaluation x i (fun u => (realNewtonTerminalPolynomial x j).eval u) =
      if i = j then 1 else 0 := by
  classical
  by_cases hji : j ≤ i
  · let s : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k ≤ i)
    have hs : s.card = i.val + 1 := by
      have heq : s = Finset.Iic i := by ext k; simp [s]
      rw [heq, Fin.card_Iic]
    have hd : (realNewtonTerminalPolynomial x j).degree < (s.card : WithBot ℕ) := by
      rw [degree_eq_natDegree (monic_realNewtonTerminalPolynomial x j).ne_zero,
        natDegree_realNewtonTerminalPolynomial, hs]
      exact_mod_cast (show j.val < i.val + 1 by omega)
    have h := Lagrange.coeff_eq_sum (s := s) (v := x) hx.injOn hd
    have herase (m : Fin N) : s.erase m =
        Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m) := by
      ext k
      simp [s, and_comm]
    simp only [hs, Nat.add_sub_cancel, herase] at h
    rw [show newtonPrefixEvaluation x i (fun u => (realNewtonTerminalPolynomial x j).eval u) =
      ∑ m ∈ s, (realNewtonTerminalPolynomial x j).eval (x m) /
        ∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m - x k) from rfl, ← h]
    by_cases hij : i = j
    · subst j
      rw [← natDegree_realNewtonTerminalPolynomial x i, coeff_natDegree,
        (monic_realNewtonTerminalPolynomial x i).leadingCoeff, ite_eq_left rfl]
    · rw [ite_eq_right hij, coeff_eq_zero_of_natDegree_lt]
      rw [natDegree_realNewtonTerminalPolynomial]
      omega
  · have hij : i < j := lt_of_not_ge hji
    rw [ite_eq_right hij.ne]
    unfold newtonPrefixEvaluation
    apply Finset.sum_eq_zero
    intro m hm
    have hmj : m < j := (Finset.mem_filter.mp hm).2.trans_lt hij
    have hz : (realNewtonTerminalPolynomial x j).eval (x m) = 0 := by
      unfold realNewtonTerminalPolynomial
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩)
      simp
    simp only [hz, zero_div]

/-- The strict-start scalar `Q_{i+1}` density row in (79)/(82). -/
def newtonDividedDifferenceDensity {N : ℕ} (p : ScalarDensity) (t : ℝ)
    (x : Fin N → ℝ) (i : Fin N) (y : ℝ) : ℝ :=
  newtonPrefixEvaluation x i (fun u => p t u y)

/-- Scalar density agreement and flow composition undo the backward flow on a
real polynomial. Absolute integrability is inherited from the scalar moment theorem. -/
theorem density_backward_realPolynomial_integral {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (q : Polynomial ℝ) (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : a ∈ I.carrier) :
    IntegrableOn (fun y => p.density t a y * realPolynomialFlow C₀ (-t) q y) I.carrier volume ∧
    (∫ y in I.carrier, p.density t a y * realPolynomialFlow C₀ (-t) q y) = q.eval a := by
  let f := polynomialFlow C₀ (-t : ℂ) (q.map (algebraMap ℝ ℂ))
  have h := hmoment f t ht a ha
  have heval (y : ℝ) : f.eval (y : ℂ) = (realPolynomialFlow C₀ (-t) q y : ℂ) := by
    symm
    simpa only [f, Complex.ofReal_neg] using ofReal_realPolynomialFlow C₀ (-t) q y
  have hreal : IntegrableOn (fun y => p.density t a y * realPolynomialFlow C₀ (-t) q y)
      I.carrier volume := by
    have hr := h.1.re
    change IntegrableOn (fun y => ((p.density t a y : ℂ) * f.eval (y : ℂ)).re) I.carrier volume at hr
    simp_rw [heval, ← Complex.ofReal_mul, Complex.ofReal_re] at hr
    exact hr
  refine ⟨hreal, ?_⟩
  have hcancel : (polynomialFlow C₀ (t : ℂ) f).eval (a : ℂ) = ((q.eval a : ℝ) : ℂ) := by
    unfold f
    rw [polynomialFlow_add, show (t : ℂ) + (-t : ℂ) = 0 by simp, polynomialFlow_zero_time]
    rw [eval_map]
    exact eval₂_at_apply (algebraMap ℝ ℂ) a
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  simp_rw [← heval]
  rw [← h.2, hcancel]

/-- Lemma 5.4 at strict starting nodes: the actual ordinary divided-difference
`Q` density rows and actual backward-flow Newton `P` polynomials are biorthogonal.
The integrability conclusion is part of the theorem. -/
theorem newton_density_backward_biorthogonality {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : Function.Injective x)
    (hI : ∀ i, x i ∈ I.carrier) (i j : Fin N) :
    IntegrableOn (fun y => newtonDividedDifferenceDensity p.density t x i y *
      realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) y) I.carrier volume ∧
    (∫ y in I.carrier, newtonDividedDifferenceDensity p.density t x i y *
      realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) y) = if i = j then 1 else 0 := by
  classical
  let c (m : Fin N) :=
    (∏ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ i ∧ k ≠ m), (x m - x k))⁻¹
  let q := realNewtonTerminalPolynomial x j
  have hm (m : Fin N) := density_backward_realPolynomial_integral p hmoment q t ht (x m) (hI m)
  have heq : (fun y => newtonDividedDifferenceDensity p.density t x i y *
      realPolynomialFlow C₀ (-t) q y) = fun y =>
      ∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≤ i),
        c m * (p.density t (x m) y * realPolynomialFlow C₀ (-t) q y) := by
    funext y
    unfold newtonDividedDifferenceDensity newtonPrefixEvaluation
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [c]
    ring
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun m _ => (hm m).1.const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun m _ => (hm m).1.const_mul _)]
  simp_rw [integral_const_mul, (hm _).2]
  have hs : (∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≤ i), c m * q.eval (x m)) =
      newtonPrefixEvaluation x i (fun u => q.eval u) := by
    unfold newtonPrefixEvaluation
    apply Finset.sum_congr rfl
    intro m _
    dsimp [c]
    ring
  rw [hs]
  exact newtonPrefixEvaluation_realNewtonTerminalPolynomial x hx i j

/-- The scalar `Q` functions are exactly the rows used in the checked
strict-start finite-time density factorization. -/
theorem newtonDividedDifferenceDensity_eq_rows {N : ℕ} (p : ScalarDensity) (t : ℝ)
    (x y : Fin N → ℝ) (i j : Fin N) :
    newtonDividedDifferenceDensity p t x i (y j) =
      newtonDividedDifferenceRows x (Matrix.of (fun i j => p t (x i) (y j))) i j := by
  rw [newtonDividedDifferenceRows_apply]
  rfl

/-- The same-time endpoint Gram matrix is literally the identity. -/
theorem newton_same_time_gram_eq_one {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) (hx : strictChamber I x) :
    (Matrix.of (fun i j => ∫ y in I.carrier,
      newtonDividedDifferenceDensity p.density t x i y *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) y)) =
      (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  exact (newton_density_backward_biorthogonality p hmoment t ht x hx.2.injective hx.1 i j).2

/-- Positive scalar propagation changes backward time `-t` into `-s`.
This is the polynomial part of Lemma 5.5 with the actual scalar density. -/
theorem density_backward_realPolynomial_propagation {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (q : Polynomial ℝ) (s t : ℝ) (hst : s < t) (a : ℝ) (ha : a ∈ I.carrier) :
    IntegrableOn (fun y => p.density (t - s) a y * realPolynomialFlow C₀ (-t) q y) I.carrier volume ∧
    (∫ y in I.carrier, p.density (t - s) a y * realPolynomialFlow C₀ (-t) q y) =
      realPolynomialFlow C₀ (-s) q a := by
  let f := polynomialFlow C₀ (-t : ℂ) (q.map (algebraMap ℝ ℂ))
  have h := hmoment f (t - s) (sub_pos.mpr hst) a ha
  have heval (y : ℝ) : f.eval (y : ℂ) = (realPolynomialFlow C₀ (-t) q y : ℂ) := by
    symm
    simpa only [f, Complex.ofReal_neg] using ofReal_realPolynomialFlow C₀ (-t) q y
  have hi : IntegrableOn (fun y => p.density (t - s) a y * realPolynomialFlow C₀ (-t) q y)
      I.carrier volume := by
    have hr := h.1.re
    change IntegrableOn (fun y => ((p.density (t - s) a y : ℂ) * f.eval (y : ℂ)).re)
      I.carrier volume at hr
    simp_rw [heval, ← Complex.ofReal_mul, Complex.ofReal_re] at hr
    exact hr
  refine ⟨hi, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  simp_rw [← heval]
  rw [← h.2]
  unfold f
  rw [polynomialFlow_add, show ((t - s : ℝ) : ℂ) + (-t : ℂ) = (-s : ℂ) by push_cast; ring]
  simpa only [Complex.ofReal_neg] using (ofReal_realPolynomialFlow C₀ (-s) q a).symm

/-- The source's two-time endpoint Gram pairing, with every inner scalar
integrability and outer pairing integrability conclusion explicit. This is an
iterated integral; full product-measure Fubini is stated separately below. -/
theorem newton_two_time_endpoint_pairing {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (x : Fin N → ℝ) (hx : strictChamber I x)
    (i j : Fin N) :
    (∀ u ∈ I.carrier, IntegrableOn (fun v => p.density (t - s) u v *
      realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v) I.carrier volume) ∧
    IntegrableOn (fun u => newtonDividedDifferenceDensity p.density s x i u *
      (∫ v in I.carrier, p.density (t - s) u v *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v)) I.carrier volume ∧
    (∫ u in I.carrier, newtonDividedDifferenceDensity p.density s x i u *
      (∫ v in I.carrier, p.density (t - s) u v *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v)) =
      if i = j then 1 else 0 := by
  have hp (u : ℝ) (hu : u ∈ I.carrier) := density_backward_realPolynomial_propagation
    p hmoment (realNewtonTerminalPolynomial x j) s t hst u hu
  have hb := newton_density_backward_biorthogonality p hmoment s hs x hx.2.injective hx.1 i j
  have hae : (fun u => newtonDividedDifferenceDensity p.density s x i u *
      (∫ v in I.carrier, p.density (t - s) u v *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v)) =ᵐ[volume.restrict I.carrier]
      (fun u => newtonDividedDifferenceDensity p.density s x i u *
        realPolynomialFlow C₀ (-s) (realNewtonTerminalPolynomial x j) u) := by
    filter_upwards [ae_restrict_mem I.measurableSet_carrier (μ := volume)] with u hu
    rw [(hp u hu).2]
  exact ⟨fun u hu => (hp u hu).1, hb.1.congr hae.symm, (integral_congr_ae hae).trans hb.2⟩

/-- With actual full-joint absolute integrability, Fubini turns the two-time
pairing into the literal endpoint Gram integral on product Lebesgue measure. -/
theorem newton_two_time_product_pairing {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : ScalarTransitions I C₀) (hmoment : PolynomialDensityAgreement I C₀ p)
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (x : Fin N → ℝ) (hx : strictChamber I x)
    (i j : Fin N)
    (hjoint : Integrable (fun uv : ℝ × ℝ =>
      newtonDividedDifferenceDensity p.density s x i uv.1 * p.density (t - s) uv.1 uv.2 *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) uv.2)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier))) :
    (∫ uv : ℝ × ℝ,
      newtonDividedDifferenceDensity p.density s x i uv.1 * p.density (t - s) uv.1 uv.2 *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) uv.2
      ∂((volume.restrict I.carrier).prod (volume.restrict I.carrier))) = if i = j then 1 else 0 := by
  rw [integral_prod _ hjoint]
  have heq (u : ℝ) :
      (∫ v in I.carrier, newtonDividedDifferenceDensity p.density s x i u * p.density (t - s) u v *
        realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v) =
      newtonDividedDifferenceDensity p.density s x i u *
        ∫ v in I.carrier, p.density (t - s) u v *
          realPolynomialFlow C₀ (-t) (realNewtonTerminalPolynomial x j) v := by
    simp only [mul_assoc, integral_const_mul]
  simp_rw [heq]
  exact (newton_two_time_endpoint_pairing p hmoment s t hs hst x hx i j).2.2

end
end ExactSolIPS
