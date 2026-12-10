module

public import ExactSolIPS.PolynomialFlow
public import ExactSolIPS.QPolynomial
public import ExactSolIPS.TransitionExpectations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Polynomial Filter Set
open scoped BigOperators Topology

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The scalar state interval is open, including when either endpoint is infinite. -/
theorem Interval.isOpen_carrier (I : Interval) : IsOpen I.carrier := by
  change IsOpen ((fun x : ℝ => (x : EReal)) ⁻¹' Ioo I.lower I.upper)
  exact isOpen_Ioo.preimage continuous_coe_real_ereal

/-- The differentiation-under-the-integral input used in Proposition 4.14.
It asserts absolute integrability and the exchange identity for actual scalar
transition densities and polynomial test functions; it contains no biorthogonality
or backward-flow conclusion. -/
def PolynomialDensityDerivativeExchange (I : Interval) (C₀ : Coefficients)
    (p : ScalarTransitions I C₀) : Prop :=
  ∀ (f : Polynomial ℂ) (t : ℝ), 0 < t → ∀ (i : ℕ) (x : ℝ), x ∈ I.carrier →
    let integrand := fun y : ℝ =>
      ((iteratedDeriv i (fun u : ℝ => p.density t u y) x : ℝ) : ℂ) * f.eval (y : ℂ)
    IntegrableOn integrand I.carrier volume ∧
      (∫ y in I.carrier, integrand y) =
        iteratedDeriv i (fun u : ℝ =>
          ∫ y in I.carrier, (p.density t u y : ℂ) * f.eval (y : ℂ)) x

/-- Scalar extension followed by evaluation at a real argument commutes with evaluation. -/
theorem eval_map_real_complex (q : Polynomial ℝ) (x : ℝ) :
    (q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- Iterated real derivatives of a real polynomial evaluated in complex coefficients. -/
theorem iteratedDeriv_realPolynomial_complex (q : Polynomial ℝ) (i : ℕ) :
    iteratedDeriv i (fun u : ℝ => ((q.eval u : ℝ) : ℂ)) =
      fun u : ℝ => (((derivative^[i] q).eval u : ℝ) : ℂ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((derivative^[i] q).hasDerivAt u)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply,
      Function.iterate_succ_apply'] using h.deriv

/-- Lemmas 3.3 and 3.4 convert the derivative-exchange input into the derivative
of the original test polynomial. -/
theorem differentiatedDensity_backward_polynomial {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (hDensity : PolynomialDensityAgreement I C₀ p)
    (hExchange : PolynomialDensityDerivativeExchange I C₀ p)
    (q : Polynomial ℝ) (t : ℝ) (ht : 0 < t) (i : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    let f := polynomialFlow C₀ (-t : ℂ) (q.map (algebraMap ℝ ℂ))
    IntegrableOn (fun y : ℝ =>
      ((iteratedDeriv i (fun u : ℝ => p.density t u y) x : ℝ) : ℂ) * f.eval (y : ℂ))
      I.carrier volume ∧
    (∫ y in I.carrier,
      ((iteratedDeriv i (fun u : ℝ => p.density t u y) x : ℝ) : ℂ) * f.eval (y : ℂ)) =
      (((derivative^[i] q).eval x : ℝ) : ℂ) := by
  dsimp only
  let f := polynomialFlow C₀ (-t : ℂ) (q.map (algebraMap ℝ ℂ))
  obtain ⟨hInt, hEx⟩ := hExchange f t ht i x hx
  refine ⟨hInt, hEx.trans ?_⟩
  have hlocal : (fun u : ℝ =>
      ∫ y in I.carrier, (p.density t u y : ℂ) * f.eval (y : ℂ)) =ᶠ[𝓝 x]
      (fun u : ℝ => ((q.eval u : ℝ) : ℂ)) := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    rw [← (hDensity f t ht u hu).2]
    dsimp only [f]
    rw [polynomialFlow_add, show (t : ℂ) + (-t : ℂ) = 0 by simp,
      polynomialFlow_zero_time, eval_map_real_complex]
  rw [hlocal.iteratedDeriv_eq i, iteratedDeriv_realPolynomial_complex]

/-- The source level-dependent exponential in (61) and (63). -/
def reflectedLevelExponent (C₀ : Coefficients) (N n : ℕ) (t : ℝ) : ℝ :=
  t * ∑ k ∈ Finset.Ico n N, C₀.c N k

/-- Equation (61), with its source index `i=0,…,n−1`.
The density is differentiated in its starting coordinate. -/
def reflectedPsi {I : Interval} (C₀ : Coefficients) (N n : ℕ)
    (p : ScalarTransitions I (C₀.atLevel N n)) (x : ℕ → ℝ)
    (t : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((N : ℤ) - n) * Real.exp (reflectedLevelExponent C₀ N n t) *
    iteratedDeriv i (fun u : ℝ => p.density t u y) (x (n - i))

/-- Equation (63). Signed integer powers preserve the literal source exponent
`j+n−N`; the backward flow acts only on the polynomial. -/
def reflectedPhi (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ)
    (t : ℝ) (j : ℕ) : Polynomial ℂ :=
  ((-1 : ℂ) ^ ((j : ℤ) + n - N) *
    Complex.exp (-(reflectedLevelExponent C₀ N n t : ℂ))) •
      polynomialFlow (C₀.atLevel N n) (-t : ℂ)
        ((qPolynomial x n j).map (algebraMap ℝ ℂ))

/-- The real-valued form of (63), using the established complex flow representation. -/
def reflectedPhiReal (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ)
    (t : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  ((reflectedPhi C₀ N n x t j).eval (y : ℂ)).re

/-- The two level-normalization factors in (61)/(63) cancel to the interpolation sign. -/
theorem reflected_normalization_cancel (C₀ : Coefficients) (N n j : ℕ) (t : ℝ) :
    (((-1 : ℝ) ^ ((N : ℤ) - n) * Real.exp (reflectedLevelExponent C₀ N n t) : ℝ) : ℂ) *
      ((-1 : ℂ) ^ ((j : ℤ) + n - N) *
        Complex.exp (-(reflectedLevelExponent C₀ N n t : ℂ))) = (-1 : ℂ) ^ j := by
  rw [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_exp]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  rw [mul_mul_mul_comm,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← Complex.exp_add]
  have he : (N : ℤ) - n + ((j : ℤ) + n - N) = j := by omega
  rw [he]
  simp

/-- Proposition 4.14, equation (64), in the complex polynomial representation.
The measure is real Lebesgue measure on the source interval. The only analytic
inputs are Lemma 3.3 and the explicitly named scalar derivative exchange. -/
theorem reflectedBiorthogonality_complex {I : Interval} (C₀ : Coefficients)
    (N n : ℕ) (_hn : 0 < n) (hnN : n ≤ N)
    (p : ScalarTransitions I (C₀.atLevel N n))
    (hDensity : PolynomialDensityAgreement I (C₀.atLevel N n) p)
    (hExchange : PolynomialDensityDerivativeExchange I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (i j : ℕ) (hi : i < n) (hj : j < n) :
    IntegrableOn (fun y : ℝ => (reflectedPsi C₀ N n p x t i y : ℂ) *
      (reflectedPhi C₀ N n x t j).eval (y : ℂ)) I.carrier volume ∧
    (∫ y in I.carrier, (reflectedPsi C₀ N n p x t i y : ℂ) *
      (reflectedPhi C₀ N n x t j).eval (y : ℂ)) = if i = j then 1 else 0 := by
  let f := polynomialFlow (C₀.atLevel N n) (-t : ℂ)
    ((qPolynomial x n j).map (algebraMap ℝ ℂ))
  have hx : x (n - i) ∈ I.carrier := hNodes (n - i) (by omega) (by omega)
  obtain ⟨hInt, hValue⟩ := differentiatedDensity_backward_polynomial p hDensity hExchange
    (qPolynomial x n j) t ht i (x (n - i)) hx
  change IntegrableOn (fun y : ℝ =>
    ((iteratedDeriv i (fun u : ℝ => p.density t u y) (x (n - i)) : ℝ) : ℂ) *
      f.eval (y : ℂ)) I.carrier volume at hInt
  change (∫ y in I.carrier,
    ((iteratedDeriv i (fun u : ℝ => p.density t u y) (x (n - i)) : ℝ) : ℂ) *
      f.eval (y : ℂ)) = (((derivative^[i] (qPolynomial x n j)).eval (x (n - i)) : ℝ) : ℂ)
      at hValue
  have hPoint : (fun y : ℝ => (reflectedPsi C₀ N n p x t i y : ℂ) *
      (reflectedPhi C₀ N n x t j).eval (y : ℂ)) =
      (fun y : ℝ => (-1 : ℂ) ^ j *
        (((iteratedDeriv i (fun u : ℝ => p.density t u y) (x (n - i)) : ℝ) : ℂ) *
          f.eval (y : ℂ))) := by
    funext y
    simp only [reflectedPsi, reflectedPhi, eval_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [mul_mul_mul_comm]
    have hNorm := reflected_normalization_cancel C₀ N n j t
    simp only [Complex.ofReal_mul] at hNorm
    rw [hNorm]
  rw [hPoint]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, hValue, qPolynomial_interpolation]
  split_ifs with hij
  · subst j
    simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  · simp

/-- Proposition 4.14 as an ordinary real-valued Lebesgue orthogonality identity. -/
theorem reflectedBiorthogonality {I : Interval} (C₀ : Coefficients)
    (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N)
    (p : ScalarTransitions I (C₀.atLevel N n))
    (hDensity : PolynomialDensityAgreement I (C₀.atLevel N n) p)
    (hExchange : PolynomialDensityDerivativeExchange I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (i j : ℕ) (hi : i < n) (hj : j < n) :
    IntegrableOn (fun y : ℝ => reflectedPsi C₀ N n p x t i y *
      reflectedPhiReal C₀ N n x t j y) I.carrier volume ∧
    (∫ y in I.carrier, reflectedPsi C₀ N n p x t i y *
      reflectedPhiReal C₀ N n x t j y) = if i = j then 1 else 0 := by
  obtain ⟨hInt, hValue⟩ := reflectedBiorthogonality_complex C₀ N n hn hnN p
    hDensity hExchange x hNodes t ht i j hi hj
  have hReal := integral_re hInt
  have hIntegrable := hInt.re
  have hPoint : (fun y : ℝ =>
      ((reflectedPsi C₀ N n p x t i y : ℂ) *
        (reflectedPhi C₀ N n x t j).eval (y : ℂ)).re) =
      (fun y : ℝ => reflectedPsi C₀ N n p x t i y * reflectedPhiReal C₀ N n x t j y) := by
    funext y
    simp [reflectedPhiReal]
  change Integrable (fun y : ℝ =>
    ((reflectedPsi C₀ N n p x t i y : ℂ) *
      (reflectedPhi C₀ N n x t j).eval (y : ℂ)).re) (volume.restrict I.carrier) at hIntegrable
  rw [hPoint] at hIntegrable
  refine ⟨hIntegrable, ?_⟩
  rw [hValue] at hReal
  change (∫ y in I.carrier,
    ((reflectedPsi C₀ N n p x t i y : ℂ) *
      (reflectedPhi C₀ N n x t j).eval (y : ℂ)).re) = _ at hReal
  rw [hPoint] at hReal
  by_cases hij : i = j <;> simpa [hij] using hReal

/-- The polynomially weighted `i`th starting-coordinate density derivative. -/
def polynomialWeightedDensityDerivative {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (f : Polynomial ℂ) (t : ℝ) (i : ℕ)
    (x y : ℝ) : ℂ :=
  ((iteratedDeriv i (fun u : ℝ => p.density t u y) x : ℝ) : ℂ) * f.eval (y : ℂ)

/-- A sufficient local analytic input for exchanging all starting-coordinate
polynomial-weighted derivatives with real Lebesgue integration. The majorant
is uniform in a neighborhood of the differentiation point. Neither an
integral derivative identity nor biorthogonality is a field of this structure. -/
structure PolynomialDensityLocalDomination (I : Interval) (C₀ : Coefficients)
    (p : ScalarTransitions I C₀) : Prop where
  weighted_measurable : ∀ (f : Polynomial ℂ) (t : ℝ), 0 < t → ∀ (i : ℕ) (x : ℝ),
    x ∈ I.carrier → AEStronglyMeasurable
      (polynomialWeightedDensityDerivative p f t i x) (volume.restrict I.carrier)
  dominated_derivative : ∀ (f : Polynomial ℂ) (t : ℝ), 0 < t → ∀ (i : ℕ) (x : ℝ),
    x ∈ I.carrier → ∃ s : Set ℝ, s ∈ 𝓝 x ∧ s ⊆ I.carrier ∧
      ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict I.carrier) ∧
        (∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ s,
          ‖polynomialWeightedDensityDerivative p f t (i + 1) u y‖ ≤ bound y) ∧
        (∀ᵐ y ∂volume.restrict I.carrier, ∀ u ∈ s,
          HasDerivAt (fun v : ℝ => polynomialWeightedDensityDerivative p f t i v y)
            (polynomialWeightedDensityDerivative p f t (i + 1) u y) u)

/-- Mathlib's dominated parametric integral theorem gives the one-derivative
step, retaining the integrability conclusion. -/
theorem PolynomialDensityLocalDomination.integral_step {I : Interval} {C₀ : Coefficients}
    {p : ScalarTransitions I C₀} (hLocal : PolynomialDensityLocalDomination I C₀ p)
    (f : Polynomial ℂ) (t : ℝ) (ht : 0 < t) (i : ℕ) (x : ℝ) (hx : x ∈ I.carrier)
    (hInt : Integrable (polynomialWeightedDensityDerivative p f t i x)
      (volume.restrict I.carrier)) :
    Integrable (polynomialWeightedDensityDerivative p f t (i + 1) x)
      (volume.restrict I.carrier) ∧
    HasDerivAt (fun u : ℝ => ∫ y in I.carrier,
      polynomialWeightedDensityDerivative p f t i u y)
      (∫ y in I.carrier, polynomialWeightedDensityDerivative p f t (i + 1) x y) x := by
  obtain ⟨s, hs, _hsub, bound, hBoundInt, hBound, hDiff⟩ :=
    hLocal.dominated_derivative f t ht i x hx
  have hMeas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable
      (polynomialWeightedDensityDerivative p f t i u) (volume.restrict I.carrier) := by
    filter_upwards [I.isOpen_carrier.mem_nhds hx] with u hu
    exact hLocal.weighted_measurable f t ht i u hu
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hMeas hInt
    (hLocal.weighted_measurable f t ht (i + 1) x hx) hBound hBoundInt hDiff

/-- The local weighted domination input implies the named derivative exchange.
The zeroth-order integrability is supplied by Lemma 3.3; all higher orders and
all integral derivative identities are conclusions of this theorem. -/
theorem polynomialDensityDerivativeExchange_of_localDomination
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDensity : PolynomialDensityAgreement I C₀ p)
    (hLocal : PolynomialDensityLocalDomination I C₀ p) :
    PolynomialDensityDerivativeExchange I C₀ p := by
  intro f t ht i x hx
  have hInt : ∀ (k : ℕ) (u : ℝ), u ∈ I.carrier →
      Integrable (polynomialWeightedDensityDerivative p f t k u) (volume.restrict I.carrier) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simpa only [polynomialWeightedDensityDerivative, iteratedDeriv_zero] using!
        (hDensity f t ht u hu).1
    | succ k ih =>
      intro u hu
      exact (hLocal.integral_step f t ht k u hu (ih u hu)).1
  have hIter : ∀ (k : ℕ) (u : ℝ), u ∈ I.carrier →
      iteratedDeriv k (fun v : ℝ => ∫ y in I.carrier,
        polynomialWeightedDensityDerivative p f t 0 v y) u =
        ∫ y in I.carrier, polynomialWeightedDensityDerivative p f t k u y := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      have hEq : (fun v : ℝ => iteratedDeriv k (fun w : ℝ => ∫ y in I.carrier,
          polynomialWeightedDensityDerivative p f t 0 w y) v) =ᶠ[𝓝 u]
          (fun v : ℝ => ∫ y in I.carrier,
            polynomialWeightedDensityDerivative p f t k v y) := by
        filter_upwards [I.isOpen_carrier.mem_nhds hu] with v hv
        exact ih v hv
      rw [iteratedDeriv_succ]
      rw [hEq.deriv_eq]
      exact (hLocal.integral_step f t ht k u hu (hInt k u hu)).2.deriv
  refine ⟨hInt i x hx, ?_⟩
  simpa [polynomialWeightedDensityDerivative] using (hIter i x hx).symm

/-- Proposition 4.14 with derivative exchange derived from the explicit local
weighted domination package. The scalar analytic package remains a named input. -/
theorem reflectedBiorthogonality_of_localDomination {I : Interval} (C₀ : Coefficients)
    (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N)
    (p : ScalarTransitions I (C₀.atLevel N n))
    (hDensity : PolynomialDensityAgreement I (C₀.atLevel N n) p)
    (hLocal : PolynomialDensityLocalDomination I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (i j : ℕ) (hi : i < n) (hj : j < n) :
    IntegrableOn (fun y : ℝ => reflectedPsi C₀ N n p x t i y *
      reflectedPhiReal C₀ N n x t j y) I.carrier volume ∧
    (∫ y in I.carrier, reflectedPsi C₀ N n p x t i y *
      reflectedPhiReal C₀ N n x t j y) = if i = j then 1 else 0 :=
  reflectedBiorthogonality C₀ N n hn hnN p hDensity
    (polynomialDensityDerivativeExchange_of_localDomination p hDensity hLocal)
    x hNodes t ht i j hi hj

/-- The same scalar generator before extending its real coefficients to complex numbers. -/
def realPolynomialGenerator (C₀ : Coefficients) (q : Polynomial ℝ) : Polynomial ℝ :=
  (C C₀.a₂ * X ^ 2 + C C₀.a₁ * X + C C₀.a₀) * derivative (derivative q) +
    (C C₀.b₁ * X + C C₀.b₀) * derivative q

theorem polynomialGenerator_map_real (C₀ : Coefficients) (q : Polynomial ℝ) :
    polynomialGenerator C₀ (q.map (algebraMap ℝ ℂ)) =
      (realPolynomialGenerator C₀ q).map (algebraMap ℝ ℂ) := by
  simp [polynomialGenerator, realPolynomialGenerator, derivative_map]

theorem polynomialGenerator_iterate_map_real (C₀ : Coefficients) (q : Polynomial ℝ) (k : ℕ) :
    (polynomialGenerator C₀)^[k] (q.map (algebraMap ℝ ℂ)) =
      ((realPolynomialGenerator C₀)^[k] q).map (algebraMap ℝ ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, polynomialGenerator_map_real]

/-- For real time, the complex flow on a real polynomial has real values on the real axis. -/
theorem polynomialFlow_real_eval_im (C₀ : Coefficients) (t y : ℝ) (q : Polynomial ℝ) :
    ((polynomialFlow C₀ (t : ℂ) (q.map (algebraMap ℝ ℂ))).eval (y : ℂ)).im = 0 := by
  have hs := Complex.imCLM.hasSum
    (polynomialFlow_eval_hasSum C₀ (t : ℂ) (y : ℂ) (q.map (algebraMap ℝ ℂ)))
  have hTerm : ∀ k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ) *
      ((polynomialGenerator C₀)^[k] (q.map (algebraMap ℝ ℂ))).eval (y : ℂ)).im = 0 := by
    intro k
    rw [polynomialGenerator_iterate_map_real, eval_map_real_complex]
    simp [← Complex.ofReal_pow]
  have hz : HasSum (fun k : ℕ => ((t : ℂ) ^ k / (k.factorial : ℂ) *
      ((polynomialGenerator C₀)^[k] (q.map (algebraMap ℝ ℂ))).eval (y : ℂ)).im) 0 := by
    simp [hTerm]
  exact hs.unique hz

/-- The complex polynomial in equation (63) has zero imaginary part on the real axis. -/
theorem reflectedPhi_eval_im (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ)
    (t : ℝ) (j : ℕ) (y : ℝ) :
    ((reflectedPhi C₀ N n x t j).eval (y : ℂ)).im = 0 := by
  have h := polynomialFlow_real_eval_im (C₀.atLevel N n) (-t) y (qPolynomial x n j)
  simp only [Complex.ofReal_neg] at h
  have hScalar : (-1 : ℂ) ^ ((j : ℤ) + n - N) *
      Complex.exp (-(reflectedLevelExponent C₀ N n t : ℂ)) =
      (((-1 : ℝ) ^ ((j : ℤ) + n - N) *
        Real.exp (-reflectedLevelExponent C₀ N n t) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_one]
  rw [reflectedPhi, eval_smul, smul_eq_mul, hScalar, Complex.mul_im,
    Complex.ofReal_im, h]
  simp only [mul_zero, zero_mul, add_zero]

/-- The real-valued representation of (63) embeds back to its exact complex evaluation. -/
theorem reflectedPhiReal_coe (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ)
    (t : ℝ) (j : ℕ) (y : ℝ) :
    (reflectedPhiReal C₀ N n x t j y : ℂ) =
      (reflectedPhi C₀ N n x t j).eval (y : ℂ) := by
  apply Complex.ext
  · simp [reflectedPhiReal]
  · simp [reflectedPhi_eval_im]

end
end ExactSolIPS
