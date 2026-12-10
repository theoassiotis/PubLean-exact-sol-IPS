module

public import ExactSolIPS.PolynomialMilestone
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial
open scoped BigOperators Topology

namespace ExactSolIPS

set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The scalar polynomial generator is linear over the complex coefficients. -/
def polynomialGeneratorLinear (C₀ : Coefficients) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun := polynomialGenerator C₀
  map_add' p q := by simp [polynomialGenerator, derivative_add, mul_add]; ring
  map_smul' c p := by simp [polynomialGenerator, smul_add]

@[simp] theorem polynomialGeneratorLinear_apply (C₀ : Coefficients) (p : Polynomial ℂ) :
    polynomialGeneratorLinear C₀ p = polynomialGenerator C₀ p := rfl

/-- Every degree-bounded polynomial space is invariant under the generator. -/
theorem polynomialGenerator_natDegree_le (C₀ : Coefficients) (p : Polynomial ℂ) :
    (polynomialGenerator C₀ p).natDegree ≤ p.natDegree := by
  have ha : (C (C₀.a₂ : ℂ) * X ^ 2 + C (C₀.a₁ : ℂ) * X +
      C (C₀.a₀ : ℂ)).natDegree ≤ 2 := by
    compute_degree!
  have hb : (C (C₀.b₁ : ℂ) * X + C (C₀.b₀ : ℂ)).natDegree ≤ 1 := by
    compute_degree!
  by_cases h0 : p.natDegree = 0
  · simp [polynomialGenerator, derivative_of_natDegree_zero h0]
  have hd := natDegree_derivative_le p
  have hdd := natDegree_derivative_le p.derivative
  have hfirst : ((C (C₀.a₂ : ℂ) * X ^ 2 + C (C₀.a₁ : ℂ) * X +
      C (C₀.a₀ : ℂ)) * p.derivative.derivative).natDegree ≤ p.natDegree := by
    by_cases h1 : p.derivative.natDegree = 0
    · simp [derivative_of_natDegree_zero h1]
    · have hmul := natDegree_mul_le (p := C (C₀.a₂ : ℂ) * X ^ 2 +
        C (C₀.a₁ : ℂ) * X + C (C₀.a₀ : ℂ)) (q := p.derivative.derivative)
      omega
  have hsecond := natDegree_mul_le (p := C (C₀.b₁ : ℂ) * X + C (C₀.b₀ : ℂ))
    (q := p.derivative)
  exact (natDegree_add_le _ _).trans (max_le hfirst (by omega))

theorem polynomialGenerator_iterate_natDegree_le (C₀ : Coefficients)
    (p : Polynomial ℂ) (k : ℕ) :
    ((polynomialGenerator C₀)^[k] p).natDegree ≤ p.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (polynomialGenerator_natDegree_le C₀ _).trans ih

/-- The three-term coefficient recurrence of the polynomial generator. -/
theorem polynomialGenerator_coeff (C₀ : Coefficients) (p : Polynomial ℂ) (d : ℕ) :
    (polynomialGenerator C₀ p).coeff d =
      ((C₀.a₂ : ℂ) * (d : ℂ) * ((d : ℂ) - 1) + (C₀.b₁ : ℂ) * (d : ℂ)) * p.coeff d +
      ((C₀.a₁ : ℂ) * ((d : ℂ) + 1) * (d : ℂ) + (C₀.b₀ : ℂ) * ((d : ℂ) + 1)) *
        p.coeff (d + 1) +
      (C₀.a₀ : ℂ) * ((d : ℂ) + 2) * ((d : ℂ) + 1) * p.coeff (d + 2) := by
  cases d with
  | zero =>
    simp [polynomialGenerator, add_mul, mul_assoc, coeff_derivative]
    ring
  | succ d =>
    cases d with
    | zero =>
      simp [polynomialGenerator, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X_mul,
        coeff_derivative]
      ring
    | succ d =>
      simp [polynomialGenerator, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X_mul,
        coeff_derivative]
      ring

/-- The diagonal eigenvalue of the generator on degree `n`. -/
def polynomialDegreeEigenvalue (C₀ : Coefficients) (n : ℕ) : ℂ :=
  (n : ℂ) * ((C₀.b₁ : ℂ) + (C₀.a₂ : ℂ) * ((n : ℂ) - 1))

theorem polynomialGenerator_coeff_of_natDegree_le (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    (polynomialGenerator C₀ p).coeff n = polynomialDegreeEigenvalue C₀ n * p.coeff n := by
  have h1 : p.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : p.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polynomialGenerator_coeff, h1, h2]
  simp only [polynomialDegreeEigenvalue]
  ring

theorem polynomialGenerator_iterate_coeff_of_natDegree_le (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (k : ℕ) :
    ((polynomialGenerator C₀)^[k] p).coeff n =
      polynomialDegreeEigenvalue C₀ n ^ k * p.coeff n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', polynomialGenerator_coeff_of_natDegree_le C₀ n _
      ((polynomialGenerator_iterate_natDegree_le C₀ p k).trans hp), ih, pow_succ']
    ring

/-- Coefficient coordinates on the space of polynomials of degree at most `n`. -/
def polynomialCoordinates (n : ℕ) : Polynomial ℂ →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun p i := p.coeff i
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

/-- Reconstruction from a finite coefficient vector. -/
def polynomialReconstruction (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] Polynomial ℂ where
  toFun v := ∑ i : Fin (n + 1), monomial (i : ℕ) (v i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_monomial]

@[simp] theorem polynomialReconstruction_coeff (n : ℕ) (v : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) : (polynomialReconstruction n v).coeff i = v i := by
  simp [polynomialReconstruction, coeff_monomial, ← Fin.ext_iff]

@[simp] theorem polynomialCoordinates_reconstruction (n : ℕ) (v : Fin (n + 1) → ℂ) :
    polynomialCoordinates n (polynomialReconstruction n v) = v := by
  ext i
  exact polynomialReconstruction_coeff n v i

theorem polynomialReconstruction_natDegree_le (n : ℕ) (v : Fin (n + 1) → ℂ) :
    (polynomialReconstruction n v).natDegree ≤ n := by
  change (∑ i : Fin (n + 1), monomial (i : ℕ) (v i)).natDegree ≤ n
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

theorem polynomialReconstruction_coordinates (n : ℕ) (p : Polynomial ℂ)
    (hp : p.natDegree ≤ n) :
    polynomialReconstruction n (polynomialCoordinates n p) = p := by
  ext d
  by_cases hd : d < n + 1
  · exact polynomialReconstruction_coeff n (polynomialCoordinates n p) ⟨d, hd⟩
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
    · omega
    · have := polynomialReconstruction_natDegree_le n (polynomialCoordinates n p)
      omega

/-- The finite-dimensional generator on coefficient coordinates, with its canonical
continuous-linear-map structure. -/
def polynomialGeneratorEndomorphism (C₀ : Coefficients) (n : ℕ) :
    (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((polynomialCoordinates n).comp
      ((polynomialGeneratorLinear C₀).comp (polynomialReconstruction n)))

theorem polynomialGeneratorEndomorphism_coordinates (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    polynomialGeneratorEndomorphism C₀ n (polynomialCoordinates n p) =
      polynomialCoordinates n (polynomialGenerator C₀ p) := by
  change polynomialCoordinates n
    (polynomialGenerator C₀ (polynomialReconstruction n (polynomialCoordinates n p))) = _
  rw [polynomialReconstruction_coordinates n p hp]

theorem polynomialGeneratorEndomorphism_pow_coordinates (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (k : ℕ) :
    (polynomialGeneratorEndomorphism C₀ n ^ k) (polynomialCoordinates n p) =
      polynomialCoordinates n ((polynomialGenerator C₀)^[k] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      polynomialGeneratorEndomorphism_coordinates C₀ n _
        ((polynomialGenerator_iterate_natDegree_le C₀ p k).trans hp)]
    rw [Function.iterate_succ_apply']

/-- The coefficient-series definition retains the input degree bound. -/
theorem polynomialFlow_natDegree_le (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    (polynomialFlow C₀ t p).natDegree ≤ p.natDegree := by
  unfold polynomialFlow
  apply natDegree_sum_le_of_forall_le
  intro d hd
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hd; omega)

/-- Coefficients of the definition, including degrees above its finite support. -/
theorem polynomialFlow_coeff_eq_tsum (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ)
    (d : ℕ) :
    (polynomialFlow C₀ t p).coeff d =
      ∑' k : ℕ, (t ^ k / (k.factorial : ℂ)) *
        ((polynomialGenerator C₀)^[k] p).coeff d := by
  by_cases hd : d < p.natDegree + 1
  · simp [polynomialFlow, coeff_monomial, hd]
  · have hz : ∀ k : ℕ, ((polynomialGenerator C₀)^[k] p).coeff d = 0 := by
      intro k
      apply coeff_eq_zero_of_natDegree_lt
      have := polynomialGenerator_iterate_natDegree_le C₀ p k
      omega
    rw [coeff_eq_zero_of_natDegree_lt]
    · simp [hz]
    · have := polynomialFlow_natDegree_le C₀ t p
      omega

private theorem scaled_endomorphism_pow (n : ℕ)
    (G : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) (t : ℂ) (k : ℕ) :
    (t • G) ^ k = t ^ k • G ^ k := by
  induction k with
  | zero => ext v i; simp
  | succ k ih =>
    ext v i
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (t • G ((t ^ k) • (G ^ k) v)) i = _
    rw [G.map_smul]
    simp only [pow_succ', smul_smul, pow_succ', mul_apply_eq_comp, smul_apply]

private theorem scaled_endomorphisms_commute (n : ℕ)
    (G : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) (s t : ℂ) :
    Commute (s • G) (t • G) := by
  apply ContinuousLinearMap.ext
  intro v
  change s • G (t • G v) = t • G (s • G v)
  rw [G.map_smul, G.map_smul]
  simp only [smul_smul, mul_comm]

/-- The coefficient-vector exponential series converges for every complex time. -/
theorem polynomialFlow_coordinates_hasSum (C₀ : Coefficients) (t : ℂ) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) •
      polynomialCoordinates n ((polynomialGenerator C₀)^[k] p))
      ((NormedSpace.exp (t • polynomialGeneratorEndomorphism C₀ n))
        (polynomialCoordinates n p)) := by
  have h := (ContinuousLinearMap.apply ℂ (Fin (n + 1) → ℂ)
    (polynomialCoordinates n p)).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • polynomialGeneratorEndomorphism C₀ n))
  simpa only [ContinuousLinearMap.apply_apply, scaled_endomorphism_pow, _root_.smul_apply,
    polynomialGeneratorEndomorphism_pow_coordinates C₀ n p hp,
    smul_smul, div_eq_mul_inv, mul_comm] using h

/-- Coefficientwise convergence of the source power series, with its exact sum. -/
theorem polynomialFlow_coeff_hasSum (C₀ : Coefficients) (t : ℂ)
    (p : Polynomial ℂ) (d : ℕ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).coeff d)
      ((polynomialFlow C₀ t p).coeff d) := by
  rw [polynomialFlow_coeff_eq_tsum]
  by_cases hd : d < p.natDegree + 1
  · have h := (ContinuousLinearMap.proj (R := ℂ) (⟨d, hd⟩ : Fin (p.natDegree + 1))).hasSum
      (polynomialFlow_coordinates_hasSum C₀ t p.natDegree p le_rfl)
    have hs : Summable (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).coeff d) := by
      simpa [polynomialCoordinates] using h.summable
    exact hs.hasSum
  · have hz : ∀ k : ℕ, ((polynomialGenerator C₀)^[k] p).coeff d = 0 := by
      intro k
      apply coeff_eq_zero_of_natDegree_lt
      have := polynomialGenerator_iterate_natDegree_le C₀ p k
      omega
    simp [hz]

/-- The flow in finite coordinates is the exponential of the restricted generator. -/
theorem polynomialFlow_coordinates_eq_exp (C₀ : Coefficients) (t : ℂ) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    polynomialCoordinates n (polynomialFlow C₀ t p) =
      (NormedSpace.exp (t • polynomialGeneratorEndomorphism C₀ n))
        (polynomialCoordinates n p) := by
  ext i
  have h := (ContinuousLinearMap.proj (R := ℂ) i).hasSum
    (polynomialFlow_coordinates_hasSum C₀ t n p hp)
  exact (polynomialFlow_coeff_hasSum C₀ t p i).unique (by
    simpa [polynomialCoordinates] using h)

/-- Identification with the finite-dimensional endomorphism exponential, in polynomial form. -/
theorem polynomialFlow_eq_exp (C₀ : Coefficients) (t : ℂ) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    polynomialFlow C₀ t p = polynomialReconstruction n
      ((NormedSpace.exp (t • polynomialGeneratorEndomorphism C₀ n))
        (polynomialCoordinates n p)) := by
  rw [← polynomialFlow_coordinates_eq_exp C₀ t n p hp]
  exact (polynomialReconstruction_coordinates n _
    ((polynomialFlow_natDegree_le C₀ t p).trans hp)).symm

@[simp] theorem polynomialFlow_zero_time (C₀ : Coefficients) (p : Polynomial ℂ) :
    polynomialFlow C₀ 0 p = p := by
  rw [polynomialFlow_eq_exp C₀ 0 p.natDegree p le_rfl]
  rw [show (0 : ℂ) • polynomialGeneratorEndomorphism C₀ p.natDegree = 0 from
    zero_smul ℂ (polynomialGeneratorEndomorphism C₀ p.natDegree), NormedSpace.exp_zero]
  exact polynomialReconstruction_coordinates _ _ le_rfl

/-- Lemma 3.4 for arbitrary complex flow times. -/
theorem polynomialFlow_add (C₀ : Coefficients) (s t : ℂ) (p : Polynomial ℂ) :
    polynomialFlow C₀ s (polynomialFlow C₀ t p) = polynomialFlow C₀ (s + t) p := by
  let n := p.natDegree
  let : NormedAlgebra ℚ ((Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hp : p.natDegree ≤ n := le_rfl
  have hq : (polynomialFlow C₀ t p).natDegree ≤ n := polynomialFlow_natDegree_le C₀ t p
  rw [polynomialFlow_eq_exp C₀ s n _ hq, polynomialFlow_coordinates_eq_exp C₀ t n p hp,
    polynomialFlow_eq_exp C₀ (s + t) n p hp,
    show (s + t) • polynomialGeneratorEndomorphism C₀ n =
      s • polynomialGeneratorEndomorphism C₀ n + t • polynomialGeneratorEndomorphism C₀ n from
      add_smul s t (polynomialGeneratorEndomorphism C₀ n),
    NormedSpace.exp_add_of_commute
      (scaled_endomorphisms_commute n (polynomialGeneratorEndomorphism C₀ n) s t)]
  rfl

theorem polynomialFlow_composition (C₀ : Coefficients) : PolynomialFlowComposition C₀ := by
  intro p s t
  exact polynomialFlow_add C₀ s t p

@[simp] theorem polynomialFlow_neg_cancel (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    polynomialFlow C₀ (-t) (polynomialFlow C₀ t p) = p := by
  rw [polynomialFlow_add, neg_add_cancel, polynomialFlow_zero_time]

/-- Invertibility of the polynomial flow makes its degree bound an equality. -/
@[simp] theorem polynomialFlow_natDegree (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    (polynomialFlow C₀ t p).natDegree = p.natDegree := by
  apply le_antisymm (polynomialFlow_natDegree_le C₀ t p)
  have h := polynomialFlow_natDegree_le C₀ (-t) (polynomialFlow C₀ t p)
  simpa only [polynomialFlow_neg_cancel] using h

@[simp] theorem polynomialFlow_zero (C₀ : Coefficients) (t : ℂ) :
    polynomialFlow C₀ t 0 = 0 := by
  rw [polynomialFlow_eq_exp C₀ t 0 0 (by simp)]
  simp

@[simp] theorem polynomialFlow_eq_zero_iff (C₀ : Coefficients) (t : ℂ)
    (p : Polynomial ℂ) : polynomialFlow C₀ t p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hi := polynomialFlow_neg_cancel C₀ t p
    rw [h, polynomialFlow_zero] at hi
    exact hi.symm
  · rintro rfl
    exact polynomialFlow_zero C₀ t

/-- Preservation of the actual polynomial degree, including the zero polynomial. -/
@[simp] theorem polynomialFlow_degree (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    (polynomialFlow C₀ t p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [degree_eq_natDegree ((polynomialFlow_eq_zero_iff C₀ t p).not.mpr hp),
      degree_eq_natDegree hp, polynomialFlow_natDegree]

/-- The top coefficient evolves by the scalar exponential of the diagonal eigenvalue. -/
theorem polynomialFlow_coeff_of_natDegree_le (C₀ : Coefficients) (t : ℂ) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    (polynomialFlow C₀ t p).coeff n =
      Complex.exp (t * polynomialDegreeEigenvalue C₀ n) * p.coeff n := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (t * polynomialDegreeEigenvalue C₀ n)).mul_right (p.coeff n)
  have hsum : HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).coeff n)
      (Complex.exp (t * polynomialDegreeEigenvalue C₀ n) * p.coeff n) := by
    convert hs using 1
    · ext k
      rw [polynomialGenerator_iterate_coeff_of_natDegree_le C₀ n p hp k]
      simp only [smul_eq_mul, mul_pow, div_eq_mul_inv]
      ring
    · rw [Complex.exp_eq_exp_ℂ]
  exact (polynomialFlow_coeff_hasSum C₀ t p n).unique hsum

/-- Proposition 3.1, equation (32), with the exact leading-coefficient normalization. -/
theorem polynomialFlow_leadingCoeff (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    (polynomialFlow C₀ t p).leadingCoeff =
      Complex.exp (t * polynomialDegreeEigenvalue C₀ p.natDegree) * p.leadingCoeff := by
  simp only [Polynomial.leadingCoeff, polynomialFlow_natDegree]
  exact polynomialFlow_coeff_of_natDegree_le C₀ t p.natDegree p le_rfl

/-- The finite-dimensional exponential curve solves the coefficient ODE over complex time. -/
theorem polynomialGeneratorEndomorphism_exp_hasDerivAt (C₀ : Coefficients) (n : ℕ)
    (v : Fin (n + 1) → ℂ) (t : ℂ) :
    HasDerivAt (fun u : ℂ =>
      (NormedSpace.exp (u • polynomialGeneratorEndomorphism C₀ n)) v)
      (polynomialGeneratorEndomorphism C₀ n
        ((NormedSpace.exp (t • polynomialGeneratorEndomorphism C₀ n)) v)) t := by
  have h := (ContinuousLinearMap.apply ℂ (Fin (n + 1) → ℂ) v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (polynomialGeneratorEndomorphism C₀ n) t)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, mul_apply_eq_comp] using h

/-- The same coefficient ODE along real time, with the explicit complex cast in the exponent. -/
theorem polynomialGeneratorEndomorphism_exp_real_hasDerivAt (C₀ : Coefficients) (n : ℕ)
    (v : Fin (n + 1) → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      (NormedSpace.exp ((u : ℂ) • polynomialGeneratorEndomorphism C₀ n)) v)
      (polynomialGeneratorEndomorphism C₀ n
        ((NormedSpace.exp ((t : ℂ) • polynomialGeneratorEndomorphism C₀ n)) v)) t := by
  have h := (polynomialGeneratorEndomorphism_exp_hasDerivAt C₀ n v (t : ℂ)).hasFDerivAt
  have hr := (h.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
    one_smul] using hr

/-- Differentiating the polynomial flow in any fixed degree-bounded coordinate space. -/
theorem polynomialFlow_coordinates_hasDerivAt (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (t : ℂ) :
    HasDerivAt (fun u : ℂ => polynomialCoordinates n (polynomialFlow C₀ u p))
      (polynomialCoordinates n (polynomialGenerator C₀ (polynomialFlow C₀ t p))) t := by
  have h := polynomialGeneratorEndomorphism_exp_hasDerivAt C₀ n
    (polynomialCoordinates n p) t
  simpa only [← polynomialFlow_coordinates_eq_exp C₀ _ n p hp,
    polynomialGeneratorEndomorphism_coordinates C₀ n _
      ((polynomialFlow_natDegree_le C₀ t p).trans hp)] using h

/-- Entire dependence of the finite coefficient vector on complex time. -/
theorem polynomialFlow_coordinates_analyticAt (C₀ : Coefficients) (n : ℕ)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (t : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => polynomialCoordinates n (polynomialFlow C₀ u p)) t := by
  let G := polynomialGeneratorEndomorphism C₀ n
  have hlin := (ContinuousLinearMap.toSpanSingleton ℂ G).analyticAt t
  have he := (NormedSpace.exp_analytic (𝕂 := ℂ) (t • G)).comp
    (f := fun u : ℂ => u • G) (x := t) hlin
  have hv := (ContinuousLinearMap.apply ℂ (Fin (n + 1) → ℂ)
    (polynomialCoordinates n p)).analyticAt (NormedSpace.exp (t • G))
  have h := hv.comp (f := fun u : ℂ => NormedSpace.exp (u • G)) (x := t) he
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.apply_apply, G, ← polynomialFlow_coordinates_eq_exp C₀ _ n p hp] using h

/-- Evaluation after finite reconstruction is a bounded linear functional. -/
def polynomialEvaluation (n : ℕ) (z : ℂ) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun v := (polynomialReconstruction n v).eval z
      map_add' v w := by simp
      map_smul' c v := by simp }

theorem polynomialEvaluation_coordinates (n : ℕ) (p : Polynomial ℂ)
    (hp : p.natDegree ≤ n) (z : ℂ) :
    polynomialEvaluation n z (polynomialCoordinates n p) = p.eval z := by
  change (polynomialReconstruction n (polynomialCoordinates n p)).eval z = _
  rw [polynomialReconstruction_coordinates n p hp]

/-- Equation (10) also converges after evaluation at every complex spatial point. -/
theorem polynomialFlow_eval_hasSum (C₀ : Coefficients) (t z : ℂ) (p : Polynomial ℂ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).eval z) ((polynomialFlow C₀ t p).eval z) := by
  have h := (polynomialEvaluation p.natDegree z).hasSum
    (polynomialFlow_coordinates_hasSum C₀ t p.natDegree p le_rfl)
  rw [← polynomialFlow_coordinates_eq_exp C₀ t p.natDegree p le_rfl] at h
  simpa only [map_smul, smul_eq_mul, polynomialEvaluation_coordinates _ _
    (polynomialFlow_natDegree_le C₀ t p) z,
    polynomialEvaluation_coordinates _ _
      (polynomialGenerator_iterate_natDegree_le C₀ p _) z] using h

/-- Fixed-bound finite polynomial evaluation formula. -/
theorem polynomialFlow_eval_eq_sum (C₀ : Coefficients) (t z : ℂ) (p : Polynomial ℂ) :
    (polynomialFlow C₀ t p).eval z = ∑ i : Fin (p.natDegree + 1),
      (polynomialFlow C₀ t p).coeff (i : ℕ) * z ^ (i : ℕ) := by
  have h := polynomialReconstruction_coordinates p.natDegree (polynomialFlow C₀ t p)
    (polynomialFlow_natDegree_le C₀ t p)
  simpa [polynomialReconstruction, polynomialCoordinates, eval_finsetSum] using congrArg (fun q : Polynomial ℂ => q.eval z) h.symm

/-- Proposition 3.1: the flow is jointly entire in time and the spatial evaluation variable. -/
theorem polynomialFlow_eval_analyticAt (C₀ : Coefficients) (p : Polynomial ℂ) (tz : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => (polynomialFlow C₀ w.1 p).eval w.2) tz := by
  simp_rw [polynomialFlow_eval_eq_sum]
  apply Finset.analyticAt_fun_sum
  intro i _
  have hcoord := polynomialFlow_coordinates_analyticAt C₀ p.natDegree p le_rfl tz.1
  have hproj := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt
    (polynomialCoordinates p.natDegree (polynomialFlow C₀ tz.1 p))
  have hc₀ := hproj.comp
    (f := fun u : ℂ => polynomialCoordinates p.natDegree (polynomialFlow C₀ u p))
    (x := tz.1) hcoord
  have hc := hc₀.comp (f := fun w : ℂ × ℂ => w.1) (x := tz)
    (analyticAt_fst (𝕜 := ℂ) (p := tz))
  have hz := (analyticAt_snd (𝕜 := ℂ) (p := tz)).pow (i : ℕ)
  simpa only [Function.comp_def, polynomialCoordinates, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.proj_apply, Pi.pow_apply] using! hc.mul hz

/-- Absolute convergence of each coefficient series in equation (10). -/
theorem polynomialFlow_coeff_norm_summable (C₀ : Coefficients) (t : ℂ)
    (p : Polynomial ℂ) (d : ℕ) :
    Summable (fun k : ℕ => ‖(t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).coeff d‖) :=
  summable_norm_iff.mpr (polynomialFlow_coeff_hasSum C₀ t p d).summable

/-- Absolute convergence of the evaluated source series at every complex pair. -/
theorem polynomialFlow_eval_norm_summable (C₀ : Coefficients) (t z : ℂ)
    (p : Polynomial ℂ) :
    Summable (fun k : ℕ => ‖(t ^ k / (k.factorial : ℂ)) *
      ((polynomialGenerator C₀)^[k] p).eval z‖) :=
  summable_norm_iff.mpr (polynomialFlow_eval_hasSum C₀ t z p).summable

end
end ExactSolIPS
