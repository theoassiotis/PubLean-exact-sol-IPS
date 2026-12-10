module

public import ExactSolIPS.VandermondeFlow
public import ExactSolIPS.ScalarItoTests
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open Matrix Polynomial
open scoped BigOperators ContDiff

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The one-coordinate section of a function of the ordered row. -/
def coordinateSection {N : ℕ} {E : Type*} (f : (Fin N → ℝ) → E)
    (x : Fin N → ℝ) (i : Fin N) : ℝ → E :=
  fun r => f (Function.update x i r)

/-- The sum of the independent one-coordinate generators before killing. -/
def vectorGenerator {N : ℕ} (C₀ : Coefficients) (f : (Fin N → ℝ) → ℂ)
    (x : Fin N → ℝ) : ℂ :=
  ∑ i : Fin N, ((C₀.a (x i) : ℂ) * deriv (deriv (coordinateSection f x i)) (x i) +
    (C₀.b (x i) : ℂ) * deriv (coordinateSection f x i) (x i))

private theorem hasDerivAt_eval_flow_zero (C₀ : Coefficients) (p : Polynomial ℂ) (x : ℂ) :
    HasDerivAt (fun t : ℝ => (polynomialFlow C₀ (t : ℂ) p).eval x)
      ((polynomialGenerator C₀ p).eval x) 0 := by
  let n := p.natDegree
  have h := polynomialGeneratorEndomorphism_exp_real_hasDerivAt C₀ n (polynomialCoordinates n p) 0
  have hOut := ((polynomialEvaluation n x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hn (t : ℝ) : (polynomialFlow C₀ (t : ℂ) p).natDegree ≤ n :=
    polynomialFlow_natDegree_le C₀ (t : ℂ) p
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ← polynomialFlow_coordinates_eq_exp C₀ _ n p le_rfl, Complex.ofReal_zero,
    polynomialFlow_zero_time, polynomialGeneratorEndomorphism_coordinates C₀ n p le_rfl,
    polynomialEvaluation_coordinates n _ (hn _) x,
    polynomialEvaluation_coordinates n _ (polynomialGenerator_natDegree_le C₀ p) x] using hOut

private theorem det_row_expansion {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private def polynomialRowDet {N : ℕ} (p : Fin N → Polynomial ℂ) (x : Fin N → ℝ) : ℂ :=
  (Matrix.of fun i j => (p j).eval (x i : ℂ)).det

private theorem section_polynomialRowDet {N : ℕ} (p : Fin N → Polynomial ℂ)
    (x : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    coordinateSection (polynomialRowDet p) x i u =
      ∑ σ : Equiv.Perm (Fin N),
        ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
          ∏ j ∈ Finset.univ.erase i, (p (σ j)).eval (x j : ℂ)) *
        (p (σ i)).eval (u : ℂ) := by
  unfold coordinateSection polynomialRowDet
  rw [det_row_expansion]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  have h := Finset.mul_prod_erase (s := Finset.univ) (a := i)
    (f := fun j => (p (σ j)).eval ((Function.update x i u j : ℝ) : ℂ))
    (Finset.mem_univ i)
  have he : (∏ j ∈ Finset.univ.erase i, (p (σ j)).eval ((Function.update x i u j : ℝ) : ℂ)) =
      ∏ j ∈ Finset.univ.erase i, (p (σ j)).eval (x j : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h, Function.update_self, he]
  ring

private theorem hasDerivAt_sum_polynomialSections {A : Type*} [Fintype A]
    (c : A → ℂ) (p : A → Polynomial ℂ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => ∑ i, c i * (p i).eval (r : ℂ))
      (∑ i, c i * (p i).derivative.eval (u : ℂ)) u :=
  HasDerivAt.fun_sum (fun i _ => (hasDerivAt_polynomial_realAxis (p i) u).const_mul (c i))

private theorem generator_polynomialRowDet {N : ℕ} (C₀ : Coefficients)
    (p : Fin N → Polynomial ℂ) (x : Fin N → ℝ) :
    vectorGenerator C₀ (polynomialRowDet p) x =
      ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, (p (σ j)).eval (x j : ℂ)) *
          (polynomialGenerator C₀ (p (σ i))).eval (x i : ℂ) := by
  classical
  let c (i : Fin N) (σ : Equiv.Perm (Fin N)) : ℂ :=
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ j ∈ Finset.univ.erase i, (p (σ j)).eval (x j : ℂ)
  have hOne (i : Fin N) :
      deriv (coordinateSection (polynomialRowDet p) x i) = fun u : ℝ =>
        ∑ σ, c i σ * (p (σ i)).derivative.eval (u : ℂ) := by
    rw [funext (section_polynomialRowDet p x i)]
    exact funext fun u => (hasDerivAt_sum_polynomialSections (c i) (fun σ => p (σ i)) u).deriv
  have hTwo (i : Fin N) : deriv (deriv (coordinateSection (polynomialRowDet p) x i)) (x i) =
      ∑ σ, c i σ * (p (σ i)).derivative.derivative.eval (x i : ℂ) := by
    rw [hOne i]
    exact (hasDerivAt_sum_polynomialSections (c i) (fun σ => (p (σ i)).derivative) (x i)).deriv
  unfold vectorGenerator
  simp_rw [hTwo, hOne]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro i _
  simp only [polynomialGenerator, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    Coefficients.a, Coefficients.b, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, c]
  ring

private theorem hasDerivAt_flow_polynomialRowDet {N : ℕ} (C₀ : Coefficients)
    (p : Fin N → Polynomial ℂ) (x : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => polynomialRowDet (fun j => polynomialFlow C₀ (t : ℂ) (p j)) x)
      (vectorGenerator C₀ (polynomialRowDet p) x) 0 := by
  classical
  rw [generator_polynomialRowDet]
  simp only [polynomialRowDet, det_row_expansion, Matrix.of_apply]
  refine HasDerivAt.fun_sum (fun σ _ => ?_)
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i : Fin N => fun _ =>
    hasDerivAt_eval_flow_zero C₀ (p (σ i)) (x i : ℂ))
  simpa only [polynomialFlow_zero_time, Complex.ofReal_zero, smul_eq_mul] using
    h.const_mul (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

/-- The exact Vandermonde eigenfunction in (24), at generator level. This
is the derivative at zero of the checked flowed determinant in (74). -/
theorem vectorGenerator_vandermonde {N : ℕ} (C₀ : Coefficients) (x : Fin N → ℝ) :
    vectorGenerator C₀ (fun z => (vandermonde z : ℂ)) x =
      (vandermondeEigenvalue C₀ N : ℂ) * (vandermonde x : ℂ) := by
  let p : Fin N → Polynomial ℂ := fun j => X ^ j.val
  have hP : polynomialRowDet p = fun z => (vandermonde z : ℂ) := by
    funext z
    rw [← det_vandermonde_complex_ofReal z]
    simp only [polynomialRowDet, p, eval_pow, eval_X, Matrix.vandermonde]
  have hF : (fun t : ℝ => polynomialRowDet (fun j => polynomialFlow C₀ (t : ℂ) (p j)) x) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (vandermondeEigenvalue C₀ N : ℂ)) * (vandermonde x : ℂ) := by
    funext t
    rw [polynomialRowDet, det_polynomialFlow_monomials, det_vandermonde_complex_ofReal]
  have h := hasDerivAt_flow_polynomialRowDet C₀ p x
  rw [hP, hF] at h
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (vandermondeEigenvalue C₀ N : ℂ)) *
      (vandermonde x : ℂ)) ((vandermondeEigenvalue C₀ N : ℂ) * (vandermonde x : ℂ)) 0 := by
    have hId : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using hasDerivAt_polynomial_realAxis (X : Polynomial ℂ) 0
    simpa [Complex.ofReal_zero] using
      ((Complex.hasDerivAt_exp _).scomp (0 : ℝ) (hId.mul_const (vandermondeEigenvalue C₀ N : ℂ))).mul_const
        (vandermonde x : ℂ)
  exact h.deriv.symm.trans he.deriv

private theorem contDiff_coordinateUpdate {N : ℕ} (x : Fin N → ℝ) (i : Fin N)
    (m : WithTop ℕ∞) : ContDiff ℝ m (Function.update x i) := by
  apply contDiff_pi.mpr
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [show (fun u => Function.update x j u j) = id from funext (fun _ => Function.update_self ..)]
    exact contDiff_id
  · simpa only [Function.update_of_ne hj] using (contDiff_const : ContDiff ℝ m (fun _ : ℝ => x j))

theorem contDiff_coordinateSection {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : WithTop ℕ∞} {f : (Fin N → ℝ) → E}
    (hf : ContDiff ℝ m f) (x : Fin N → ℝ) (i : Fin N) :
    ContDiff ℝ m (coordinateSection f x i) :=
  hf.comp (contDiff_coordinateUpdate x i m)

private theorem hasDerivAt_coordinateUpdate {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (r : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i 1) r := by
  apply hasDerivAt_pi.mpr
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [show (fun u => Function.update x j u j) = id from funext (fun _ => Function.update_self ..),
      Pi.single_eq_same]
    exact hasDerivAt_id r
  · simpa only [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const r (x j)

/-- The coordinate line and the Fréchet derivative conventions use the
same unit basis vector. -/
theorem hasDerivAt_coordinateSection {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin N → ℝ) → E} {x : Fin N → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin N) :
    HasDerivAt (coordinateSection f x i) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have h := hf.hasFDerivAt
  rw [← Function.update_eq_self i x] at h
  have he := h.comp_hasDerivAt (x i) (hasDerivAt_coordinateUpdate x i (x i))
  unfold coordinateSection
  simpa only [Function.comp_def, Function.update_eq_self] using he

theorem contDiff_vandermonde_generator {N : ℕ} (m : WithTop ℕ∞) :
    ContDiff ℝ m (vandermonde : (Fin N → ℝ) → ℝ) := by
  unfold vandermonde
  fun_prop

private theorem deriv_deriv_mul_of_contDiff {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv (f*g)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hdf := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hdg := hg.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hD : deriv (f*g) = deriv f * g + f * deriv g := by
    funext z
    exact ((hdf z).hasDerivAt.mul ((hdg z).hasDerivAt)).deriv
  rw [hD]
  have h := (((hf.differentiable_deriv_two x).hasDerivAt).mul (hdg x).hasDerivAt).add
    ((hdf x).hasDerivAt.mul (hg.differentiable_deriv_two x).hasDerivAt)
  rw [h.deriv]
  ring

/-- Product rule for the independent generator. The cross term carries
`2a`, the same normalization as the coordinate quadratic brackets. -/
theorem vectorGenerator_mul {N : ℕ} (C₀ : Coefficients) {f g : (Fin N → ℝ) → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Fin N → ℝ) :
    vectorGenerator C₀ (f*g) x = f x * vectorGenerator C₀ g x + g x * vectorGenerator C₀ f x +
      ∑ i : Fin N, (2 * C₀.a (x i) : ℂ) * deriv (coordinateSection f x i) (x i) *
        deriv (coordinateSection g x i) (x i) := by
  unfold vectorGenerator
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hF := contDiff_coordinateSection hf x i
  have hG := contDiff_coordinateSection hg x i
  have hEvalF : coordinateSection f x i (x i) = f x := by simp [coordinateSection]
  have hEvalG : coordinateSection g x i (x i) = g x := by simp [coordinateSection]
  have h₁ : HasDerivAt (coordinateSection (f*g) x i)
      (deriv (coordinateSection f x i) (x i) * g x + f x * deriv (coordinateSection g x i) (x i))
      (x i) := by
    have h := ((hF.differentiable (by decide) (x i)).hasDerivAt).mul
      (hG.differentiable (by decide) (x i)).hasDerivAt
    change HasDerivAt (coordinateSection f x i * coordinateSection g x i) _ _
    rw [hEvalF,hEvalG] at h
    exact h
  have h₂ := deriv_deriv_mul_of_contDiff (x := x i) hF hG
  change deriv (deriv (coordinateSection (f*g) x i)) (x i) = _ at h₂
  rw [h₁.deriv, h₂, hEvalF, hEvalG]
  ring

end
end ExactSolIPS
