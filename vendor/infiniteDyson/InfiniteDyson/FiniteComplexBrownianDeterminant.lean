module

public import InfiniteDyson.ImaginaryGaussianPolynomial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual finite independent-imaginary-endpoint expectations of the Lagrange
determinant. Leibniz expansion and product-measure Fubini reduce the expectation
to the shared monic polynomial transform. These are unrestricted Gaussian
algebra identities and assert no killed-process identification.

The complex Leibniz/Fubini lemmas generalize the real-valued
`InterlacingDiffusions.Analysis.IidVandermonde` proof in the bundled source. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Finset Matrix
open scoped NNReal ENNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

private theorem complex_det_columns_expansion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, M (σ j) j := by
  rw [Matrix.det_apply']

/-- Integrability of an independent-column complex determinant follows from
the integrability of every scalar column entry. -/
theorem integrable_complex_det_columns_pi {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Fin n → Measure E)
    [∀ j, SigmaFinite (μ j)] (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    Integrable (fun y : Fin n → E => (Matrix.of (fun i j => f i j (y j))).det)
      (Measure.pi μ) := by
  simp_rw [complex_det_columns_expansion, Matrix.of_apply]
  apply integrable_finsetSum
  intro σ hσ
  exact (Integrable.fintype_prod (fun j => hf (σ j) j)).const_mul _

/-- Exact complex determinant Fubini, with independently integrated columns. -/
theorem integral_complex_det_columns_pi {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Fin n → Measure E)
    [∀ j, SigmaFinite (μ j)] (f : Fin n → Fin n → E → ℂ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ y : Fin n → E, (Matrix.of (fun i j => f i j (y j))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ t, f i j t ∂μ j)).det := by
  simp_rw [complex_det_columns_expansion, Matrix.of_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ hσ
    exact (Integrable.fintype_prod (fun j => hf (σ j) j)).const_mul _

def finiteComplexLagrangeDeterminant {n : ℕ} (x z : Fin n → ℂ) (y : Fin n → ℝ) : ℂ :=
  (Matrix.of (fun i j : Fin n =>
    (Lagrange.basis Finset.univ x i).eval (z j + Complex.I * (y j : ℂ)))).det

theorem integrable_finiteComplexLagrangeDeterminant
    {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ) (x z : Fin n → ℂ) :
    Integrable (finiteComplexLagrangeDeterminant x z) (Measure.pi (fun _ : Fin n => μ)) :=
  integrable_complex_det_columns_pi _ _ (fun i j =>
    integrable_polynomial_imaginary_shift hmom (Lagrange.basis Finset.univ x i) (z j))

/-- The exact imaginary expectation of the full Lagrange determinant is the
Vandermonde ratio, on every finite dimension and including zero variance. -/
theorem integral_finiteComplexLagrangeDeterminant
    {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmom : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ)
    {x : Fin n → ℂ} (hx : Function.Injective x) (z : Fin n → ℂ) :
    (∫ y : Fin n → ℝ, finiteComplexLagrangeDeterminant x z y
      ∂Measure.pi (fun _ : Fin n => μ)) =
      (Matrix.vandermonde z).det / (Matrix.vandermonde x).det := by
  change (∫ y : Fin n → ℝ, (Matrix.of (fun i j : Fin n =>
    (Lagrange.basis Finset.univ x i).eval (z j + Complex.I * (y j : ℂ)))).det
      ∂Measure.pi (fun _ : Fin n => μ)) = _
  rw [integral_complex_det_columns_pi _ _ (fun i j =>
      integrable_polynomial_imaginary_shift hmom (Lagrange.basis Finset.univ x i) (z j))]
  simp_rw [integral_polynomial_imaginary_shift hmom]
  exact det_finiteLagrange_eval_of_monic_transform hx z (imaginaryPolynomialTransform μ)
    (fun i => imaginaryPolynomialTransform_X_pow_natDegree μ i.val)
    (fun i => imaginaryPolynomialTransform_X_pow_monic μ i.val)

theorem integrable_finiteComplexLagrangeDeterminant_gaussian
    {n : ℕ} (v : ℝ≥0) (x z : Fin n → ℂ) :
    Integrable (finiteComplexLagrangeDeterminant x z)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) :=
  integrable_finiteComplexLagrangeDeterminant (gaussianReal 0 v)
    (InterlacingDiffusions.integrable_pow_gaussianReal 0 v) x z

theorem integral_finiteComplexLagrangeDeterminant_gaussian
    {n : ℕ} (v : ℝ≥0) {x : Fin n → ℂ} (hx : Function.Injective x) (z : Fin n → ℂ) :
    (∫ y : Fin n → ℝ, finiteComplexLagrangeDeterminant x z y
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      (Matrix.vandermonde z).det / (Matrix.vandermonde x).det :=
  integral_finiteComplexLagrangeDeterminant (gaussianReal 0 v)
    (InterlacingDiffusions.integrable_pow_gaussianReal 0 v) hx z

/-- A weight independent of the imaginary endpoints is retained exactly. -/
theorem integral_weighted_finiteComplexLagrangeDeterminant_gaussian
    {n : ℕ} (v : ℝ≥0) {x : Fin n → ℂ} (hx : Function.Injective x)
    (z : Fin n → ℂ) (w : ℂ) :
    (∫ y : Fin n → ℝ, w * finiteComplexLagrangeDeterminant x z y
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      w * ((Matrix.vandermonde z).det / (Matrix.vandermonde x).det) := by
  rw [integral_const_mul, integral_finiteComplexLagrangeDeterminant_gaussian v hx z]

/-- Product-law form of the weighted identity. The outer variable may encode
an entire real Brownian path; only its terminal endpoints enter the determinant.
The displayed integrability is exactly the obligation for ordinary complex
Fubini, with no stochastic-process identification. -/
theorem integral_prod_weighted_finiteComplexLagrangeDeterminant_gaussian
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} (v : ℝ≥0) {x : Fin n → ℂ} (hx : Function.Injective x)
    (z : A → Fin n → ℂ) (w : A → ℂ)
    (hi : Integrable (fun p : A × (Fin n → ℝ) =>
      w p.1 * finiteComplexLagrangeDeterminant x (z p.1) p.2)
      (ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v)))) :
    (∫ p : A × (Fin n → ℝ), w p.1 * finiteComplexLagrangeDeterminant x (z p.1) p.2
      ∂ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) =
      ∫ a : A, w a * ((Matrix.vandermonde (z a)).det / (Matrix.vandermonde x).det) ∂ρ := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun a =>
    integral_weighted_finiteComplexLagrangeDeterminant_gaussian v hx (z a) (w a)

theorem integrable_complex_gaussian_pair_pow (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun p : ℝ × ℝ => ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ^ k)
      ((gaussianReal m v).prod (gaussianReal 0 v)) := by
  simp_rw [add_pow]
  apply integrable_finsetSum
  intro j hj
  have ha : Integrable (fun y : ℝ => (y : ℂ) ^ j) (gaussianReal m v) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
      Complex.ofRealCLM.integrable_comp (InterlacingDiffusions.integrable_pow_gaussianReal m v j)
  have hb := integrable_imaginary_pow
    (InterlacingDiffusions.integrable_pow_gaussianReal 0 v (k - j))
  exact (ha.mul_prod hb).mul_const (k.choose j : ℂ)

theorem integrable_polynomial_complex_gaussian_pair (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun q : ℝ × ℝ => p.eval ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      ((gaussianReal m v).prod (gaussianReal 0 v)) := by
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact integrable_finsetSum _ fun k hk => (integrable_complex_gaussian_pair_pow m v k).const_mul _

/-- Joint Gaussian integrability is proved by regrouping the real and imaginary
coordinate laws into independent pairs, followed by the complex Leibniz sum. -/
theorem integrable_finiteComplexLagrangeDeterminant_real_imaginary_gaussian
    {n : ℕ} (v : ℝ≥0) (m : Fin n → ℝ) (x : Fin n → ℂ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      finiteComplexLagrangeDeterminant x (fun j => (p.1 j : ℂ)) p.2)
      ((Measure.pi (fun j => gaussianReal (m j) v)).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) := by
  have hp := integrable_complex_det_columns_pi
    (fun j : Fin n => (gaussianReal (m j) v).prod (gaussianReal 0 v))
    (fun i j (q : ℝ × ℝ) => (Lagrange.basis Finset.univ x i).eval
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
    (fun i j => integrable_polynomial_complex_gaussian_pair (Lagrange.basis Finset.univ x i) (m j) v)
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun j => gaussianReal (m j) v) (fun _ => gaussianReal 0 v)).integrable_comp_emb
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding).mp hp

/-- Bounded measurable weights of all real endpoints are integrable against
the actual full complex Gaussian determinant. -/
theorem integrable_weighted_finiteComplexLagrangeDeterminant_real_imaginary_gaussian
    {n : ℕ} (v : ℝ≥0) (m : Fin n → ℝ) (x : Fin n → ℂ)
    (w : (Fin n → ℝ) → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      w p.1 * finiteComplexLagrangeDeterminant x (fun j => (p.1 j : ℂ)) p.2)
      ((Measure.pi (fun j => gaussianReal (m j) v)).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) :=
  (integrable_finiteComplexLagrangeDeterminant_real_imaginary_gaussian v m x).bdd_mul
    (hw.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC p.1)

/-- Exact finite complex Brownian endpoint algebra with arbitrary bounded
measurable real-endpoint weight. All joint integrability and Fubini obligations
are proved, and the imaginary Gaussian integrations leave the precise weighted
Vandermonde ratio. -/
theorem integral_weighted_finiteComplexLagrangeDeterminant_real_imaginary_gaussian
    {n : ℕ} (v : ℝ≥0) (m : Fin n → ℝ) {x : Fin n → ℂ} (hx : Function.Injective x)
    (w : (Fin n → ℝ) → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) :
    (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      w p.1 * finiteComplexLagrangeDeterminant x (fun j => (p.1 j : ℂ)) p.2
      ∂(Measure.pi (fun j => gaussianReal (m j) v)).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) =
      ∫ a : Fin n → ℝ, w a * ((Matrix.vandermonde (fun j => (a j : ℂ))).det /
        (Matrix.vandermonde x).det) ∂Measure.pi (fun j => gaussianReal (m j) v) :=
  integral_prod_weighted_finiteComplexLagrangeDeterminant_gaussian
    (Measure.pi (fun j => gaussianReal (m j) v)) v hx
    (fun a j => (a j : ℂ)) w
    (integrable_weighted_finiteComplexLagrangeDeterminant_real_imaginary_gaussian v m x w hw C hC)

/-- Gaussian terminal laws suffice for joint integrability even when the
bounded weight sees the entire real path. -/
theorem integrable_weighted_finiteComplexLagrangeDeterminant_of_terminal_gaussian_law
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} (v : ℝ≥0) (m : Fin n → ℝ) (x : Fin n → ℂ)
    (Z : A → Fin n → ℝ)
    (hZ : MeasurePreserving Z ρ (Measure.pi (fun j => gaussianReal (m j) v)))
    (w : A → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) :
    Integrable (fun p : A × (Fin n → ℝ) =>
      w p.1 * finiteComplexLagrangeDeterminant x (fun j => (Z p.1 j : ℂ)) p.2)
      (ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) := by
  have hpres := hZ.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin n => gaussianReal 0 v)))
  have hp := hpres.integrable_comp_of_integrable
    (integrable_finiteComplexLagrangeDeterminant_real_imaginary_gaussian v m x)
  exact hp.bdd_mul (hw.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hC p.1)

/-- The weighted imaginary-endpoint algebra for a real path law with actual
Gaussian terminal vector. This retains arbitrary bounded measurable path
observables and has no extra joint-integrability premise. -/
theorem integral_weighted_finiteComplexLagrangeDeterminant_of_terminal_gaussian_law
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} (v : ℝ≥0) (m : Fin n → ℝ) {x : Fin n → ℂ} (hx : Function.Injective x)
    (Z : A → Fin n → ℝ)
    (hZ : MeasurePreserving Z ρ (Measure.pi (fun j => gaussianReal (m j) v)))
    (w : A → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) :
    (∫ p : A × (Fin n → ℝ),
      w p.1 * finiteComplexLagrangeDeterminant x (fun j => (Z p.1 j : ℂ)) p.2
      ∂ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) =
      ∫ a : A, w a * ((Matrix.vandermonde (fun j => (Z a j : ℂ))).det /
        (Matrix.vandermonde x).det) ∂ρ :=
  integral_prod_weighted_finiteComplexLagrangeDeterminant_gaussian ρ v hx
    (fun a j => (Z a j : ℂ)) w
    (integrable_weighted_finiteComplexLagrangeDeterminant_of_terminal_gaussian_law
      ρ v m x Z hZ w hw C hC)

/-- The source product formula for every polynomial entry of the determinant. -/
theorem finiteComplexLagrangeDeterminant_eq_products
    {n : ℕ} (x z : Fin n → ℂ) (y : Fin n → ℝ) :
    finiteComplexLagrangeDeterminant x z y =
      (Matrix.of (fun i j : Fin n => ∏ k ∈ Finset.univ.erase i,
        ((z j + Complex.I * (y j : ℂ)) - x k) / (x i - x k))).det := by
  unfold finiteComplexLagrangeDeterminant
  congr 1
  ext i j
  exact finiteLagrange_eval x i (z j + Complex.I * (y j : ℂ))

theorem complex_vandermonde_ofReal {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.vandermonde (fun j => (x j : ℂ))).det = (InterlacingDiffusions.vandermonde x : ℂ) := by
  have h := Complex.ofRealHom.map_det (Matrix.vandermonde x)
  calc
    _ = ((Matrix.vandermonde x).map Complex.ofRealHom).det := by
      congr 1
      ext i j
      simp [Matrix.vandermonde]
    _ = Complex.ofRealHom (Matrix.vandermonde x).det := h.symm
    _ = _ := rfl

/-- Real initial labels give exactly the real source Vandermonde ratio inside
the complex expectation, with the positive orientation fixed by the determinant. -/
theorem integral_weighted_finiteComplexLagrangeDeterminant_real_nodes
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} (v : ℝ≥0) (x : Fin n → ℝ) (hx : Function.Injective x)
    (Z : A → Fin n → ℝ)
    (hZ : MeasurePreserving Z ρ (Measure.pi (fun j => gaussianReal (x j) v)))
    (w : A → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) :
    (∫ p : A × (Fin n → ℝ),
      w p.1 * finiteComplexLagrangeDeterminant (fun j => (x j : ℂ))
        (fun j => (Z p.1 j : ℂ)) p.2
      ∂ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) =
      ∫ a : A, w a * ((InterlacingDiffusions.vandermonde (Z a) /
        InterlacingDiffusions.vandermonde x : ℝ) : ℂ) ∂ρ := by
  have hxc : Function.Injective (fun j => (x j : ℂ)) :=
    fun i j h => hx (Complex.ofReal_injective h)
  rw [integral_weighted_finiteComplexLagrangeDeterminant_of_terminal_gaussian_law
    ρ v x hxc Z hZ w hw C hC]
  apply integral_congr_ae
  exact Eventually.of_forall fun a => by
    dsimp only
    simp only [complex_vandermonde_ofReal, Complex.ofReal_div]

end
end InfiniteDyson
