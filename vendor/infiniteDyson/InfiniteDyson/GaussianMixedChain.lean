module

public import InfiniteDyson.AndreiefChainIntegrability

/-! Actual Gaussian determinant chains with scalar Lebesgue measure plus
finitely many Dirac insertions. Polynomial envelopes discharge all full-chain
and scalar pairing integrability, independently of stochastic identification. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Finset Set Filter
open scoped BigOperators NNReal ENNReal Polynomial

namespace InfiniteDyson
noncomputable section

/-- A common polynomial growth envelope. -/
def gaussianChainWeight (d : ℕ) (x : ℝ) : ℝ := (1 + |x|) ^ d

theorem gaussianChainWeight_nonneg (d : ℕ) (x : ℝ) : 0 ≤ gaussianChainWeight d x := by
  unfold gaussianChainWeight
  positivity

theorem one_le_gaussianChainWeight (d : ℕ) (x : ℝ) : 1 ≤ gaussianChainWeight d x :=
  one_le_pow₀ (by linarith [abs_nonneg x])

theorem gaussianChainWeight_add_le (d : ℕ) (x y : ℝ) :
    gaussianChainWeight d (x + y) ≤ gaussianChainWeight d x * gaussianChainWeight d y := by
  unfold gaussianChainWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ha := abs_add_le x y
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem integrable_gaussianChainWeight (d : ℕ) (m : ℝ) (v : ℝ≥0) :
    Integrable (gaussianChainWeight d) (gaussianReal m v) := by
  unfold gaussianChainWeight
  simp_rw [add_pow]
  apply integrable_finsetSum
  intro j hj
  have h := (InterlacingDiffusions.integrable_pow_gaussianReal m v (d - j)).norm
  have h' : Integrable (fun y : ℝ => |y| ^ (d - j)) (gaussianReal m v) := by
    simpa only [norm_pow, Real.norm_eq_abs] using h
  simpa only [one_pow, one_mul] using h'.mul_const (d.choose j : ℝ)

theorem integral_gaussianChainWeight_le (d : ℕ) (x : ℝ) (v : ℝ≥0) :
    (∫ y, gaussianChainWeight d y ∂gaussianReal x v) ≤
      (∫ y, gaussianChainWeight d y ∂gaussianReal 0 v) * gaussianChainWeight d x := by
  have hm : (gaussianReal 0 v).map (fun y : ℝ => x + y) = gaussianReal x v := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v) x
  have hi : Integrable (fun y : ℝ => gaussianChainWeight d (x + y)) (gaussianReal 0 v) := by
    have hp : MeasurePreserving (fun y : ℝ => x + y) (gaussianReal 0 v) (gaussianReal x v) :=
      ⟨by fun_prop, hm⟩
    exact hp.integrable_comp_of_integrable (integrable_gaussianChainWeight d x v)
  have he := integral_map (μ := gaussianReal 0 v) (φ := fun y : ℝ => x + y)
    (by fun_prop) (by rw [hm]; exact (integrable_gaussianChainWeight d x v).aestronglyMeasurable)
  rw [hm] at he
  rw [he]
  calc
    _ ≤ ∫ y, gaussianChainWeight d x * gaussianChainWeight d y ∂gaussianReal 0 v :=
      integral_mono hi ((integrable_gaussianChainWeight d 0 v).const_mul _)
        (gaussianChainWeight_add_le d x)
    _ = _ := by rw [integral_const_mul]; ring

/-- The scalar reference measure with finitely many marked atoms.
Repeated mark locations are counted with their full multiplicities. -/
def gaussianMarkedMeasure {r : ℕ} (a : Fin r → ℝ) : Measure ℝ :=
  volume + ∑ j, Measure.dirac (a j)

instance {r : ℕ} (a : Fin r → ℝ) : SigmaFinite (gaussianMarkedMeasure a) := by
  unfold gaussianMarkedMeasure
  infer_instance

/-- One actual Gaussian transition against the mixed reference measure. -/
def gaussianMarkedStep {r : ℕ} (v : ℝ≥0) (a : Fin r → ℝ) : AndreiefChainStep where
  measure := gaussianMarkedMeasure a
  sigmaFinite := inferInstance
  kernel x y := (gaussianPDFReal x v y : ℂ)

theorem gaussianPDFReal_le_height (x y : ℝ) (v : ℝ≥0) :
    gaussianPDFReal x v y ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have he : Real.exp (-(y - x) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.mpr (sq_nonneg _)
    · positivity
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)

/-- All scalar weighted Gaussian/mark pairings are actual L¹ functions. -/
theorem integrable_gaussianMarked_weight {r : ℕ} (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : Fin r → ℝ) (x : ℝ) :
    Integrable (fun y => ‖(gaussianPDFReal x v y : ℂ)‖ * gaussianChainWeight d y)
      (gaussianMarkedMeasure a) := by
  have hi := integrable_gaussianChainWeight d x v
  rw [gaussianReal_of_var_ne_zero x hv] at hi
  have hi' := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF x v)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hi
  have hvol : Integrable (fun y => ‖(gaussianPDFReal x v y : ℂ)‖ * gaussianChainWeight d y) volume := by
    simpa only [toReal_gaussianPDF, smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)] using hi'
  apply hvol.add_measure
  apply integrable_finsetSum_measure.mpr
  intro j hj
  apply integrable_dirac
  exact enorm_lt_top

/-- Mixed integration is exactly the Gaussian integral plus each marked
value, with repeated marks retained. -/
theorem integral_gaussianMarked_weight {r : ℕ} (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : Fin r → ℝ) (x : ℝ) :
    (∫ y, ‖(gaussianPDFReal x v y : ℂ)‖ * gaussianChainWeight d y ∂gaussianMarkedMeasure a) =
      (∫ y, gaussianChainWeight d y ∂gaussianReal x v) +
        ∑ j, gaussianPDFReal x v (a j) * gaussianChainWeight d (a j) := by
  have hi := integrable_gaussianMarked_weight d hv a x
  change Integrable _ (volume + ∑ j, Measure.dirac (a j)) at hi
  have hsplit := integrable_add_measure.mp hi
  rw [gaussianMarkedMeasure, integral_add_measure hsplit.1 hsplit.2,
    integral_finsetSum_measure (fun j hj => by apply integrable_dirac; exact enorm_lt_top)]
  simp only [integral_dirac, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]

/-- The exact finite scalar bound used for all mixed Gaussian chain integrals. -/
def gaussianMarkedWeightConstant {r : ℕ} (d : ℕ) (v : ℝ≥0) (a : Fin r → ℝ) : ℝ :=
  (∫ y, gaussianChainWeight d y ∂gaussianReal 0 v) +
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * ∑ j, gaussianChainWeight d (a j)

theorem gaussianMarkedWeightConstant_nonneg {r : ℕ} (d : ℕ) (v : ℝ≥0) (a : Fin r → ℝ) :
    0 ≤ gaussianMarkedWeightConstant d v a := by
  apply add_nonneg
  · exact integral_nonneg (gaussianChainWeight_nonneg d)
  · exact mul_nonneg (by positivity) (sum_nonneg (fun j hj => gaussianChainWeight_nonneg d _))

/-- Actual Gaussian heat with finite Dirac insertions preserves every common
polynomial growth envelope. -/
def weighted_gaussianMarkedStep {r : ℕ} (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (a : Fin r → ℝ) : WeightedAndreiefStep (gaussianChainWeight d) (gaussianMarkedStep v a) where
  measurable := by
    have hc : Continuous (Function.uncurry (fun x y : ℝ => (gaussianPDFReal x v y : ℂ))) := by
      unfold gaussianPDFReal
      fun_prop
    exact hc.measurable
  constant := ⟨gaussianMarkedWeightConstant d v a, gaussianMarkedWeightConstant_nonneg d v a⟩
  integrable := integrable_gaussianMarked_weight d hv a
  integral_le x := by
    change (∫ y, ‖(gaussianPDFReal x v y : ℂ)‖ * gaussianChainWeight d y
      ∂gaussianMarkedMeasure a) ≤ gaussianMarkedWeightConstant d v a * gaussianChainWeight d x
    rw [integral_gaussianMarked_weight d hv a x]
    unfold gaussianMarkedWeightConstant
    rw [add_mul]
    apply add_le_add (integral_gaussianChainWeight_le d x v)
    calc
      _ ≤ ∑ j, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * gaussianChainWeight d (a j) := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le_height x (a j) v)
          (gaussianChainWeight_nonneg d _)
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * ∑ j, gaussianChainWeight d (a j) :=
        (mul_sum _ _ _).symm
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (by positivity) (sum_nonneg (fun j hj => gaussianChainWeight_nonneg d _)))
        (one_le_gaussianChainWeight d x)

/-- Scaling a common envelope preserves the same scalar operator constant. -/
def WeightedAndreiefStep.scale {W : ℝ → ℝ} {s : AndreiefChainStep}
    (h : WeightedAndreiefStep W s) (C : ℝ≥0) :
    WeightedAndreiefStep (fun x => (C : ℝ) * W x) s where
  measurable := h.measurable
  constant := h.constant
  integrable x := by
    convert! (h.integrable x).const_mul (C : ℝ) using 1
    funext y
    ring
  integral_le x := by
    have he : (fun y => ‖s.kernel x y‖ * ((C : ℝ) * W y)) =
        fun y => (C : ℝ) * (‖s.kernel x y‖ * W y) := by funext y; ring
    rw [he, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.integral_le x) C.coe_nonneg).trans_eq (by ring)

/-- Explicit uniform polynomial degree for a finite terminal family. -/
def gaussianPolynomialFamilyDegree {n : ℕ} (p : Fin n → ℂ[X]) : ℕ :=
  univ.sup (fun i => (p i).natDegree)

/-- Explicit positive coefficient bound for the same family. -/
def gaussianPolynomialFamilyConstant {n : ℕ} (p : Fin n → ℂ[X]) : ℝ :=
  1 + ∑ i, ∑ k ∈ (p i).support, ‖(p i).coeff k‖

theorem gaussianPolynomialFamilyConstant_nonneg {n : ℕ} (p : Fin n → ℂ[X]) :
    0 ≤ gaussianPolynomialFamilyConstant p := by
  unfold gaussianPolynomialFamilyConstant
  positivity

/-- Every terminal polynomial is bounded by the same explicit polynomial
envelope; this includes the monic transformed Lagrange family. -/
theorem norm_polynomial_eval_le_family_weight {n : ℕ} (p : Fin n → ℂ[X])
    (i : Fin n) (x : ℝ) :
    ‖(p i).eval (x : ℂ)‖ ≤ gaussianPolynomialFamilyConstant p *
      gaussianChainWeight (gaussianPolynomialFamilyDegree p) x := by
  have hcoef : 0 ≤ ∑ k ∈ (p i).support, ‖(p i).coeff k‖ :=
    sum_nonneg (fun k hk => norm_nonneg _)
  have hcsum : (∑ k ∈ (p i).support, ‖(p i).coeff k‖) ≤ gaussianPolynomialFamilyConstant p := by
    unfold gaussianPolynomialFamilyConstant
    exact (single_le_sum (f := fun j : Fin n => ∑ k ∈ (p j).support, ‖(p j).coeff k‖)
      (fun j hj => sum_nonneg (fun k hk => norm_nonneg _)) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hdegree : (p i).natDegree ≤ gaussianPolynomialFamilyDegree p := by
    exact Finset.le_sup (f := fun j : Fin n => (p j).natDegree) (mem_univ i)
  have hpows (k : ℕ) (hk : k ∈ (p i).support) :
      |x| ^ k ≤ gaussianChainWeight (gaussianPolynomialFamilyDegree p) x := by
    unfold gaussianChainWeight
    calc
      _ ≤ (1 + |x|) ^ k := pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)) k
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg x])
        ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdegree)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    _ ≤ ∑ k ∈ (p i).support, ‖(p i).coeff k * (x : ℂ) ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ (p i).support, ‖(p i).coeff k‖ * |x| ^ k := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ k ∈ (p i).support, ‖(p i).coeff k‖ *
        gaussianChainWeight (gaussianPolynomialFamilyDegree p) x := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hpows k hk) (norm_nonneg _)
    _ = (∑ k ∈ (p i).support, ‖(p i).coeff k‖) *
        gaussianChainWeight (gaussianPolynomialFamilyDegree p) x := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcsum (gaussianChainWeight_nonneg _ _)

/-- A mixed Gaussian list contains only actual positive-time heat steps. -/
def IsGaussianMarkedChain (L : List AndreiefChainStep) : Prop :=
  ∀ s ∈ L, ∃ (r : ℕ) (v : ℝ≥0) (a : Fin r → ℝ), v ≠ 0 ∧ s = gaussianMarkedStep v a

/-- Positive-time Gaussian heat kernels with arbitrary finite Dirac marks
satisfy determinant-chain and scalar-pairing integrability. -/
theorem gaussianMarkedChain_integrable {n : ℕ} (p : Fin n → ℂ[X])
    (L : List AndreiefChainStep) (hL : IsGaussianMarkedChain L) :
    AndreiefChainIntegrable (fun i x => (p i).eval (x : ℂ)) L := by
  let d := gaussianPolynomialFamilyDegree p
  let C : ℝ≥0 := ⟨gaussianPolynomialFamilyConstant p, gaussianPolynomialFamilyConstant_nonneg p⟩
  let W := fun x => (C : ℝ) * gaussianChainWeight d x
  apply andreiefChainIntegrable_of_weighted (W := W)
    (fun x => mul_nonneg C.coe_nonneg (gaussianChainWeight_nonneg d x))
    (fun i x => (p i).eval (x : ℂ))
    (fun i => (p i).continuous.measurable.comp Complex.measurable_ofReal)
    (fun i x => norm_polynomial_eval_le_family_weight p i x) L
  intro s hs
  apply Classical.choice
  obtain ⟨r, v, a, hv, rfl⟩ := hL s hs
  exact ⟨(weighted_gaussianMarkedStep d hv a).scale C⟩

/-- Unconditional marked Gaussian chain Andréief, with its exact full-product
factorial normalization and ordinary composed scalar pairings. -/
theorem integral_gaussianMarkedChain_normalized {n : ℕ} (p : Fin n → ℂ[X])
    (L : List AndreiefChainStep) (hL : IsGaussianMarkedChain L) (x : Fin n → ℝ) :
    (∫ y, finiteAndreiefChainIntegrand L (fun i z => (p i).eval (z : ℂ)) x y
      ∂finiteRowChainMeasure n L) / (n.factorial : ℂ) ^ L.length =
      (Matrix.of (fun i j => scalarAndreiefChain L (fun z => (p i).eval (z : ℂ)) (x j))).det :=
  integral_finiteAndreiefChain_normalized L _ (gaussianMarkedChain_integrable p L hL) x

end
end InfiniteDyson
