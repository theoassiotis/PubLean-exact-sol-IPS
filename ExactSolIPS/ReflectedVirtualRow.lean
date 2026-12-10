module

public import ExactSolIPS.ReflectedArrayDensity
public import ExactSolIPS.ReflectedEdgeLaws
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite virtual rows in Proposition 4.9 and Theorem 4.10

On a window ending at a finite cutoff the propagated virtual link is a polynomial.
Its change to fixed monomials cancels against the inverse top Gram at every level.
The signed derivatives of the explicit top dual give the lower-level duals in (57).

The finite-window kernel below is the general growing-row Gram expression. The
results identify its entries, minors, and normalizer in the cutoff limit. Applying
the growing-row correlation identity to the signed array is a separate measure theorem.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Matrix Topology

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The virtual-to-real link is the constant one. Each additional link
integrates a real particle below the finite upper cutoff. -/
def finiteVirtualRow (I : Interval) (B : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, y =>
    ∫ z in I.carrier ∩ Iio B, finiteVirtualRow I B k z * leftIntegralKernel 1 z y

private theorem virtualRow_mem_between {I : Interval} {y B z : ℝ} (hy : y ∈ I.carrier)
    (hB : (B : EReal) ≤ I.upper) (hz : z ∈ Ioo y B) : z ∈ I.carrier :=
  ⟨hy.1.trans (EReal.coe_lt_coe_iff.mpr hz.1), (EReal.coe_lt_coe_iff.mpr hz.2).trans_le hB⟩

theorem finiteVirtualRow_succ {I : Interval} {B y : ℝ} (hB : (B : EReal) ≤ I.upper)
    (hy : y ∈ I.carrier) (k : ℕ) :
    finiteVirtualRow I B (k + 1) y = ∫ z in Ioo y B, finiteVirtualRow I B k z := by
  have hlink : (fun z => finiteVirtualRow I B k z * leftIntegralKernel 1 z y) =
      (Ioi y).indicator (finiteVirtualRow I B k) := by
    funext z
    by_cases hz : y < z <;> simp [leftIntegralKernel, hz]
  have hinter : Ioi y ∩ (I.carrier ∩ Iio B) = Ioo y B := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, virtualRow_mem_between hy hB h, h.2⟩⟩
  rw [finiteVirtualRow, hlink, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hinter]

/-- On the finite window the k-fold propagation of the virtual link is the
fully coincident polynomial of (9), with its node at the cutoff. -/
theorem finiteVirtualRow_eq_qPolynomial {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    (k : ℕ) {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    finiteVirtualRow I B k y = (qPolynomial (fun _ => B) 0 k).eval y := by
  induction k generalizing y with
  | zero => simp [finiteVirtualRow]
  | succ k ih =>
    let p := qPolynomial (fun _ => B) 0 k
    let q := qPolynomial (fun _ => B) 0 (k + 1)
    have hder (z : ℝ) : HasDerivAt (fun w => -q.eval w) (p.eval z) z := by
      simpa [q, p, Pi.neg_def] using (q.hasDerivAt z).neg
    rw [finiteVirtualRow_succ hB hy]
    calc
      _ = ∫ z in Ioo y B, p.eval z := by
        apply setIntegral_congr_fun measurableSet_Ioo
        exact fun z hz => ih (virtualRow_mem_between hy hB hz) hz.2.le
      _ = -q.eval B - -q.eval y := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hyB]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hder z)
          ((continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt).intervalIntegrable y B)
      _ = _ := by
        have hz : q.eval B = 0 := eval_qPolynomial_succ (fun _ => B) 0 k
        simp [hz, q]

theorem finiteVirtualRow_eq_pow {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    (k : ℕ) {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    finiteVirtualRow I B k y = (B - y) ^ k / (k.factorial : ℝ) := by
  rw [finiteVirtualRow_eq_qPolynomial hB k hy hyB]
  exact eval_qPolynomial_of_coincident _ _ _ B y (by simp)

/-- Change from fixed monomial rows to the virtual polynomials on the finite window. -/
def virtualRowChange (B : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (qPolynomial (fun _ => B) 0 i.val).coeff j.val

/-- Coefficients in the monomial basis, including the sign of each column. -/
theorem virtualRowChange_apply (B : ℝ) (n : ℕ) (i j : Fin n) :
    virtualRowChange B n i j = (i.val.choose j.val : ℝ) * (-1 : ℝ) ^ j.val *
      B ^ (i.val - j.val) / (i.val.factorial : ℝ) := by
  have hsub : C B - X = C (-1 : ℝ) * (X + C (-B)) := by simp; ring
  have hq := qPolynomial_of_coincident (fun _ => B) 0 i.val B (by simp)
  simp only [virtualRowChange, Matrix.of_apply, hq, hsub, mul_pow, ← C_pow, coeff_C_mul,
    coeff_X_add_C_pow]
  by_cases h : j.val ≤ i.val
  · have hs : (-1 : ℝ) ^ i.val * (-B) ^ (i.val - j.val) =
        (-1 : ℝ) ^ j.val * B ^ (i.val - j.val) := by
      rw [neg_eq_neg_one_mul B, mul_pow, ← mul_assoc, ← pow_add,
        show i.val + (i.val - j.val) = j.val + 2 * (i.val - j.val) by omega, pow_add, pow_mul]
      norm_num
    calc
      _ = (i.val.choose j.val : ℝ) * ((-1 : ℝ) ^ i.val * (-B) ^ (i.val - j.val)) /
          (i.val.factorial : ℝ) := by ring
      _ = _ := by rw [hs]; ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem virtualRowChange_lower (B : ℝ) (n : ℕ) : (virtualRowChange B n).IsLowerTriangular := by
  intro i j hij
  apply coeff_eq_zero_of_natDegree_lt
  simpa using (show i.val < j.val from hij)

theorem virtualRowChange_diag (B : ℝ) (n : ℕ) (i : Fin n) :
    virtualRowChange B n i i = (-1 : ℝ) ^ i.val / (i.val.factorial : ℝ) := by
  simpa [virtualRowChange, Polynomial.leadingCoeff] using
    leadingCoeff_qPolynomial (fun _ => B) 0 i.val

theorem det_virtualRowChange (B : ℝ) (n : ℕ) :
    (virtualRowChange B n).det = ∏ i : Fin n, (-1 : ℝ) ^ i.val / (i.val.factorial : ℝ) := by
  simp [Matrix.det_of_isLowerTriangular _ (virtualRowChange_lower B n), virtualRowChange_diag]

theorem isUnit_det_virtualRowChange (B : ℝ) (n : ℕ) : IsUnit (virtualRowChange B n).det := by
  rw [isUnit_iff_ne_zero, det_virtualRowChange]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

/-- The matrix action holds as a polynomial identity, including at points outside the window. -/
theorem virtualRowChange_mulVec (B : ℝ) (n : ℕ) (y : ℝ) :
    virtualRowChange B n *ᵥ (fun j => y ^ j.val) =
      fun i => (qPolynomial (fun _ => B) 0 i.val).eval y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, virtualRowChange, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => (qPolynomial (fun _ => B) 0 i.val).coeff j * y ^ j)]
  exact (Polynomial.eval_eq_sum_range' (by simp) y).symm

theorem finiteVirtualRow_eq_mulVec {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    (n : ℕ) {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    (fun i : Fin n => finiteVirtualRow I B i.val y) =
      virtualRowChange B n *ᵥ (fun j => y ^ j.val) := by
  rw [virtualRowChange_mulVec]
  exact funext fun i => finiteVirtualRow_eq_qPolynomial hB i.val hy hyB

/-- Inverse coefficients are Taylor derivatives at the cutoff with the
orientation sign. This formula includes the factorial normalization of the
virtual functions. -/
def virtualRowChangeInv (B : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (-1 : ℝ) ^ j.val *
    ((derivative^[j.val] ((X : Polynomial ℝ) ^ i.val)).eval B)

theorem virtualRowChangeInv_apply (B : ℝ) (n : ℕ) (i j : Fin n) :
    virtualRowChangeInv B n i j = (-1 : ℝ) ^ j.val *
      ((i.val.descFactorial j.val : ℝ) * B ^ (i.val - j.val)) := by
  simp [virtualRowChangeInv, iterate_derivative_X_pow_eq_C_mul]

theorem virtualRowChange_mul_changeInv (B : ℝ) (n : ℕ) :
    virtualRowChange B n * virtualRowChangeInv B n = 1 := by
  classical
  ext i j
  let p := qPolynomial (fun _ => B) 0 i.val
  have hp := p.as_sum_range_C_mul_X_pow' (n := n) (by simp [p])
  have heval := congrArg (fun a : Polynomial ℝ => (derivative^[j.val] a).eval B) hp
  simp only [iterate_derivative_sum, iterate_derivative_C_mul, eval_finsetSum,
    eval_mul, eval_C] at heval
  calc
    _ = (-1 : ℝ) ^ j.val * ∑ k ∈ Finset.range n,
        p.coeff k * (derivative^[j.val] ((X : Polynomial ℝ) ^ k)).eval B := by
      simp only [Matrix.mul_apply, virtualRowChange, virtualRowChangeInv, Matrix.of_apply,
        Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [p]
      ring
    _ = (-1 : ℝ) ^ j.val * (derivative^[j.val] p).eval B := by rw [heval]
    _ = _ := by
      have h := qPolynomial_interpolation (fun _ => B) 0 i.val j.val
      change (derivative^[j.val] p).eval B = _ at h
      rw [h]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, ← mul_pow]
        simp
      · simp [Fin.val_ne_of_ne (Ne.symm hij), Matrix.one_apply_ne hij]

theorem inv_virtualRowChange (B : ℝ) (n : ℕ) :
    (virtualRowChange B n)⁻¹ = virtualRowChangeInv B n := by
  calc
    _ = (virtualRowChange B n)⁻¹ * (virtualRowChange B n * virtualRowChangeInv B n) := by
      rw [virtualRowChange_mul_changeInv, Matrix.mul_one]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_det_virtualRowChange B n)

/-- The row Gram convention places the virtual family in the first index. -/
def virtualRowGram {n : ℕ} (μ : Measure ℝ) (f ψ : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ y, f i y * ψ j y ∂μ

/-- A constant matrix acting on the first family acts on its Gram by left multiplication. -/
theorem virtualRowGram_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure ℝ) (f ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j, Integrable (fun y => f i y * ψ j y) μ) :
    virtualRowGram μ (fun i y => (A *ᵥ fun k => f k y) i) ψ = A * virtualRowGram μ f ψ := by
  ext i j
  have h (y : ℝ) : (A *ᵥ fun k => f k y) i * ψ j y =
      ∑ k, A i k * (f k y * ψ j y) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  simp only [virtualRowGram, Matrix.of_apply, h, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ => (hInt k j).const_mul (A i k)]
  simp only [integral_const_mul]

/-- Row transformations act on the left of the Gram matrix. The scalar
integrability assumption concerns fixed monomial rows and the actual terminal tests. -/
theorem virtualRowGram_change (B : ℝ) {n : ℕ} (μ : Measure ℝ) (ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j : Fin n, Integrable (fun y => y ^ i.val * ψ j y) μ) :
    virtualRowGram μ (fun i y => (qPolynomial (fun _ => B) 0 i.val).eval y) ψ =
      virtualRowChange B n * virtualRowGram μ (fun i y => y ^ i.val) ψ := by
  simpa only [virtualRowChange_mulVec] using
    virtualRowGram_mulVec (virtualRowChange B n) μ (fun i y => y ^ i.val) ψ hInt

/-- The actual recursively convolved row has the fixed-monomial Gram
transformation on the finite integration window. -/
theorem finiteVirtualRowGram_change {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j : Fin n, IntegrableOn (fun y => y ^ i.val * ψ j y) (I.carrier ∩ Iio B) volume) :
    virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ =
      virtualRowChange B n *
        virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i y => y ^ i.val) ψ := by
  rw [← virtualRowGram_change B _ ψ hInt]
  ext i j
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (I.measurableSet_carrier.inter measurableSet_Iio)]
    with y hy
  rw [finiteVirtualRow_eq_qPolynomial hB _ hy.1 hy.2.le]

/-- The dual row obtained with the inverse Gram is invariant under the
cutoff-dependent change to fixed monomial coordinates. -/
theorem finiteVirtualRow_inverseGram_mulVec {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j : Fin n, IntegrableOn (fun y => y ^ i.val * ψ j y) (I.carrier ∩ Iio B) volume)
    {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ
        (fun i => finiteVirtualRow I B i.val y) =
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i y => y ^ i.val) ψ)⁻¹ *ᵥ
        (fun i => y ^ i.val) := by
  rw [finiteVirtualRowGram_change hB ψ hInt, finiteVirtualRow_eq_mulVec hB n hy hyB,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_det_virtualRowChange B n)]

/-- The polynomial continuations of the first n finite virtual rows span
exactly the polynomials of degree less than n. -/
theorem span_virtualRow_eq_degreeLT (B : ℝ) (n : ℕ) :
    Submodule.span ℝ (Set.range fun i : Fin n => qPolynomial (fun _ => B) 0 i.val) =
      Polynomial.degreeLT ℝ n := by
  let S : Polynomial.Sequence ℝ := ⟨qPolynomial (fun _ => B) 0, degree_qPolynomial _ _⟩
  have hr : (Set.range fun i : Fin n => qPolynomial (fun _ => B) 0 i.val) = S '' Iio n := by
    ext p
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨k, hk, hp⟩ => ⟨⟨k, hk⟩, hp⟩⟩
  rw [hr]
  exact S.span_degreeLT fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))

/-- The zero-order dual is a nonzero level-dependent constant as in (55).
The finite-window Gram need not have this normalization. -/
theorem reflectedPhiReal_zero (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ) (t y : ℝ) :
    reflectedPhiReal C₀ N n x t 0 y =
      (-1 : ℝ) ^ ((n : ℤ) - N) * Real.exp (-reflectedLevelExponent C₀ N n t) := by
  have hflow (D : Coefficients) (s : ℂ) : polynomialFlow D s 1 = 1 := by
    have hdeg : (polynomialFlow D s 1).natDegree = 0 := by simp
    have hc := polynomialFlow_coeff_of_natDegree_le D s 0 1 (by simp)
    rw [eq_C_of_natDegree_eq_zero hdeg, hc]
    simp [polynomialDegreeEigenvalue]
  simp [reflectedPhiReal_eq_normalized_flow, realPolynomialFlow, hflow]

/-- The precise nonzero factor taking the full-line dual's first row to the virtual link. -/
theorem virtualRow_eq_bridge_mul_reflectedPhiReal_zero (I : Interval) (B : ℝ)
    (C₀ : Coefficients) (N n : ℕ) (hn : n ≤ N) (x : ℕ → ℝ) (t y : ℝ) :
    finiteVirtualRow I B 0 y =
      reflectedBridgeFactor C₀ N N n t * reflectedPhiReal C₀ N n x t 0 y := by
  rw [finiteVirtualRow, reflectedPhiReal_zero, reflectedBridgeFactor_terminal C₀ N n hn t,
    mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← Real.exp_add]
  simp

/-- Clipping the entire physical state interval at B. -/
def Interval.clipAbove (I : Interval) (B : ℝ) : Interval :=
  ⟨I.lower, min I.upper (B : EReal)⟩

theorem Interval.clipAbove_carrier (I : Interval) (B : ℝ) :
    (I.clipAbove B).carrier = I.carrier ∩ Iio B := by
  ext y
  simp [Interval.carrier, Interval.clipAbove, and_assoc]

/-- Every positive-order physical convolution has support strictly below
its evaluation point, so the finite upper cutoff does not affect it there. -/
theorem leftIntegral_clipAbove (I : Interval) (B : ℝ) (m : ℕ) (f : ℝ → ℝ)
    {y : ℝ} (hyB : y ≤ B) : leftIntegral (I.clipAbove B) m f y = leftIntegral I m f y := by
  by_cases hm : m = 0
  · simp [hm, leftIntegral]
  simp only [leftIntegral, hm, ite_false, Interval.clipAbove_carrier]
  rw [Set.inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z < B
  · simp [hz]
  · have hzy : ¬ z < y := fun h => hz (h.trans_le hyB)
    simp [leftIntegralKernel, hz, hzy]

/-- The actual convolved physical rows of (58), including cross-level columns,
are independent of the finite upper cutoff at every point below it. -/
theorem reflectedPsi58_clipAbove {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (n k : ℕ) (B : ℝ)
    {y : ℝ} (hyB : y ≤ B) :
    leftIntegral (I.clipAbove B) (N - n)
      (fun z => iteratedDeriv (N - k) (fun u : ℝ => levelDensity p N t u z) (particle x k)) y =
      reflectedPsi58 p x t n k y :=
  leftIntegral_clipAbove I B _ _ hyB

/-- The fixed monomial Gram entries converge under full-domain scalar moment integrability. -/
theorem tendsto_monomialRowGram_clipAbove (I : Interval) {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j : Fin n, IntegrableOn (fun y => y ^ i.val * ψ j y) I.carrier volume) :
    Tendsto (fun B : ℝ => virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
        (fun i y => y ^ i.val) ψ) atTop
      (𝓝 (virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ)) := by
  have hUnion : (⋃ B : ℝ, I.carrier ∩ Iio B) = I.carrier := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_Iio]
    exact ⟨fun ⟨_, hy, _⟩ => hy, fun hy => ⟨y + 1, hy, by linarith⟩⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := fun y => y ^ i.val * ψ j y)
    (s := fun B : ℝ => I.carrier ∩ Iio B) (fun B => I.measurableSet_carrier.inter measurableSet_Iio)
    (fun _ _ h => inter_subset_inter_right _ (Iio_subset_Iio h)) (by rw [hUnion]; exact hInt i j)
  simpa only [hUnion, virtualRowGram, Matrix.of_apply] using h

/-- The general cutoff Gram inverse gives a companion row limit when the
fixed-basis Gram is nonsingular. Validity of this inverse is eventual. -/
theorem tendsto_inverseGram_finiteVirtualRow {I : Interval} (hTop : I.upper = ⊤)
    {n : ℕ} (ψ : Fin n → ℝ → ℝ)
    (hInt : ∀ i j : Fin n, IntegrableOn (fun y => y ^ i.val * ψ j y) I.carrier volume)
    (hG : IsUnit (virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ).det)
    {y : ℝ} (hy : y ∈ I.carrier) :
    (∀ᶠ B : ℝ in atTop, IsUnit (virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
        (fun i => finiteVirtualRow I B i.val) ψ).det) ∧
    Tendsto (fun B : ℝ =>
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ
        (fun i => finiteVirtualRow I B i.val y)) atTop
      (𝓝 ((virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ)⁻¹ *ᵥ
        (fun i => y ^ i.val))) := by
  let G (μ : Measure ℝ) := virtualRowGram μ (fun i : Fin n => fun y => y ^ i.val) ψ
  let μ (B : ℝ) := volume.restrict (I.carrier ∩ Iio B)
  let ν := volume.restrict I.carrier
  have hB (B : ℝ) : (B : EReal) ≤ I.upper := by simp [hTop]
  have hcut (B : ℝ) (i j : Fin n) : IntegrableOn (fun u => u ^ i.val * ψ j u)
      (I.carrier ∩ Iio B) volume := (hInt i j).mono_set inter_subset_left
  have hlim : Tendsto (fun B => G (μ B)) atTop (𝓝 (G ν)) :=
    tendsto_monomialRowGram_clipAbove I ψ hInt
  have hG0 : (G ν).det ≠ 0 := hG.ne_zero
  constructor
  · have hd : Tendsto (fun B => (G (μ B)).det) atTop (𝓝 (G ν).det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp hlim
    filter_upwards [hd.eventually_ne hG0] with B h
    rw [finiteVirtualRowGram_change (hB B) ψ (hcut B), Matrix.det_mul]
    exact (isUnit_det_virtualRowChange B n).mul (isUnit_iff_ne_zero.mpr h)
  · have hInv : ContinuousAt Inv.inv (G ν) := continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG0)
    have hvec : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ (fun i => y ^ i.val)) := by
      fun_prop
    apply (hvec.continuousAt.tendsto.comp (hInv.tendsto.comp hlim)).congr'
    filter_upwards [eventually_ge_atTop y] with B hyB
    exact (finiteVirtualRow_inverseGram_mulVec (hB B) ψ (hcut B) hy hyB).symm

/-- Fixed monomial coordinates of the explicit full-domain dual functions (63). -/
def reflectedPhiCoefficients (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((reflectedPhi C₀ N n x t i.val).coeff j.val).re

theorem reflectedPhi_natDegree_le (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    (reflectedPhi C₀ N n x t i).natDegree ≤ i := by
  unfold reflectedPhi
  exact (natDegree_smul_le _ _).trans (by
    rw [polynomialFlow_natDegree]
    exact natDegree_map_le.trans (natDegree_qPolynomial _ _ _).le)

theorem reflectedPhiCoefficients_mulVec (C₀ : Coefficients) (N n : ℕ) (x : ℕ → ℝ) (t y : ℝ) :
    reflectedPhiCoefficients C₀ N n x t *ᵥ (fun j => y ^ j.val) =
      fun i => reflectedPhiReal C₀ N n x t i.val y := by
  funext i
  let p := reflectedPhi C₀ N n x t i.val
  have h := congrArg Complex.re (Polynomial.eval_eq_sum_range' (p := p)
    ((reflectedPhi_natDegree_le _ _ _ _ _ _).trans_lt i.isLt) (y : ℂ))
  rw [Complex.re_sum] at h
  simp only [Matrix.mulVec, dotProduct, reflectedPhiCoefficients, Matrix.of_apply, reflectedPhiReal]
  rw [Fin.sum_univ_eq_sum_range (fun j => (p.coeff j).re * y ^ j)]
  simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using h.symm

/-- Fixed monomial moments of every physical row (61) follow by testing the
derivative exchange against monomials. -/
theorem reflectedPsi_monomial_integrable {I : Interval} (C₀ : Coefficients)
    (N n : ℕ) (hnN : n ≤ N) (p : ScalarTransitions I (C₀.atLevel N n))
    (hExchange : PolynomialDensityDerivativeExchange I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) (d i : ℕ) (hi : i < n) :
    IntegrableOn (fun y => y ^ d * reflectedPsi C₀ N n p x t i y) I.carrier volume := by
  have h := (hExchange ((X : Polynomial ℂ) ^ d) t ht i (x (n - i))
    (hNodes _ (by omega) (by omega))).1.re
  have hInt : IntegrableOn (fun y : ℝ =>
      iteratedDeriv i (fun u : ℝ => p.density t u y) (x (n - i)) * y ^ d) I.carrier volume := by
    simpa only [eval_pow, eval_X, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using! h
  simpa only [reflectedPsi, mul_assoc, mul_comm, mul_left_comm] using!
    hInt.const_mul ((-1 : ℝ) ^ ((N : ℤ) - n) * Real.exp (reflectedLevelExponent C₀ N n t))

/-- Proposition 4.14 identifies the inverse of the full-domain monomial Gram
with the actual coefficient matrix of (63), in the row convention used above. -/
theorem inv_monomialRowGram_reflectedPsi {I : Interval} (C₀ : Coefficients)
    (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) (p : ScalarTransitions I (C₀.atLevel N n))
    (hDensity : PolynomialDensityAgreement I (C₀.atLevel N n) p)
    (hExchange : PolynomialDensityDerivativeExchange I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) :
    let ψ := fun i : Fin n => reflectedPsi C₀ N n p x t i.val
    let G := virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ
    IsUnit G.det ∧ G⁻¹ = reflectedPhiCoefficients C₀ N n x t := by
  dsimp only
  let ψ := fun i : Fin n => reflectedPsi C₀ N n p x t i.val
  have hInt (i j : Fin n) : IntegrableOn (fun y => y ^ i.val * ψ j y) I.carrier volume :=
    reflectedPsi_monomial_integrable C₀ N n hnN p hExchange x hNodes t ht i j j.isLt
  have h : reflectedPhiCoefficients C₀ N n x t *
      virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ = 1 := by
    rw [← virtualRowGram_mulVec _ _ _ _ hInt]
    ext i j
    simp only [reflectedPhiCoefficients_mulVec, virtualRowGram, Matrix.of_apply, ψ]
    have hp := (reflectedBiorthogonality C₀ N n hn hnN p hDensity hExchange x hNodes t ht
      j i j.isLt i.isLt).2
    simpa [Matrix.one_apply, Fin.ext_iff, eq_comm, mul_comm] using hp
  exact ⟨Matrix.isUnit_det_of_left_inverse h, Matrix.inv_eq_left_inv h⟩

/-- At every interior evaluation point the localized inverse Gram rows
converge to the source dual (63). -/
theorem tendsto_inverseGram_reflectedPhi {I : Interval} (hTop : I.upper = ⊤)
    (C₀ : Coefficients) (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N)
    (p : ScalarTransitions I (C₀.atLevel N n))
    (hDensity : PolynomialDensityAgreement I (C₀.atLevel N n) p)
    (hExchange : PolynomialDensityDerivativeExchange I (C₀.atLevel N n) p)
    (x : ℕ → ℝ) (hNodes : ∀ k, 1 ≤ k → k ≤ N → x k ∈ I.carrier)
    (t : ℝ) (ht : 0 < t) {y : ℝ} (hy : y ∈ I.carrier) :
    let ψ := fun i : Fin n => reflectedPsi C₀ N n p x t i.val
    Tendsto (fun B : ℝ =>
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ
        (fun i => finiteVirtualRow I B i.val y)) atTop
      (𝓝 (fun i : Fin n => reflectedPhiReal C₀ N n x t i.val y)) := by
  dsimp only
  let ψ := fun i : Fin n => reflectedPsi C₀ N n p x t i.val
  have hInt (i j : Fin n) : IntegrableOn (fun u => u ^ i.val * ψ j u) I.carrier volume :=
    reflectedPsi_monomial_integrable C₀ N n hnN p hExchange x hNodes t ht i j j.isLt
  obtain ⟨hG, hInv⟩ := inv_monomialRowGram_reflectedPsi C₀ N n hn hnN p
    hDensity hExchange x hNodes t ht
  have h := (tendsto_inverseGram_finiteVirtualRow hTop ψ hInt hG hy).2
  simpa only [ψ, hInv, reflectedPhiCoefficients_mulVec] using h

/-- At a level q steps below the top, only the top sources of degree at least
q have been born. The degree d at the top becomes d−q at this level. -/
def embeddedFiniteVirtualRow (I : Interval) (B : ℝ) (N q : ℕ) (y : ℝ) : Fin N → ℝ :=
  fun i => if q ≤ i.val then finiteVirtualRow I B (i.val - q) y else 0

/-- The corresponding fixed-coordinate vector is the signed q-th derivative
of the monomial vector. -/
def signedMonomialDerivative (N q : ℕ) (y : ℝ) : Fin N → ℝ :=
  fun i => (-1 : ℝ) ^ q * (derivative^[q] ((X : Polynomial ℝ) ^ i.val)).eval y

private theorem signedDerivative_coincident (B y : ℝ) (q d : ℕ) :
    (-1 : ℝ) ^ q * (derivative^[q] (qPolynomial (fun _ => B) 0 d)).eval y =
      if q ≤ d then (qPolynomial (fun _ => B) 0 (d - q)).eval y else 0 := by
  induction q generalizing d with
  | zero => simp
  | succ q ih =>
    cases d with
    | zero => simp [iterate_derivative_one (Nat.succ_pos q)]
    | succ d =>
      rw [Function.iterate_succ_apply, derivative_qPolynomial_succ,
        iterate_derivative_neg_real, eval_neg, pow_succ]
      simpa using ih d

theorem embeddedFiniteVirtualRow_eq_mulVec {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    (N q : ℕ) {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    embeddedFiniteVirtualRow I B N q y = virtualRowChange B N *ᵥ signedMonomialDerivative N q y := by
  funext i
  let p := qPolynomial (fun _ => B) 0 i.val
  have heval := congrArg (fun a : Polynomial ℝ => (derivative^[q] a).eval y)
    (p.as_sum_range_C_mul_X_pow' (n := N) (by simp [p]))
  simp only [iterate_derivative_sum, iterate_derivative_C_mul, eval_finsetSum, eval_mul, eval_C] at heval
  calc
    _ = (-1 : ℝ) ^ q * (derivative^[q] p).eval y := by
      rw [signedDerivative_coincident, embeddedFiniteVirtualRow]
      split_ifs <;> simp [finiteVirtualRow_eq_qPolynomial hB _ hy hyB]
    _ = _ := by
      rw [heval, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, virtualRowChange, Matrix.of_apply, signedMonomialDerivative]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- Top-Gram cancellation at an arbitrary lower level. The matrix remains
N×N; sources not yet born give zero components of the embedded vector. -/
theorem embeddedFiniteVirtualRow_inverseGram {I : Interval} {B : ℝ} (hB : (B : EReal) ≤ I.upper)
    {N : ℕ} (ψ : Fin N → ℝ → ℝ)
    (hInt : ∀ i j : Fin N, IntegrableOn (fun y => y ^ i.val * ψ j y) (I.carrier ∩ Iio B) volume)
    (q : ℕ) {y : ℝ} (hy : y ∈ I.carrier) (hyB : y ≤ B) :
    (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ
        embeddedFiniteVirtualRow I B N q y =
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i y => y ^ i.val) ψ)⁻¹ *ᵥ
        signedMonomialDerivative N q y := by
  rw [finiteVirtualRowGram_change hB ψ hInt, embeddedFiniteVirtualRow_eq_mulVec hB N q hy hyB,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_det_virtualRowChange B N)]


/-- Differentiation of the Pearson generator raises the drift by the derivative of the quadratic coefficient. -/
theorem derivative_polynomialGenerator_atLevel (C₀ : Coefficients) (N k : ℕ) (p : Polynomial ℂ) :
    derivative (polynomialGenerator (C₀.atLevel N (k + 1)) p) =
      polynomialGenerator (C₀.atLevel N k) (derivative p) + (C₀.c N k : ℂ) • derivative p := by
  simp only [polynomialGenerator, Coefficients.atLevel, Coefficients.c,
    derivative_mul, derivative_C, derivative_X, derivative_pow_succ, smul_eq_C_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one,
    map_add, map_sub, map_mul, map_one, zero_mul, add_zero, zero_add, mul_one, pow_one]
  simp only [derivative_one, map_ofNat, mul_zero, add_zero]
  ring

private abbrev CoordEnd (d : ℕ) := (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)

private def polyDerivativeEnd (d : ℕ) : CoordEnd d :=
  LinearMap.toContinuousLinearMap
    ((polynomialCoordinates d).comp (derivative.comp (polynomialReconstruction d)))

private theorem polyDerivativeEnd_coordinates (d : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ d) :
    polyDerivativeEnd d (polynomialCoordinates d p) = polynomialCoordinates d (derivative p) := by
  change polynomialCoordinates d (derivative (polynomialReconstruction d (polynomialCoordinates d p))) = _
  rw [polynomialReconstruction_coordinates d p hp]

private theorem polyDerivativeEnd_intertwines (C₀ : Coefficients) (N k d : ℕ) :
    SemiconjBy (polyDerivativeEnd d) (polynomialGeneratorEndomorphism (C₀.atLevel N (k + 1)) d)
      (polynomialGeneratorEndomorphism (C₀.atLevel N k) d + (C₀.c N k : ℂ) • 1) := by
  let D := polyDerivativeEnd d
  let A := polynomialGeneratorEndomorphism (C₀.atLevel N (k + 1)) d
  let B := polynomialGeneratorEndomorphism (C₀.atLevel N k) d
  let c : ℂ := C₀.c N k
  have hpol (p : Polynomial ℂ) (hp : p.natDegree ≤ d) :
      D (A (polynomialCoordinates d p)) = (B + c • 1) (D (polynomialCoordinates d p)) := by
    have hD : (derivative p).natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
    have hG := (polynomialGenerator_natDegree_le (C₀.atLevel N (k + 1)) p).trans hp
    simp only [A, B, D, polynomialGeneratorEndomorphism_coordinates _ _ _ hp,
      polyDerivativeEnd_coordinates _ _ hG, polyDerivativeEnd_coordinates _ _ hp,
      add_apply, smul_apply, one_apply_eq_self,
      polynomialGeneratorEndomorphism_coordinates _ _ _ hD, derivative_polynomialGenerator_atLevel,
      map_add, map_smul, c]
  change D * A = (B + c • 1) * D
  ext v i
  simpa [mul_apply_eq_comp] using congrFun
    (hpol (polynomialReconstruction d v) (polynomialReconstruction_natDegree_le d v)) i

private theorem exp_scalar_add (d : ℕ) (s c : ℂ) (B : CoordEnd d) :
    NormedSpace.exp (s • (B + c • 1)) =
      (Complex.exp (s * c) • (1 : CoordEnd d)) * NormedSpace.exp (s • B) := by
  let : NormedAlgebra ℚ (CoordEnd d) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : Commute ((s * c) • (1 : CoordEnd d)) (s • B) := by
    change _ = _
    ext v i
    simp [mul_apply_eq_comp, mul_left_comm]
  rw [smul_add, smul_smul, add_comm (s • B) _, NormedSpace.exp_add_of_commute h]
  congr 1
  simpa only [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := CoordEnd d) (s * c)).symm

/-- Exact intertwining for polynomial flows at adjacent levels and arbitrary complex time. -/
theorem derivative_polynomialFlow_atLevel (C₀ : Coefficients) (N k : ℕ) (s : ℂ)
    (p : Polynomial ℂ) :
    derivative (polynomialFlow (C₀.atLevel N (k + 1)) s p) =
      Complex.exp (s * (C₀.c N k : ℂ)) • polynomialFlow (C₀.atLevel N k) s (derivative p) := by
  let d := p.natDegree
  let P := polynomialCoordinates d
  let c : ℂ := C₀.c N k
  have hder : (derivative p).natDegree ≤ d := (natDegree_derivative_le p).trans (by dsimp [d]; omega)
  have hleft : (derivative (polynomialFlow (C₀.atLevel N (k + 1)) s p)).natDegree ≤ d :=
    (natDegree_derivative_le _).trans (by simp [d])
  have hright : (Complex.exp (s * c) • polynomialFlow (C₀.atLevel N k) s (derivative p)).natDegree ≤ d :=
    (natDegree_smul_le _ _).trans (by simpa using hder)
  let : NormedAlgebra ℚ (CoordEnd d) := NormedAlgebra.restrictScalars ℚ ℂ _
  let A := polynomialGeneratorEndomorphism (C₀.atLevel N (k + 1)) d
  let B := polynomialGeneratorEndomorphism (C₀.atLevel N k) d
  let D := polyDerivativeEnd d
  have hScaled : SemiconjBy D (s • A) (s • (B + c • 1)) := by
    change _ = _
    ext v i
    have h := congrArg (fun F : CoordEnd d => F v) (polyDerivativeEnd_intertwines C₀ N k d).eq
    have hv : D (A v) = (B + c • 1) (D v) := h
    simp only [mul_apply_eq_comp, smul_apply, map_smul, hv]
  have he := hScaled.exp_right.eq
  have hco : P (derivative (polynomialFlow (C₀.atLevel N (k + 1)) s p)) =
      P (Complex.exp (s * c) • polynomialFlow (C₀.atLevel N k) s (derivative p)) := by
    calc
      _ = D (P (polynomialFlow (C₀.atLevel N (k + 1)) s p)) :=
        (polyDerivativeEnd_coordinates _ _ (by simp [d])).symm
      _ = D ((NormedSpace.exp (s • A)) (P p)) := by
        rw [polynomialFlow_coordinates_eq_exp _ s d p le_rfl]
      _ = (NormedSpace.exp (s • (B + c • 1))) (D (P p)) := congrArg (fun F : CoordEnd d => F (P p)) he
      _ = Complex.exp (s * c) • ((NormedSpace.exp (s • B)) (D (P p))) := by
        rw [exp_scalar_add]; rfl
      _ = Complex.exp (s * c) • (NormedSpace.exp (s • B)) (P (derivative p)) := by
        rw [polyDerivativeEnd_coordinates d p le_rfl]
      _ = Complex.exp (s * c) • P (polynomialFlow (C₀.atLevel N k) s (derivative p)) := by
        rw [polynomialFlow_coordinates_eq_exp _ s d _ hder]
      _ = _ := (map_smul _ _ _).symm
  exact (polynomialReconstruction_coordinates d _ hleft).symm.trans
    ((congrArg (polynomialReconstruction d) hco).trans (polynomialReconstruction_coordinates d _ hright))

private theorem polynomialFlow_neg_poly (D : Coefficients) (t : ℂ) (p : Polynomial ℂ) :
    polynomialFlow D t (-p) = -polynomialFlow D t p := by
  rw [polynomialFlow_eq_exp D t p.natDegree (-p) (by simp), polynomialFlow_eq_exp D t p.natDegree p le_rfl]
  simp

private theorem reflectedLevelExponent_succ_add (C₀ : Coefficients) (N n : ℕ) (hn : n < N)
    (t : ℝ) :
    reflectedLevelExponent C₀ N (n + 1) t + t * C₀.c N n = reflectedLevelExponent C₀ N n t := by
  have h := Finset.sum_Ico_consecutive (C₀.c N) (Nat.le_succ n) (show n + 1 ≤ N by omega)
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h
  simpa [reflectedLevelExponent, ← mul_add, add_comm] using congrArg (t * ·) h

/-- Lowering one level differentiates the dual polynomial with a minus sign.
The shift in the drift produces exactly the exponential factor in (63). -/
theorem derivative_reflectedPhi_succ (C₀ : Coefficients) (N n : ℕ) (hn : n < N)
    (x : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    derivative (reflectedPhi C₀ N (n + 1) x t (j + 1)) = -reflectedPhi C₀ N n x t j := by
  have hs : ((j + 1 : ℕ) : ℤ) + (n + 1 : ℕ) - N = ((j : ℤ) + n - N) + 2 := by omega
  have he : -(reflectedLevelExponent C₀ N (n + 1) t : ℂ) + -↑t * (C₀.c N n : ℂ) =
      -(reflectedLevelExponent C₀ N n t : ℂ) := by
    exact_mod_cast (show -(reflectedLevelExponent C₀ N (n + 1) t) + -t * C₀.c N n =
      -(reflectedLevelExponent C₀ N n t) by linarith [reflectedLevelExponent_succ_add C₀ N n hn t])
  have hh : (-1 : ℂ) ^ (((j + 1 : ℕ) : ℤ) + (n + 1 : ℕ) - N) = (-1 : ℂ) ^ ((j : ℤ) + n - N) := by
    rw [hs, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
  simp only [reflectedPhi, derivative_smul, derivative_polynomialFlow_atLevel, derivative_map,
    derivative_qPolynomial_succ, Nat.add_sub_cancel, Polynomial.map_neg, polynomialFlow_neg_poly,
    smul_neg, smul_smul, hh, mul_assoc, ← Complex.exp_add, he]

/-- A top-degree index below the level displacement gives zero; otherwise the
signed derivative is exactly the source dual polynomial at the lower level. -/
theorem signedDerivative_reflectedPhi (C₀ : Coefficients) (N n q : ℕ) (hnq : n + q ≤ N)
    (x : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    (-1 : ℂ) ^ q • (derivative^[q] (reflectedPhi C₀ N (n + q) x t j)) =
      if q ≤ j then reflectedPhi C₀ N n x t (j - q) else 0 := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    cases j with
    | zero =>
      have hdeg := reflectedPhi_natDegree_le C₀ N (n + (q + 1)) x t 0
      rw [Function.iterate_succ_apply, derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hdeg)]
      simp
    | succ j =>
      rw [Function.iterate_succ_apply, show n + (q + 1) = (n + q) + 1 by omega,
        derivative_reflectedPhi_succ C₀ N (n + q) (by omega)]
      simp only [← neg_one_smul ℂ (reflectedPhi _ _ _ _ _ _), iterate_derivative_smul,
        smul_smul, pow_succ, mul_neg, mul_one, neg_neg, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]
      exact ih (by omega) j

/-- On signed monomial derivatives, the coefficient matrix evaluates the
signed derivative of the corresponding polynomial in (63). -/
theorem reflectedPhiCoefficients_mulVec_signedDerivative (C₀ : Coefficients)
    (N n q : ℕ) (x : ℕ → ℝ) (t y : ℝ) :
    reflectedPhiCoefficients C₀ N n x t *ᵥ signedMonomialDerivative n q y =
      fun i => (((-1 : ℂ) ^ q • (derivative^[q] (reflectedPhi C₀ N n x t i.val))).eval (y : ℂ)).re := by
  funext i
  let p := reflectedPhi C₀ N n x t i.val
  have hp := p.as_sum_range_C_mul_X_pow' (n := n) ((reflectedPhi_natDegree_le _ _ _ _ _ _).trans_lt i.isLt)
  have he := congrArg (fun a : Polynomial ℂ => ((derivative^[q] a).eval (y : ℂ)).re) hp
  simp only [iterate_derivative_sum, iterate_derivative_C_mul, eval_finsetSum, eval_mul,
    eval_C, Complex.re_sum] at he
  have hj (j : ℕ) :
      (derivative^[q] ((X : Polynomial ℂ) ^ j)).eval (y : ℂ) =
        (((derivative^[q] ((X : Polynomial ℝ) ^ j)).eval y : ℝ) : ℂ) := by
    simp [iterate_derivative_X_pow_eq_C_mul]
  simp only [hj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he
  change _ = (((-1 : ℂ) ^ q • (derivative^[q] p)).eval (y : ℂ)).re
  simp only [eval_smul, smul_eq_mul, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, reflectedPhiCoefficients, Matrix.of_apply, signedMonomialDerivative]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- General top-Gram convergence of the extended vector for q steps below
the top. This concerns the inverse of the full N×N Gram along the cutoff. -/
theorem tendsto_embeddedFiniteVirtualRow_inverseGram {I : Interval} (hTop : I.upper = ⊤)
    {N : ℕ} (ψ : Fin N → ℝ → ℝ)
    (hInt : ∀ i j : Fin N, IntegrableOn (fun y => y ^ i.val * ψ j y) I.carrier volume)
    (hG : IsUnit (virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ).det)
    (q : ℕ) {y : ℝ} (hy : y ∈ I.carrier) :
    Tendsto (fun B : ℝ =>
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ
        embeddedFiniteVirtualRow I B N q y) atTop
      (𝓝 ((virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ)⁻¹ *ᵥ
        signedMonomialDerivative N q y)) := by
  let G := virtualRowGram (volume.restrict I.carrier) (fun i : Fin N => fun z => z ^ i.val) ψ
  have hInv : ContinuousAt Inv.inv G := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG.ne_zero)
  have hv : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M *ᵥ signedMonomialDerivative N q y) := by
    fun_prop
  have hLim := tendsto_monomialRowGram_clipAbove I ψ hInt
  apply (hv.continuousAt.tendsto.comp (hInv.tendsto.comp hLim)).congr'
  filter_upwards [eventually_ge_atTop y] with B hyB
  exact (embeddedFiniteVirtualRow_inverseGram (by simp [hTop]) ψ
    (fun i j => (hInt i j).mono_set inter_subset_left) q hy hyB).symm



/-- The coefficient matrix at the top projects to lower levels by the signed
derivative. Rows attached after the destination level disappear. -/
theorem top_reflectedPhiCoefficients_mulVec_lower (C₀ : Coefficients) (N n : ℕ) (hnN : n ≤ N)
    (x : ℕ → ℝ) (t y : ℝ) :
    reflectedPhiCoefficients C₀ N N x t *ᵥ signedMonomialDerivative N (N - n) y =
      fun i => if N - n ≤ i.val then reflectedPhiReal C₀ N n x t (i.val - (N - n)) y else 0 := by
  rw [reflectedPhiCoefficients_mulVec_signedDerivative]
  funext i
  have h := signedDerivative_reflectedPhi C₀ N n (N - n) (by omega) x t i.val
  rw [Nat.add_sub_of_le hnN] at h
  rw [h]
  split_ifs <;> simp [reflectedPhiReal]

/-- A chain of k+1 ordinary physical links on the cutoff domain. -/
def finitePhysicalLink (I : Interval) (B : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, u, v => leftIntegralKernel 1 u v
  | k + 1, u, v => ∫ z in I.carrier ∩ Iio B, leftIntegralKernel 1 u z * finitePhysicalLink I B k z v

theorem finitePhysicalLink_eq_kernel (I : Interval) (B : ℝ) (k : ℕ) {u v : ℝ}
    (hu : u ∈ I.carrier ∩ Iio B) (hv : v ∈ I.carrier ∩ Iio B) :
    finitePhysicalLink I B k u v = leftIntegralKernel (k + 1) u v := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    let J := I.clipAbove B
    have hj : J.carrier = I.carrier ∩ Iio B := I.clipAbove_carrier B
    rw [finitePhysicalLink]
    calc
      _ = ∫ z in J.carrier, leftPrimitiveTriangle (k + 1) u v z := by
        rw [hj]
        apply setIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Iio)
        intro z hz
        dsimp only
        rw [ih hz]
        by_cases hzu : z < u <;> simp [leftPrimitiveTriangle, leftIntegralKernel, hzu]
      _ = _ := integral_leftPrimitiveTriangle J k u v (hj ▸ hu) (hj ▸ hv)

/-- Successive physical links from a fixed evaluation point to a terminal function. -/
def finitePhysicalTerminal (I : Interval) (B : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, y => f y
  | k + 1, y => ∫ z in I.carrier ∩ Iio B, leftIntegralKernel 1 y z * finitePhysicalTerminal I B f k z

theorem finitePhysicalTerminal_eq_leftIntegral (I : Interval) (B : ℝ) (f : ℝ → ℝ)
    (hf : PolynomialWeightIntegrable I f) (k : ℕ) {y : ℝ} (hy : y ∈ I.carrier ∩ Iio B) :
    finitePhysicalTerminal I B f k y = leftIntegral I k f y := by
  induction k generalizing y with
  | zero => simp [finitePhysicalTerminal, leftIntegral]
  | succ k ih =>
    rw [finitePhysicalTerminal]
    calc
      _ = leftIntegral (I.clipAbove B) 1 (leftIntegral I k f) y := by
        simp only [leftIntegral, Nat.one_ne_zero, ite_false, Interval.clipAbove_carrier]
        apply setIntegral_congr_fun (I.measurableSet_carrier.inter measurableSet_Iio)
        intro z hz
        exact congrArg _ (ih hz)
      _ = leftIntegral I 1 (leftIntegral I k f) y := leftIntegral_clipAbove I B _ _ hy.2.le
      _ = _ := by
        cases k with
        | zero => simp [leftIntegral]
        | succ j => exact (hf.leftIntegral_succ_comp j y hy.1).symm

/-- Index the top physical terminal functions by degree, reversing their
source-column order. The same reversal is used in the physical rows and Gram. -/
def reflectedTerminalByDegree {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ → ℝ :=
  reflectedPsi58 p x t N (N - i.val)

theorem physicalTerminal_reflectedPsi58 {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ) (i : Fin N)
    (hi : PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (B : ℝ) (m : ℕ) {u : ℝ} (hu : u ∈ I.carrier ∩ Iio B) :
    finitePhysicalTerminal I B (reflectedTerminalByDegree p x t i) (N - m) u =
      reflectedPsi58 p x t m (N - i.val) u := by
  rw [finitePhysicalTerminal_eq_leftIntegral I B _ hi _ hu]
  simp [reflectedTerminalByDegree, reflectedPsi58, leftIntegral]

private theorem reflectedTerminalByDegree_succ {I : Interval} {C₀ : Coefficients} (M : ℕ)
    (p : LevelTransitions I C₀ (M + 1)) (x : Fin (M + 1) → ℝ) (t : ℝ) (i : Fin (M + 1)) :
    reflectedTerminalByDegree p x t i =
      reflectedPsi C₀ (M + 1) (M + 1) (p (Fin.last M)) (particle x) t i.val := by
  have hd : levelDensity p (M + 1) = (p (Fin.last M)).density := by simp [levelDensity, Fin.last]
  funext y
  simp [reflectedTerminalByDegree, reflectedPsi58, leftIntegral, reflectedPsi, reflectedLevelExponent,
    hd, Nat.sub_sub_self i.isLt.le]

/-- The extended finite-window Gram expression for the growing array, with all
ordinary and virtual convolutions taken over the cutoff state interval. -/
def finiteReflectedGramKernel {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t B : ℝ)
    (u v : Fin N × ℝ) : ℝ :=
  let ψ := reflectedTerminalByDegree p x t
  let G := virtualRowGram (volume.restrict (I.carrier ∩ Iio B)) (fun i => finiteVirtualRow I B i.val) ψ
  let dual := G⁻¹ *ᵥ embeddedFiniteVirtualRow I B N (N - (v.1.val + 1)) v.2
  (if u.1 < v.1 then -finitePhysicalLink I B (v.1.val - u.1.val - 1) u.2 v.2 else 0) +
    ∑ i : Fin N, finitePhysicalTerminal I B (ψ i) (N - (u.1.val + 1)) u.2 * dual i

private theorem sum_reversed_masked_sources (N n : ℕ) (hn : n ≤ N) (P F : ℕ → ℝ) :
    (∑ i : Fin N, P (N - i.val) * (if N - n ≤ i.val then F (i.val - (N - n)) else 0)) =
      ∑ k ∈ Finset.Icc 1 n, P k * F (n - k) := by
  classical
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, if k ≤ n then P k * F (n - k) else 0 := by
      apply Finset.sum_bij (fun i _ => N - i.val)
      · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i _ j _ h
        apply Fin.ext
        change N - i.val = N - j.val at h
        omega
      · intro k hk
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        exact ⟨⟨N - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        by_cases h : N - n ≤ i.val
        · simp [h, show N - i.val ≤ n by omega, show i.val - (N - n) = n - (N - i.val) by omega]
        · simp [h, show ¬ N - i.val ≤ n by omega]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega

/-- Below the cutoff all physical convolutions agree with the source formulas (54), (58);
the cutoff dependence is now confined to the top Gram and the virtual vector. -/
theorem finiteReflectedGramKernel_eq_physical {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t B : ℝ)
    (hMom : ∀ i, PolynomialWeightIntegrable I (reflectedTerminalByDegree p x t i))
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier ∩ Iio B) (hv : v.2 ∈ I.carrier ∩ Iio B) :
    finiteReflectedGramKernel p x t B u v =
      let G := virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
        (fun i => finiteVirtualRow I B i.val) (reflectedTerminalByDegree p x t)
      freeKernel u.1 v.1 u.2 v.2 + ∑ i : Fin N,
        reflectedPsi58 p x t (u.1.val + 1) (N - i.val) u.2 *
          (G⁻¹ *ᵥ embeddedFiniteVirtualRow I B N (N - (v.1.val + 1)) v.2) i := by
  dsimp only [finiteReflectedGramKernel, freeKernel]
  congr 1
  · split_ifs with h
    · rw [finitePhysicalLink_eq_kernel I B _ hu hv, show v.1.val - u.1.val - 1 + 1 = v.1.val - u.1.val by
        change u.1.val < v.1.val at h; omega]
    · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [physicalTerminal_reflectedPsi58 p x t i (hMom i) B _ hu]

/-- The top physical rows supply all moments, and their fixed-coordinate Gram
has the explicit inverse (63). This includes the empty rank. -/
theorem reflectedTerminalByDegree_gramData {I : Interval}
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) :
    let ψ := reflectedTerminalByDegree p x t
    let G := virtualRowGram (volume.restrict I.carrier) (fun i y => y ^ i.val) ψ
    (∀ i, PolynomialWeightIntegrable I (ψ i)) ∧ IsUnit G.det ∧
      G⁻¹ = reflectedPhiCoefficients C₀ N N (particle x) t := by
  cases N with
  | zero => exact ⟨fun i => Fin.elim0 i, by simp, Subsingleton.elim _ _⟩
  | succ M =>
    let N := M + 1
    let last := Fin.last M
    have hNode (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) : (particle x) k ∈ I.carrier := by
      unfold particle
      rw [dite_eq_left (And.intro (by omega : 0 < k) (show k ≤ M + 1 from hkN))]
      exact hx _
    let ψ := reflectedTerminalByDegree p x t
    have hψ : ψ = fun i : Fin N => reflectedPsi C₀ N N (p last) (particle x) t i.val :=
      funext (reflectedTerminalByDegree_succ M p x t)
    have hMom (i : Fin N) : PolynomialWeightIntegrable I (ψ i) := by
      intro d
      rw [hψ]
      exact reflectedPsi_monomial_integrable C₀ N N le_rfl (p last) (hExchange last rfl)
        (particle x) hNode t ht d i.val i.isLt
    let G := virtualRowGram (volume.restrict I.carrier) (fun i : Fin N => fun z => z ^ i.val) ψ
    refine ⟨hMom, ?_⟩
    change IsUnit G.det ∧ G⁻¹ = reflectedPhiCoefficients C₀ N N (particle x) t

    dsimp only [G]
    rw [hψ]
    exact inv_monomialRowGram_reflectedPsi C₀ N N (by omega) le_rfl (p last)
        (hDensity last rfl) (hExchange last rfl) (particle x) hNode t ht

/-- The full top-Gram expression on growing finite-upper windows converges
pointwise to the implicit kernel (57), with the original signs, levels, and
physical terminal functions. Only top-level polynomial density agreement and
derivative exchange are used here. -/
theorem finiteReflectedGramKernel_tendsto {I : Interval} (hTop : I.upper = ⊤)
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier) (hv : v.2 ∈ I.carrier) :
    Tendsto (fun B : ℝ => finiteReflectedGramKernel p x t B u v) atTop
      (𝓝 (reflectedBiorthogonalKernel p x t u v)) := by
  let n := v.1.val + 1
  have hnN : n ≤ N := v.1.isLt
  let ψ := reflectedTerminalByDegree p x t
  let G := virtualRowGram (volume.restrict I.carrier) (fun i : Fin N => fun z => z ^ i.val) ψ
  obtain ⟨hMom, hG, hInv⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  change G⁻¹ = reflectedPhiCoefficients C₀ N N (particle x) t at hInv
  let P := fun k => reflectedPsi58 p x t (u.1.val + 1) k u.2
  let F := fun d => reflectedPhiReal C₀ N n (particle x) t d v.2
  let V := fun B : ℝ => (virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
    (fun i => finiteVirtualRow I B i.val) ψ)⁻¹ *ᵥ embeddedFiniteVirtualRow I B N (N - n) v.2
  have hV : Tendsto V atTop (𝓝 fun i : Fin N => if N - n ≤ i.val then F (i.val - (N - n)) else 0) := by
    have h := tendsto_embeddedFiniteVirtualRow_inverseGram hTop ψ (fun i j => hMom j i.val) hG (N - n) hv
    change Tendsto V atTop (𝓝 (G⁻¹ *ᵥ signedMonomialDerivative N (N - n) v.2)) at h
    simpa only [hInv, top_reflectedPhiCoefficients_mulVec_lower C₀ N n hnN] using h
  have hSum := tendsto_finsetSum Finset.univ fun (i : Fin N) _ =>
    (tendsto_const_nhds (x := P (N - i.val))).mul (tendsto_pi_nhds.mp hV i)
  rw [sum_reversed_masked_sources N n hnN P F] at hSum
  apply ((tendsto_const_nhds (x := freeKernel u.1 v.1 u.2 v.2)).add hSum).congr'
  filter_upwards [eventually_gt_atTop u.2, eventually_gt_atTop v.2] with B huB hvB
  exact (finiteReflectedGramKernel_eq_physical p x t B hMom u v ⟨hu, huB⟩ ⟨hv, hvB⟩).symm


/-- At a finite upper endpoint the full upper window gives the source kernel
exactly, including cross-level entries. -/
theorem finiteReflectedGramKernel_eq_at_upper {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier) (hv : v.2 ∈ I.carrier) :
    finiteReflectedGramKernel p x t B u v = reflectedBiorthogonalKernel p x t u v := by
  let n := v.1.val + 1
  have hnN : n ≤ N := v.1.isLt
  have hlt {z : ℝ} (hz : z ∈ I.carrier) : z < B := EReal.coe_lt_coe_iff.mp (hUpper ▸ hz.2)
  have hwindow : I.carrier ∩ Iio B = I.carrier := inter_eq_left.mpr fun _ hz => hlt hz
  let ψ := reflectedTerminalByDegree p x t
  obtain ⟨hMom, hG, hInv⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  have hDual := embeddedFiniteVirtualRow_inverseGram (B := B) (hUpper ▸ le_rfl) ψ
    (fun i j => (hMom j i.val).mono_set inter_subset_left) (N - n) hv (hlt hv).le
  rw [hwindow, hInv, top_reflectedPhiCoefficients_mulVec_lower C₀ N n hnN] at hDual
  rw [finiteReflectedGramKernel_eq_physical p x t B hMom u v ⟨hu, hlt hu⟩ ⟨hv, hlt hv⟩]
  dsimp only
  rw [hwindow]
  change _ + ∑ i, _ * ((_⁻¹ *ᵥ embeddedFiniteVirtualRow I B N (N - n) v.2) i) = _
  rw [hDual]
  exact congrArg (freeKernel u.1 v.1 u.2 v.2 + ·) (sum_reversed_masked_sources N n hnN
    (fun k => reflectedPsi58 p x t (u.1.val + 1) k u.2) (fun j => reflectedPhiReal C₀ N n (particle x) t j v.2))

/-- Every finite correlation minor has the pointwise cutoff limit in (57). -/
theorem finiteReflectedGramKernel_minor_tendsto {I : Interval} (hTop : I.upper = ⊤)
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    {m : ℕ} (z : Fin m → Fin N × ℝ) (hz : ∀ i, (z i).2 ∈ I.carrier) :
    Tendsto (fun B : ℝ => (Matrix.of fun i j => finiteReflectedGramKernel p x t B (z i) (z j)).det)
      atTop (𝓝 (Matrix.of fun i j => reflectedBiorthogonalKernel p x t (z i) (z j)).det) := by
  apply continuous_id.matrix_det.continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    finiteReflectedGramKernel_tendsto hTop p hDensity hExchange x hx t ht _ _ (hz i) (hz j)


private theorem signedMonomialDerivative_zero (N : ℕ) (i : Fin N) :
    signedMonomialDerivative N i.val 0 =
      Pi.single i ((-1 : ℝ) ^ i.val * (i.val.factorial : ℝ)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [signedMonomialDerivative, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]
  · rw [Pi.single_eq_of_ne h]
    by_cases hji : j.val < i.val
    · simp [signedMonomialDerivative, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_of_lt hji]
    · have hz : j.val - i.val ≠ 0 := by
        have hij := Fin.val_ne_of_ne h
        omega
      simp [signedMonomialDerivative, iterate_derivative_X_pow_eq_C_mul, hz]

private theorem top_reflectedPhiCoefficients_diag (B : ℝ) (C₀ : Coefficients)
    (N : ℕ) (x : ℕ → ℝ) (t : ℝ) (i : Fin N) :
    reflectedPhiCoefficients C₀ N N x t i i =
      virtualRowChange B N i i * reflectedTransitionRowFactor C₀ N (N - i.val) t := by
  have h := congrFun (top_reflectedPhiCoefficients_mulVec_lower C₀ N (N - i.val)
    (Nat.sub_le _ _) x t 0) i
  have hi : N - (N - i.val) = i.val := Nat.sub_sub_self i.isLt.le
  simp only [hi, le_refl, ite_true, Nat.sub_self, signedMonomialDerivative_zero, Matrix.mulVec_single,
    reflectedPhiReal_zero] at h
  change reflectedPhiCoefficients C₀ N N x t i i * ((-1 : ℝ) ^ i.val * i.val.factorial) = _ at h
  have hs : (((N - i.val : ℕ) : ℤ) - N) = -(i.val : ℤ) := by omega
  have hφ : (-1 : ℝ) ^ (((N - i.val : ℕ) : ℤ) - N) * Real.exp (-reflectedLevelExponent C₀ N (N - i.val) t) =
      reflectedTransitionRowFactor C₀ N (N - i.val) t := by
    rw [reflectedTransitionRowFactor, hi, hs, zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  rw [hφ] at h
  have hs2 : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by rw [← mul_pow]; simp
  have hT : virtualRowChange B N i i * ((-1 : ℝ) ^ i.val * i.val.factorial) = 1 := by
    rw [virtualRowChange_diag]
    have hf : (i.val.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simpa only [pow_two] using hs2
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i.val (by norm_num : (-1 : ℝ) ≠ 0)) (by positivity : (i.val.factorial : ℝ) ≠ 0))
  rw [h]
  calc
    _ = (virtualRowChange B N i i * ((-1 : ℝ) ^ i.val * i.val.factorial)) *
        reflectedTransitionRowFactor C₀ N (N - i.val) t := by rw [hT, one_mul]
    _ = _ := by ring

/-- The determinant of the fixed-coordinate dual matrix reproduces the signed
normalizing factor in (45), after the same degree reindexing of both top families. -/
theorem det_top_reflectedPhiCoefficients (B : ℝ) (C₀ : Coefficients)
    (N : ℕ) (x : ℕ → ℝ) (t : ℝ) :
    (reflectedPhiCoefficients C₀ N N x t).det =
      (virtualRowChange B N).det * reflectedArrayPrefactor C₀ N t := by
  have htri : (reflectedPhiCoefficients C₀ N N x t).IsLowerTriangular := by
    intro i j hij
    have hd := (reflectedPhi_natDegree_le C₀ N N x t i.val).trans_lt
      (show i.val < j.val from hij)
    simp [reflectedPhiCoefficients, coeff_eq_zero_of_natDegree_lt hd]
  have hprod : (∏ i : Fin N, reflectedTransitionRowFactor C₀ N (N - i.val) t) =
      ∏ i : Fin N, reflectedTransitionRowFactor C₀ N (i.val + 1) t := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    congr 1
    change N - i.val = i.rev.val + 1
    rw [Fin.val_rev]
    omega
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp_rw [top_reflectedPhiCoefficients_diag B C₀ N x t]
  rw [Finset.prod_mul_distrib, hprod, ← Matrix.det_of_isLowerTriangular _ (virtualRowChange_lower B N),
    prod_reflectedTransitionRowFactor, reflectedArrayPrefactor, neg_mul]

private theorem normalized_fixedGram_det (B : ℝ) (C₀ : Coefficients) (N : ℕ)
    (x : ℕ → ℝ) (t : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsUnit G.det)
    (hInv : G⁻¹ = reflectedPhiCoefficients C₀ N N x t) :
    reflectedArrayPrefactor C₀ N t * ((virtualRowChange B N).det * G.det) = 1 := by
  have h := G.det_nonsing_inv_mul_det hG
  rw [hInv, det_top_reflectedPhiCoefficients B] at h
  linarith only [h]

/-- The actual signed top-Gram determinant, including its normalization in (45),
tends to one. The cutoff-dependent determinant of the virtual row transformation
is independent of B. -/
theorem normalized_finiteVirtualRowGram_det_tendsto {I : Interval} (hTop : I.upper = ⊤)
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun B : ℝ => reflectedArrayPrefactor C₀ N t *
      (virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
        (fun i => finiteVirtualRow I B i.val) (reflectedTerminalByDegree p x t)).det) atTop (𝓝 1) := by
  let ψ := reflectedTerminalByDegree p x t
  let G := virtualRowGram (volume.restrict I.carrier) (fun i : Fin N => fun z => z ^ i.val) ψ
  let Z := reflectedArrayPrefactor C₀ N t
  let F := (virtualRowChange 0 N).det
  obtain ⟨hMom, hG, hInv⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  change G⁻¹ = reflectedPhiCoefficients C₀ N N (particle x) t at hInv
  have hC : Z * (F * G.det) = 1 := normalized_fixedGram_det 0 C₀ N (particle x) t G hG hInv
  have hGr := tendsto_monomialRowGram_clipAbove I ψ (fun i j => hMom j i.val)
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp hGr
  rw [← hC]
  apply (tendsto_const_nhds (x := Z)).mul ((tendsto_const_nhds (x := F)).mul hd) |>.congr'
  filter_upwards with B
  rw [finiteVirtualRowGram_change (by simp [hTop]) ψ (fun i j => (hMom j i.val).mono_set inter_subset_left), Matrix.det_mul]
  simp only [F, Z, det_virtualRowChange]
  rfl

/-- At a finite upper endpoint the signed top-Gram normalizer already equals one. -/
theorem normalized_finiteVirtualRowGram_det_at_upper {I : Interval} {B : ℝ} (hUpper : I.upper = (B : EReal))
    {C₀ : Coefficients} {N : ℕ} (p : LevelTransitions I C₀ N)
    (hDensity : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityAgreement I (C₀.atLevel N (i.val + 1)) (p i))
    (hExchange : ∀ i : Fin N, i.val + 1 = N →
      PolynomialDensityDerivativeExchange I (C₀.atLevel N (i.val + 1)) (p i))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I.carrier) (t : ℝ) (ht : 0 < t) :
    reflectedArrayPrefactor C₀ N t * (virtualRowGram (volume.restrict (I.carrier ∩ Iio B))
      (fun i => finiteVirtualRow I B i.val) (reflectedTerminalByDegree p x t)).det = 1 := by
  obtain ⟨hMom, hG, hInv⟩ := reflectedTerminalByDegree_gramData p hDensity hExchange x hx t ht
  have hwindow : I.carrier ∩ Iio B = I.carrier :=
    inter_eq_left.mpr fun _ hz => EReal.coe_lt_coe_iff.mp (hUpper ▸ hz.2)
  rw [finiteVirtualRowGram_change (hUpper ▸ le_rfl) _ (fun i j => (hMom j i.val).mono_set inter_subset_left),
    Matrix.det_mul, hwindow]
  exact normalized_fixedGram_det B C₀ N (particle x) t _ hG hInv

end
end ExactSolIPS
