module

public import InterlacingDiffusions.Analysis.BlockCollisionRowBound
public import Mathlib.MeasureTheory.Integral.Pi

/-! Product terminal integration bounds a determinant even when entries
in an upper column have no uniform pointwise density bound. The positive
column envelopes need only have bounded one-dimensional integrals. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open InterlacingDiffusions.Analysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dividing a matrix column by its positive coordinate envelope. -/
def divideColumns (M : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M i j / v j

private theorem det_eq_prod_mul_divideColumns (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : ∀ j, v j ≠ 0) :
    M.det = (∏ j, v j) * (divideColumns M v).det := by
  have hM : M.transpose = Matrix.of (fun i j => v i * (divideColumns M v).transpose i j) := by
    ext i j
    change M j i = v i * (M j i / v i)
    field_simp [hv i]
  rw [← Matrix.det_transpose M,hM,Matrix.det_mul_column,Matrix.det_transpose]

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_divideColumns_le_one (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : ∀ j, 1 ≤ v j) (hM : ∀ i j, |M i j| ≤ v j) (i j : ι) :
    |divideColumns M v i j| ≤ 1 := by
  have hp : 0 < v j := zero_lt_one.trans_le (hv j)
  change |M i j / v j| ≤ 1
  rw [abs_div,abs_of_pos hp,div_le_one hp]
  exact hM i j

/-- The normalized determinant is uniformly bounded, including when the
column weights are unbounded functions of the terminal coordinate. -/
theorem abs_det_divideColumns_le (M : Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : ∀ j, 1 ≤ v j) (hM : ∀ i j, |M i j| ≤ v j) :
    |(divideColumns M v).det| ≤ determinantEnvelope (Fintype.card ι) 1 :=
  abs_det_le_determinantEnvelope (divideColumns M v) zero_le_one (abs_divideColumns_le_one M v hv hM)

/-- An absolutely small row remains small after column normalization. -/
theorem abs_det_divideColumns_le_of_small_row (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι)
    (hv : ∀ j, 1 ≤ v j) (hM : ∀ k j, |M k j| ≤ v j) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ j, |M i j| ≤ δ) :
    |(divideColumns M v).det| ≤ δ * determinantEnvelope (Fintype.card ι) 1 := by
  apply abs_det_le_of_small_row (divideColumns M v) i le_rfl hδ
    (fun k _ j => abs_divideColumns_le_one M v hv hM k j)
  intro j
  have hp : 0 < v j := zero_lt_one.trans_le (hv j)
  change |M i j / v j| ≤ δ
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (hs j).trans (le_mul_of_one_le_right hδ.le (hv j))

/-- An absolutely small difference of rows also remains small after
column normalization. -/
theorem abs_det_divideColumns_le_of_close_rows (M : Matrix ι ι ℝ) (v : ι → ℝ)
    {i k : ι} (hik : i ≠ k) (hv : ∀ j, 1 ≤ v j) (hM : ∀ l j, |M l j| ≤ v j)
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ j, |M i j-M k j| ≤ δ) :
    |(divideColumns M v).det| ≤ δ * determinantEnvelope (Fintype.card ι) 1 := by
  apply abs_det_le_of_close_rows (divideColumns M v) hik le_rfl hδ (abs_divideColumns_le_one M v hv hM)
  intro j
  have hp : 0 < v j := zero_lt_one.trans_le (hv j)
  change |M i j/v j-M k j/v j| ≤ δ
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (hs j).trans (le_mul_of_one_le_right hδ.le (hv j))

/-- A bounded terminal weight preserves determinant bounds under a measure
dominated by the product of the coordinate measures. Each column envelope
enters only through its one-dimensional integral. -/
theorem norm_integral_weighted_det_le_of_column_envelopes
    (ν : ι → Measure ℝ) [∀ j, SigmaFinite (ν j)] (μ : Measure (ι → ℝ))
    (hμ : μ ≤ Measure.pi ν) (v : ι → ℝ → ℝ) (hv : ∀ j z, 1 ≤ v j z)
    (hvi : ∀ j, Integrable (v j) (ν j)) {R : ℝ}
    (hvR : ∀ j, (∫ z, v j z ∂ν j) ≤ R)
    (M : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) {F D : ℝ}
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hf : ∀ᵐ z ∂μ, |f z| ≤ F)
    (hM : ∀ᵐ z ∂μ, |(divideColumns (M z) (fun j => v j (z j))).det| ≤ D) :
    ‖∫ z, f z * (M z).det ∂μ‖ ≤ F * D * R ^ Fintype.card ι := by
  let p (z : ι → ℝ) := ∏ j, v j (z j)
  have hpn (z : ι → ℝ) : 0 ≤ p z := Finset.prod_nonneg fun j _ => zero_le_one.trans (hv j (z j))
  have hpi : Integrable p (Measure.pi ν) := Integrable.fintype_prod hvi
  have hb : Integrable (fun z => (F*D)*p z) (Measure.pi ν) := hpi.const_mul _
  have hP (j : ι) : 0 ≤ ∫ z, v j z ∂ν j := integral_nonneg (fun z => zero_le_one.trans (hv j z))
  calc
    _ ≤ ∫ z, (F*D)*p z ∂μ := by
      apply norm_integral_le_of_norm_le (hb.mono_measure hμ)
      filter_upwards [hf,hM] with z hz hm
      have he := det_eq_prod_mul_divideColumns (M z) (fun j => v j (z j))
        (fun j => (zero_lt_one.trans_le (hv j (z j))).ne')
      change (M z).det = p z * (divideColumns (M z) (fun j => v j (z j))).det at he
      rw [Real.norm_eq_abs,he,abs_mul,abs_mul,abs_of_nonneg (hpn z),mul_comm (p z),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hz hm (abs_nonneg _) hF) (hpn z)
    _ ≤ ∫ z, (F*D)*p z ∂(Measure.pi ν) :=
      integral_mono_measure hμ (Eventually.of_forall fun z => mul_nonneg (mul_nonneg hF hD) (hpn z)) hb
    _ = (F*D) * ∏ j, ∫ z, v j z ∂ν j := by
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_eq_prod (μ := ν) v
    _ ≤ F*D*R ^ Fintype.card ι := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hF hD)
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_le_prod₀ (fun j _ => hP j) (fun j _ => hvR j) :
          (∏ j, ∫ z, v j z ∂ν j) ≤ ∏ _ : ι, R)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
