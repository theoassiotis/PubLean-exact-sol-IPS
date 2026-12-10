module

public import InfiniteDyson.FiniteComplexBrownianDeterminant

/-! Andréief over an actual arbitrary scalar measure, with complex entries.
Atoms are allowed. Pairwise L¹ products supply all determinant integrability. -/

@[expose] public section

open MeasureTheory Finset Matrix
open scoped BigOperators

namespace InfiniteDyson
noncomputable section

private theorem complex_andreief_expansion {E : Type*} {n : ℕ}
    (f g : Fin n → E → ℂ) (y : Fin n → E) :
    (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det := by
  rw [Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [mul_assoc, ← Matrix.det_mul_row]
  rfl

private theorem complex_andreief_term_integrable {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Measure E) [SigmaFinite μ] (f g : Fin n → E → ℂ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) μ) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun y : Fin n → E =>
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det)
      (Measure.pi (fun _ : Fin n => μ)) :=
  integrable_complex_det_columns_pi _ _ (fun i j => hfg (σ j) i)

/-- Complex Andréief integrability, with arbitrary scalar atoms permitted. -/
theorem integrable_complex_andreief {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Measure E) [SigmaFinite μ] (f g : Fin n → E → ℂ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) μ) :
    Integrable (fun y : Fin n → E =>
      (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det)
      (Measure.pi (fun _ : Fin n => μ)) := by
  simp_rw [complex_andreief_expansion]
  exact integrable_finsetSum _ (fun σ hσ =>
    (complex_andreief_term_integrable μ f g hfg σ).const_mul _)

private theorem complex_andreief_term_integral {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Measure E) [SigmaFinite μ] (f g : Fin n → E → ℂ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) μ) (σ : Equiv.Perm (Fin n)) :
    (∫ y : Fin n → E,
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det
        ∂Measure.pi (fun _ : Fin n => μ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (Matrix.of (fun i j => ∫ y, f i y * g j y ∂μ)).det := by
  rw [integral_complex_det_columns_pi _ _ (fun i j => hfg (σ j) i)]
  rw [← Matrix.det_transpose]
  exact Matrix.det_permute σ (Matrix.of (fun i j => ∫ y, f i y * g j y ∂μ))

/-- Exact complex Andréief on the full finite product, including atomic
scalar measures and dimension zero. There is precisely one factorial. -/
theorem integral_complex_andreief {E : Type*} [MeasurableSpace E]
    {n : ℕ} (μ : Measure E) [SigmaFinite μ] (f g : Fin n → E → ℂ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) μ) :
    (∫ y : Fin n → E,
      (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det
        ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℂ) * (Matrix.of (fun i j => ∫ y, f i y * g j y ∂μ)).det := by
  simp_rw [complex_andreief_expansion]
  rw [integral_finsetSum _ (fun σ hσ =>
    (complex_andreief_term_integrable μ f g hfg σ).const_mul _)]
  simp_rw [integral_const_mul, complex_andreief_term_integral μ f g hfg]
  have hsign (σ : Equiv.Perm (Fin n)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    norm_cast
    simp
  simp_rw [← mul_assoc, hsign, one_mul]
  simp [Fintype.card_perm]

end
end InfiniteDyson
