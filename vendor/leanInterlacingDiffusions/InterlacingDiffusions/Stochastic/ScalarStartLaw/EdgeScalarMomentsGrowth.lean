module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsPolynomial
import Mathlib.Tactic

/-! The growth hypotheses of the actual moment estimates follow from literal
quadratic diffusion and affine drift coefficients, with no extra assumption. -/

@[expose] public section
noncomputable section
open Set
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

lemma abs_le_one_add_sq (z : ℝ) : |z|≤1+z^2 := by
  nlinarith [sq_nonneg (|z|-1),sq_abs z,abs_nonneg z]

theorem quadratic_edge_diffusion_growth (a₂ a₁ a₀ z : ℝ) :
    a₂*z^2+a₁*z+a₀ ≤ (|a₂|+|a₁|+|a₀|)*(1+z^2) := by
  calc
    _ ≤ |a₂*z^2|+|a₁*z|+|a₀| := add_le_add
      (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
    _ = |a₂| *z^2+|a₁| *|z|+|a₀| := by rw [abs_mul,abs_sq,abs_mul]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (show z^2≤1+z^2 by linarith) (abs_nonneg a₂)
      have h2 := mul_le_mul_of_nonneg_left (abs_le_one_add_sq z) (abs_nonneg a₁)
      have h3 := mul_le_mul_of_nonneg_left (show (1:ℝ)≤1+z^2 by nlinarith [sq_nonneg z]) (abs_nonneg a₀)
      nlinarith only [h1,h2,h3]

theorem affine_edge_drift_growth (b₁ b₀ z : ℝ) :
    |b₁*z+b₀| ≤ (|b₁|+|b₀|)*(1+|z|) := by
  calc
    _ ≤ |b₁*z|+|b₀| := abs_add_le _ _
    _ = |b₁| *|z|+|b₀| := by rw [abs_mul]
    _ ≤ _ := by nlinarith [abs_nonneg b₁,mul_nonneg (abs_nonneg b₀) (abs_nonneg z)]

/-- The moment-growth assumptions are consequences of actual polynomial
coefficient identities on the source interval, not additional source data. -/
theorem exists_edge_growth_of_quadratic_affine {a b : ℝ → ℝ} {I : Set ℝ}
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀z∈I,a z=a₂*z^2+a₁*z+a₀)
    (hb : ∀z∈I,b z=b₁*z+b₀) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
      (∀z∈I,a z≤A*(1+z^2)) ∧ (∀z∈I,|b z|≤B*(1+|z|)) := by
  refine ⟨|a₂|+|a₁|+|a₀|,|b₁|+|b₀|,by positivity,by positivity,?_,?_⟩
  · intro z hz
    rw [ha z hz]
    exact quadratic_edge_diffusion_growth _ _ _ _
  · intro z hz
    rw [hb z hz]
    exact affine_edge_drift_growth _ _ _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
