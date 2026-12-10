module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsGrowth
import Mathlib.Tactic

/-! Source-facing polynomial moment consequences for the actual lifetime
kernel. Literal quadratic/affine identities discharge the growth hypotheses. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Every polynomial is genuinely integrable under the actual killed scalar
kernel when the coefficients are quadratic/affine on the source interval. -/
theorem LifetimeScalarKernelFamily.integrable_kernel_polynomial_of_quadratic_affine
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀z∈I,a z=a₂*z^2+a₁*z+a₀) (hb : ∀z∈I,b z=b₁*z+b₀)
    (p : Polynomial ℝ) (x : I) (t : ℝ≥0) :
    Integrable (fun z => p.eval z) (F.kernel R (x,t)) := by
  obtain ⟨A,B₀,hA,hB₀,haG,hbG⟩ := exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ b₁ b₀ ha hb
  have hp (k : ℕ) : Integrable (fun z : ℝ => z^k) (F.kernel R (x,t)) := by
    apply (F.integrable_kernel_abs_pow R hA hB₀ haG hbG k x t).mono'
      (by fun_prop : Continuous (fun z : ℝ => z^k)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by rw [norm_pow,Real.norm_eq_abs]
  simp_rw [Polynomial.eval_eq_sum,Polynomial.sum]
  exact integrable_finsetSum _ fun k _ => (hp k).const_mul (p.coeff k)

/-- Actual absolute moments are uniformly bounded for bounded starts and
times. The only growth data used are the literal source coefficient identities. -/
theorem LifetimeScalarKernelFamily.exists_uniform_kernel_abs_pow_bound_of_quadratic_affine
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀z∈I,a z=a₂*z^2+a₁*z+a₀) (hb : ∀z∈I,b z=b₁*z+b₀)
    (k : ℕ) (M : ℝ) (hM : 0≤M) (T : ℝ≥0) :
    ∃ C : ℝ,0≤C ∧ ∀x : I,|x.val|≤M → ∀t≤T,
      Integrable (fun z => |z|^k) (F.kernel R (x,t)) ∧
      (∫z,|z|^k ∂F.kernel R (x,t))≤C := by
  obtain ⟨A,B₀,hA,hB₀,haG,hbG⟩ := exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ b₁ b₀ ha hb
  refine ⟨(1+M^(2*(k+1)))*Real.exp (edgeEvenMomentCoeff A B₀ k*T),by positivity,?_⟩
  intro x hx t ht
  exact ⟨F.integrable_kernel_abs_pow R hA hB₀ haG hbG k x t,
    F.kernel_abs_pow_uniform_bound R hA hB₀ haG hbG k M hM T x hx t ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
