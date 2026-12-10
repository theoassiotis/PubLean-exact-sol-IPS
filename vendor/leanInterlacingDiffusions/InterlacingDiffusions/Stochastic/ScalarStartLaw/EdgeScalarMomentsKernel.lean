module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMomentsLifetime
import Mathlib.Tactic

/-! Actual polynomial terminal moments of the supplied lifetime kernel, with
locally uniform start/time bounds under explicit quadratic/linear growth. -/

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
  {A B₀ : ℝ} (hA : 0≤A) (hB₀ : 0≤B₀)
  (ha : ∀z∈I,a z≤A*(1+z^2)) (hb : ∀z∈I,|b z|≤B₀*(1+|z|))

include hA hB₀ ha hb

theorem LifetimeScalarKernelFamily.integrable_kernel_evenMoment (m : ℕ) (x : I) (t : ℝ≥0) :
    Integrable (edgeEvenMomentTest m) (F.kernel R (x,t)) := by
  exact (F.interior x).integrable_killedLaw_lyapunov R _ (contDiff_edgeEvenMomentTest m)
    (edgeEvenMomentTest_nonneg m) _ (edgeEvenMomentCoeff_nonneg hA hB₀ m)
    (fun z hz => generator_edgeEvenMomentTest_le hA hB₀ (ha z hz) (hb z hz) m) t

theorem LifetimeScalarKernelFamily.kernel_evenMoment_bound (m : ℕ) (x : I) (t : ℝ≥0) :
    (∫z,edgeEvenMomentTest m z ∂F.kernel R (x,t)) ≤
      edgeEvenMomentTest m x.val * Real.exp (edgeEvenMomentCoeff A B₀ m*t) := by
  exact (F.interior x).integral_killedLaw_lyapunov_bound R _ (contDiff_edgeEvenMomentTest m)
    (edgeEvenMomentTest_nonneg m) _ (edgeEvenMomentCoeff_nonneg hA hB₀ m)
    (fun z hz => generator_edgeEvenMomentTest_le hA hB₀ (ha z hz) (hb z hz) m) t

/-- Every actual absolute polynomial moment is finite, including degree zero. -/
theorem LifetimeScalarKernelFamily.integrable_kernel_abs_pow (k : ℕ) (x : I) (t : ℝ≥0) :
    Integrable (fun z => |z|^k) (F.kernel R (x,t)) := by
  apply (F.integrable_kernel_evenMoment R hA hB₀ ha hb k x t).mono'
    (by fun_prop : Continuous (fun z : ℝ => |z|^k)).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_pow_le_edgeEvenMomentTest k k (by omega) z

theorem LifetimeScalarKernelFamily.kernel_abs_pow_bound (k : ℕ) (x : I) (t : ℝ≥0) :
    (∫z,|z|^k ∂F.kernel R (x,t)) ≤
      edgeEvenMomentTest k x.val * Real.exp (edgeEvenMomentCoeff A B₀ k*t) := by
  apply (integral_mono (F.integrable_kernel_abs_pow R hA hB₀ ha hb k x t)
    (F.integrable_kernel_evenMoment R hA hB₀ ha hb k x t)
    (fun z => abs_pow_le_edgeEvenMomentTest k k (by omega) z)).trans
  exact F.kernel_evenMoment_bound R hA hB₀ ha hb k x t

/-- The terminal moment bound is uniform for bounded starting points and
bounded deterministic times, without any assumption of conservativity. -/
theorem LifetimeScalarKernelFamily.kernel_abs_pow_uniform_bound
    (k : ℕ) (M : ℝ) (hM : 0≤M) (T : ℝ≥0)
    (x : I) (hx : |x.val|≤M) (t : ℝ≥0) (ht : t≤T) :
    (∫z,|z|^k ∂F.kernel R (x,t)) ≤
      (1+M^(2*(k+1))) * Real.exp (edgeEvenMomentCoeff A B₀ k*T) := by
  have hp : x.val^(2*(k+1)) ≤ M^(2*(k+1)) := by
    calc
      _ = |x.val|^(2*(k+1)) := by
        rw [← abs_pow,abs_of_nonneg ((even_two_mul (k+1)).pow_nonneg x.val)]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hx _
  have he : Real.exp (edgeEvenMomentCoeff A B₀ k*t) ≤
      Real.exp (edgeEvenMomentCoeff A B₀ k*T) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (edgeEvenMomentCoeff_nonneg hA hB₀ k)
  exact (F.kernel_abs_pow_bound R hA hB₀ ha hb k x t).trans
    (mul_le_mul (by dsimp only [edgeEvenMomentTest]; linarith only [hp])
      he (Real.exp_pos _).le (by positivity))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
