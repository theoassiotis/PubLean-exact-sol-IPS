module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarMoments
import Mathlib.Tactic

/-! A literal polynomial Lyapunov function for quadratic diffusion and linear
drift growth. The numerical generator bound is independent of localization. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

def edgeEvenMomentTest (m : ℕ) (z : ℝ) : ℝ := 1+z^(2*(m+1))

lemma edgeEvenMomentTest_nonneg (m : ℕ) (z : ℝ) : 0 ≤ edgeEvenMomentTest m z := by
  unfold edgeEvenMomentTest
  exact add_nonneg zero_le_one ((even_two_mul (m+1)).pow_nonneg z)

lemma contDiff_edgeEvenMomentTest (m : ℕ) : ContDiff ℝ 2 (edgeEvenMomentTest m) := by
  unfold edgeEvenMomentTest
  fun_prop

lemma deriv_edgeEvenMomentTest (m : ℕ) :
    deriv (edgeEvenMomentTest m) = fun z : ℝ => ((2*(m+1):ℕ):ℝ)*z^(2*m+1) := by
  have he : edgeEvenMomentTest m = fun z => 1+ScalarStoppedMoments.displacement 0 (m+1) z := by
    ext z
    simp [edgeEvenMomentTest,ScalarStoppedMoments.displacement]
  rw [he]
  funext z
  rw [deriv_const_add,ScalarStoppedMoments.deriv_displacement_succ]
  simp

lemma deriv2_edgeEvenMomentTest (m : ℕ) :
    deriv (deriv (edgeEvenMomentTest m)) =
      fun z : ℝ => ((2*(m+1):ℕ):ℝ)*(2*m+1:ℕ)*z^(2*m) := by
  rw [deriv_edgeEvenMomentTest]
  funext z
  simp [show 2*m+1-1=2*m by omega,mul_assoc]

lemma abs_pow_le_edgeEvenMomentTest (m k : ℕ) (hk : k≤2*(m+1)) (z : ℝ) :
    |z|^k ≤ edgeEvenMomentTest m z := by
  have hp : |z|^(2*(m+1))=z^(2*(m+1)) := by
    rw [← abs_pow,abs_of_nonneg ((even_two_mul (m+1)).pow_nonneg z)]
  by_cases hz : |z|≤1
  · have h : |z|^k ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
    exact h.trans (by unfold edgeEvenMomentTest; linarith [(even_two_mul (m+1)).pow_nonneg z])
  · have h := pow_le_pow_right₀ (le_of_not_ge hz) hk
    rw [hp] at h
    exact h.trans (by unfold edgeEvenMomentTest; linarith)

/-- One valid localization-independent coefficient; no optimality is claimed. -/
def edgeEvenMomentCoeff (A B : ℝ) (m : ℕ) : ℝ :=
  2*(2*(m+1):ℕ)*((2*m+1:ℕ)*A+B)

lemma edgeEvenMomentCoeff_nonneg {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (m : ℕ) :
    0≤edgeEvenMomentCoeff A B m := by unfold edgeEvenMomentCoeff; positivity

/-- Actual generator estimate from quadratic diffusion and linear drift
growth, with no assumptions on coefficients outside the point in question. -/
theorem generator_edgeEvenMomentTest_le {a b : ℝ → ℝ} {A B z : ℝ}
    (hA : 0≤A) (hB : 0≤B)
    (ha : a z≤A*(1+z^2)) (hb : |b z|≤B*(1+|z|)) (m : ℕ) :
    scalarDiffusionGenerator a b (edgeEvenMomentTest m) z ≤
      edgeEvenMomentCoeff A B m * edgeEvenMomentTest m z := by
  have hpow0 : z^(2*m)≤edgeEvenMomentTest m z := by
    calc
      _ ≤ |z^(2*m)| := le_abs_self _
      _ = |z|^(2*m) := abs_pow _ _
      _ ≤ _ := abs_pow_le_edgeEvenMomentTest m (2*m) (by omega) z
  have hpow1 := abs_pow_le_edgeEvenMomentTest m (2*m+1) (by omega) z
  have hpow2 : z^(2*(m+1))≤edgeEvenMomentTest m z := by
    unfold edgeEvenMomentTest
    linarith
  have habs2 : |z|^(2*(m+1))=z^(2*(m+1)) := by
    rw [← abs_pow,abs_of_nonneg ((even_two_mul (m+1)).pow_nonneg z)]
  have hfirst : a z*z^(2*m) ≤ 2*A*edgeEvenMomentTest m z := by
    calc
      _ ≤ A*(1+z^2)*z^(2*m) := mul_le_mul_of_nonneg_right ha ((even_two_mul m).pow_nonneg z)
      _ = A*(z^(2*m)+z^(2*(m+1))) := by
        rw [show 2*(m+1)=2*m+2 by omega,pow_add]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hpow0 hpow2) hA]
  have hsecond : b z*z^(2*m+1) ≤ 2*B*edgeEvenMomentTest m z := by
    calc
      _ ≤ |b z*z^(2*m+1)| := le_abs_self _
      _ = |b z| *|z|^(2*m+1) := by rw [abs_mul,abs_pow]
      _ ≤ B*(1+|z|)*|z|^(2*m+1) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = B*(|z|^(2*m+1)+|z|^(2*(m+1))) := by
        rw [show 2*(m+1)=(2*m+1)+1 by omega,pow_succ]
        ring
      _ ≤ _ := by
        rw [habs2]
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hpow1 hpow2) hB]
  rw [scalarDiffusionGenerator,deriv2_edgeEvenMomentTest,deriv_edgeEvenMomentTest]
  have h1 := mul_le_mul_of_nonneg_left hfirst
    (show 0≤((2*(m+1):ℕ):ℝ)*(2*m+1:ℕ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsecond
    (show 0≤((2*(m+1):ℕ):ℝ) by positivity)
  dsimp only [edgeEvenMomentCoeff]
  nlinarith only [h1,h2]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
