import ExactSolIPS.VandermondeGenerator
import VandermondeDriftConsumer

open ExactSolIPS
open scoped BigOperators

noncomputable section

/-- Product-generator identity for the Doob transform (24)–(25). -/
theorem vectorGenerator_mul_vandermonde {N : ℕ} (C₀ : Coefficients)
    {f : (Fin N → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) {x : Fin N → ℝ} (hx : StrictMono x) :
    vectorGenerator C₀ ((fun z => (vandermonde z : ℂ)) * f) x =
      (vandermonde x : ℂ) *
        ((vandermondeEigenvalue C₀ N : ℂ) * f x +
          ∑ i : Fin N, ((C₀.a (x i) : ℂ) * deriv (deriv (coordinateSection f x i)) (x i) +
            (repulsiveDrift C₀ i x : ℂ) * deriv (coordinateSection f x i) (x i))) := by
  let V := fun z : Fin N → ℝ => (vandermonde z : ℂ)
  have hVR : ContDiff ℝ 2 (vandermonde : (Fin N → ℝ) → ℝ) := contDiff_vandermonde_generator 2
  have hV : ContDiff ℝ 2 V := Complex.ofRealCLM.contDiff.comp hVR
  have hD (i : Fin N) : deriv (coordinateSection V x i) (x i) =
      (vandermonde x : ℂ) * ((∑ j ∈ Finset.univ.erase i, (x i-x j)⁻¹ : ℝ) : ℂ) := by
    have hd := hasDerivAt_coordinateSection (hVR.differentiable (by decide) x) i
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x i) hd).deriv
    change deriv (coordinateSection V x i) (x i) = _ at h
    rw [Complex.ofRealCLM_apply, ipsVandermonde_eq_upstream,
      InfiniteDyson.fderiv_dysonVandermonde_single hx] at h
    simpa only [ipsVandermonde_eq_upstream, Complex.ofReal_mul] using h
  change vectorGenerator C₀ (V*f) x = _
  rw [vectorGenerator_mul C₀ hV hf, show vectorGenerator C₀ V x = _ from vectorGenerator_vandermonde C₀ x]
  unfold vectorGenerator
  simp_rw [hD]
  dsimp [V]
  rw [mul_add]
  calc
    _ = (vandermonde x : ℂ) * ((vandermondeEigenvalue C₀ N : ℂ) * f x) +
        (((vandermonde x : ℂ) *
          ∑ i : Fin N, ((C₀.a (x i) : ℂ) * deriv (deriv (coordinateSection f x i)) (x i) +
            (C₀.b (x i) : ℂ) * deriv (coordinateSection f x i) (x i))) +
          ∑ i : Fin N, (2 * C₀.a (x i) : ℂ) *
            ((vandermonde x : ℂ) * ((∑ j ∈ Finset.univ.erase i, (x i-x j)⁻¹ : ℝ) : ℂ)) *
            deriv (coordinateSection f x i) (x i)) := by ring
    _ = _ := by
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [repulsiveDrift, one_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring

#print axioms vectorGenerator_mul_vandermonde
