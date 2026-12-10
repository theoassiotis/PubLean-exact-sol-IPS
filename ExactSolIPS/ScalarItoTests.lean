module

public import ExactSolIPS.StoppedPolynomialDynkin
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- Differentiating polynomial evaluations along the real axis agrees with
formal differentiation in the complex polynomial ring. -/
theorem hasDerivAt_polynomial_realAxis (f : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => f.eval (y : ℂ)) (f.derivative.eval (x : ℂ)) x := by
  have hf := (f.hasDerivAt (x : ℂ)).hasFDerivAt.restrictScalars ℝ
  have hR : HasFDerivAt (fun y : ℝ => (y : ℂ)) Complex.ofRealCLM x := by
    exact Complex.ofRealCLM.hasFDerivAt
  have h := (hf.comp x hR).hasDerivAt
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, Function.comp_def] using h

/-- Exact generator correspondence for the polynomial evaluated on the real
axis. This is the algebraic adapter for the stopped scalar Itô theorem. -/
theorem polynomialGenerator_eval_realAxis (C₀ : Coefficients) (f : Polynomial ℂ) (x : ℝ) :
    (polynomialGenerator C₀ f).eval (x : ℂ) =
      (C₀.a x : ℂ) * deriv (deriv (fun y : ℝ => f.eval (y : ℂ))) x +
      (C₀.b x : ℂ) * deriv (fun y : ℝ => f.eval (y : ℂ)) x := by
  have hOne : deriv (fun y : ℝ => f.eval (y : ℂ)) = fun y : ℝ => f.derivative.eval (y : ℂ) :=
    funext fun y => (hasDerivAt_polynomial_realAxis f y).deriv
  rw [hOne, (hasDerivAt_polynomial_realAxis f.derivative x).deriv]
  simp [polynomialGenerator, Coefficients.a, Coefficients.b]

/-- The real part of the polynomial generator is the scalar generator on the
real part of the test. -/
theorem polynomialGenerator_eval_re (C₀ : Coefficients) (f : Polynomial ℂ) (x : ℝ) :
    ((polynomialGenerator C₀ f).eval (x : ℂ)).re =
      C₀.a x * deriv (deriv (fun y : ℝ => (f.eval (y : ℂ)).re)) x +
      C₀.b x * deriv (fun y : ℝ => (f.eval (y : ℂ)).re) x := by
  have hDeriv (g : Polynomial ℂ) (y : ℝ) :
      deriv (fun z : ℝ => (g.eval (z : ℂ)).re) y = (g.derivative.eval (y : ℂ)).re := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_polynomial_realAxis g y)
    exact h.deriv
  rw [show deriv (fun y : ℝ => (f.eval (y : ℂ)).re) =
    (fun y : ℝ => (f.derivative.eval (y : ℂ)).re) from funext (hDeriv f), hDeriv f.derivative]
  simp [polynomialGenerator, Coefficients.a, Coefficients.b, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_add]

/-- The scalar generator also commutes with taking the imaginary part, so
real compact-prefix Itô applies to both components of a complex polynomial. -/
theorem polynomialGenerator_eval_im (C₀ : Coefficients) (f : Polynomial ℂ) (x : ℝ) :
    ((polynomialGenerator C₀ f).eval (x : ℂ)).im =
      C₀.a x * deriv (deriv (fun y : ℝ => (f.eval (y : ℂ)).im)) x +
      C₀.b x * deriv (fun y : ℝ => (f.eval (y : ℂ)).im) x := by
  have hDeriv (g : Polynomial ℂ) (y : ℝ) :
      deriv (fun z : ℝ => (g.eval (z : ℂ)).im) y = (g.derivative.eval (y : ℂ)).im := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_polynomial_realAxis g y)
    exact h.deriv
  rw [show deriv (fun y : ℝ => (f.eval (y : ℂ)).im) =
    (fun y : ℝ => (f.derivative.eval (y : ℂ)).im) from funext (hDeriv f), hDeriv f.derivative]
  simp [polynomialGenerator, Coefficients.a, Coefficients.b, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_add]

/-- Real and imaginary components of the complex polynomial tests are globally C². -/
theorem contDiff_polynomial_realAxis_components (f : Polynomial ℂ) :
    ContDiff ℝ 2 (fun y : ℝ => (f.eval (y : ℂ)).re) ∧
      ContDiff ℝ 2 (fun y : ℝ => (f.eval (y : ℂ)).im) := by
  have hf : ContDiff ℂ 2 (fun z : ℂ => f.eval z) := by
    simpa only [coe_aeval_eq_eval] using f.contDiff_aeval (𝕜 := ℂ) 2
  have h : ContDiff ℝ 2 (fun y : ℝ => f.eval (y : ℂ)) :=
    (hf.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  exact ⟨Complex.reCLM.contDiff.comp h, Complex.imCLM.contDiff.comp h⟩

end
end ExactSolIPS
