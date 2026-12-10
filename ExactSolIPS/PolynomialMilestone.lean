module

public import ExactSolIPS.Kernels

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

namespace ExactSolIPS

universe u

noncomputable section

/-- Lemma 3.3, equation (33). State absolute integrability explicitly so
the value of the Bochner integral is meaningful. -/
def PolynomialDensityAgreement (I : Interval) (C : Coefficients)
    (p : ScalarTransitions I C) : Prop :=
  ∀ (f : Polynomial ℂ) (t : ℝ), 0 < t → ∀ x ∈ I.carrier,
    let integrand := fun y : ℝ => (p.density t x y : ℂ) * f.eval (y : ℂ)
    IntegrableOn integrand I.carrier volume ∧
      (polynomialFlow C t f).eval (x : ℂ) = ∫ y in I.carrier, integrand y

/-- Lemma 3.4. Both flow parameters are complex, including negative real times. -/
def PolynomialFlowComposition (C : Coefficients) : Prop :=
  ∀ (f : Polynomial ℂ) (s t : ℂ),
    polynomialFlow C s (polynomialFlow C t f) = polynomialFlow C (s + t) f

def Process.naturalFiltration {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
  Filtration.natural P.path (fun t => (P.adapted t).mono (P.filtration.le t))

/-- Proposition 3.5, under the scalar law's natural filtration.
The source route uses Lemmas 3.3 and 3.4 and the Markov property. -/
def BackwardFlowMartingale (I : Interval) (C : Coefficients) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (f : Polynomial ℂ) (x : ℝ), x ∈ I.carrier →
    ∀ P : Process Ω 1, IsScalarDiffusion I C x P →
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow C (-(t : ℝ) : ℂ) f).eval (P.path t ω 0 : ℂ))
      P.naturalFiltration P.law

end
end ExactSolIPS
