module

public import ExactSolIPS.Model
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

open MeasureTheory Polynomial Set
open scoped BigOperators Classical ENNReal Interval NNReal Topology

namespace ExactSolIPS

noncomputable section

/-- The polynomial operator in (1)–(2) and (10), with coefficients extended to ℂ. -/
def polynomialGenerator (C₀ : Coefficients) (p : Polynomial ℂ) : Polynomial ℂ :=
  (C (C₀.a₂ : ℂ) * X ^ 2 + C (C₀.a₁ : ℂ) * X + C (C₀.a₀ : ℂ)) *
      derivative (derivative p) +
    (C (C₀.b₁ : ℂ) * X + C (C₀.b₀ : ℂ)) * derivative p

/-- Equation (10), coefficient by coefficient on the invariant degree-bounded space.
The convergence and semigroup identification are the obligations in §3. -/
def polynomialFlow (C₀ : Coefficients) (t : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ d ∈ Finset.range (p.natDegree + 1), monomial d
    (∑' k : ℕ, (t ^ k / (k.factorial : ℂ)) * ((polynomialGenerator C₀)^[k] p).coeff d)

def realPolynomialFlow (C₀ : Coefficients) (t : ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  ((polynomialFlow C₀ t (p.map (algebraMap ℝ ℂ))).eval (x : ℂ)).re

def polynomialPrimitive (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ m ∈ p.support, monomial (m + 1) (p.coeff m / ((m : ℝ) + 1))

/-- Source one-based indexing. The value outside `1, …, N` is unused. -/
def particle {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ N then x ⟨k - 1, by omega⟩ else 0

/-- Definition 1.2. Differentiation gives `-(q (n-1) k)` and the value
at `xₙ` is zero. The triangular characterization (7) covers repeated nodes. -/
def qPolynomial (x : ℕ → ℝ) (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
      let p := polynomialPrimitive (qPolynomial x (n - 1) k)
      C (p.eval (x n)) - p

/-- The positive-order kernel in (11)–(12). -/
def leftIntegralKernel (m : ℕ) (x y : ℝ) : ℝ :=
  if y < x then (x - y) ^ (m - 1) / ((m - 1).factorial : ℝ) else 0

def leftIntegral (I : Interval) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if m = 0 then f x else
    ∫ y in I.carrier, leftIntegralKernel m x y * f y

def leftDifferintegral (I : Interval) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if i ≤ j then leftIntegral I (j - i) f x else iteratedDeriv (i - j) f x

def levelDensity {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (k : ℕ) : ScalarDensity :=
  if h : 0 < k ∧ k ≤ N then (p ⟨k - 1, by omega⟩).density else fun _ _ _ => 0

def freeKernel {N : ℕ} (i j : Fin N) (y₁ y₂ : ℝ) : ℝ :=
  if i < j then -leftIntegralKernel (j.val - i.val) y₁ y₂ else 0

/-- Equation (16) before the backward flow in its second coordinate. -/
def reflectedG {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ)
    (t : ℝ) (j : Fin N) (y₁ y₂ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (j.val + 1),
    Real.exp (t * ∑ h ∈ Finset.Ico k (j.val + 1), C₀.c N h) *
      leftIntegral I k (levelDensity p k t (particle x k)) y₁ *
      (qPolynomial (particle x) (j.val + 1) (j.val + 1 - k)).eval y₂

/-- Equations (15)–(17). The same kernel formula is used in both directions. -/
def reflectedKernel {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (x : Fin N → ℝ) (t : ℝ)
    (u v : Fin N × ℝ) : ℝ :=
  freeKernel u.1 v.1 u.2 v.2 +
    iteratedDeriv (u.1.val + 1) (fun y₁ =>
      ∑ k ∈ Finset.Icc 1 (v.1.val + 1),
        Real.exp (t * ∑ h ∈ Finset.Ico k (v.1.val + 1), C₀.c N h) *
          leftIntegral I k (levelDensity p k t (particle x k)) y₁ *
          realPolynomialFlow (C₀.atLevel N (v.1.val + 1)) (-t)
            (qPolynomial (particle x) (v.1.val + 1) (v.1.val + 1 - k)) v.2) u.2

/-- Equation (13), on the selected levels identified in increasing order by `n`. -/
def cutoff {M : ℕ} (d : Direction) (z : Fin M → ℝ) (u : Fin M × ℝ) : ℝ :=
  match d with
  | .up => if z u.1 < u.2 then 1 else 0
  | .down => if u.2 < z u.1 then 1 else 0

def cutoffKernel {N M : ℕ} (d : Direction) (n : Fin M ↪o Fin N) (z : Fin M → ℝ)
    (K : (Fin N × ℝ) → (Fin N × ℝ) → ℝ) (u v : Fin M × ℝ) : ℝ :=
  cutoff d z u * K (n u.1, u.2) (n v.1, v.2) * cutoff d z v

/-- Counting measure on the selected labels times Lebesgue measure on the interval. -/
def spaceMeasure (I : Interval) (M : ℕ) : Measure (Fin M × ℝ) :=
  Measure.count.prod (volume.restrict I.carrier)

def fredholmMinor {M : ℕ} (K : (Fin M × ℝ) → (Fin M × ℝ) → ℝ)
    (k : ℕ) (v : Fin k → Fin M × ℝ) : ℝ :=
  Matrix.det (fun i j => K (v i) (v j) : Matrix (Fin k) (Fin k) ℝ)

/-- Concrete Fredholm series for `det(1-K)` with the product reference measure.
Absolute integrability of each minor is explicit. The zeroth term is 1. -/
def HasFredholmValue {M : ℕ} (I : Interval) (K : (Fin M × ℝ) → (Fin M × ℝ) → ℝ)
    (v : ℝ) : Prop :=
  (∀ k, Integrable (fredholmMinor K k) (Measure.pi fun _ : Fin k => spaceMeasure I M)) ∧
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      (∫ u, fredholmMinor K k u ∂(Measure.pi fun _ : Fin k => spaceMeasure I M))) v

/-- The left-going exponential walk from Theorem 1.6. Only the first `N` jumps
can affect the truncated payoff. -/
def walkPosition {N : ℕ} (u : ℝ) (steps : Fin N → ℝ) (k : ℕ) : ℝ :=
  u - ∑ i : Fin N, if i.val < k then steps i else 0

def walkHitAt {N : ℕ} (x : Fin N → ℝ) (u : ℝ)
    (steps : Fin N → ℝ) (k : ℕ) : Prop :=
  particle x (k + 1) ≤ walkPosition u steps k ∧
    ∀ j < k, walkPosition u steps j < particle x (j + 1)

/-- The expectation in Remark 1.7, with the backward flow applied
to the polynomial in the second variable. -/
def besselHitFlow {N : ℕ} (θ t : ℝ) (x : Fin N → ℝ)
    (j : Fin N) (u y₂ : ℝ) : ℝ :=
  ∫ steps, (∑ k ∈ Finset.range (j.val + 1),
    if walkHitAt x u steps k then
      Real.exp (u - walkPosition u steps k) / ((j.val - k).factorial : ℝ) *
        realPolynomialFlow (bessel (θ + 2 * (N : ℝ) - 2 * ((j.val : ℝ) + 1))) (-t)
          ((C (walkPosition u steps k) - X) ^ (j.val - k)) y₂
    else 0) ∂(Measure.pi fun _ : Fin N => ProbabilityTheory.expMeasure 1)

/-- Theorem 1.6 and (23). The positive-time operator in `y₁` is the killed BESQ law. -/
def besselKernel {N : ℕ} (θ : ℝ) (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (x : Fin N → ℝ) (t : ℝ) (u v : Fin N × ℝ) : ℝ :=
  freeKernel u.1 v.1 u.2 v.2 +
    iteratedDeriv (u.1.val + 1) (fun y₁ =>
      ∫ w in Ioi (0 : ℝ), q.density t y₁ w * besselHitFlow θ t x v.1 w v.2) u.2

/-- The alternate expression (22), including negative orders of the primitive. -/
def besselKernelViaDiagonal {N : ℕ} (θ : ℝ)
    (q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)))
    (x : Fin N → ℝ) (t : ℝ) (u v : Fin N × ℝ) : ℝ :=
  freeKernel u.1 v.1 u.2 v.2 +
    leftDifferintegral positiveHalfLine u.1.val v.1.val
      (fun y₁ => besselKernel θ q x t (v.1, y₁) v) u.2

def vandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (x j - x i)

def vandermondeEigenvalue (C₀ : Coefficients) (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) - 1) * (2 * C₀.a₂ * ((N : ℝ) - 2) + 3 * C₀.b₁) / 6

/-- Equation (24), on strict starts. The reference law is Lebesgue on the strict chamber. -/
def doobDensity {N : ℕ} (C₀ : Coefficients) (p : ScalarDensity)
    (t : ℝ) (x y : Fin N → ℝ) : ℝ :=
  Real.exp (-t * vandermondeEigenvalue C₀ N) * vandermonde y / vandermonde x *
    Matrix.det (fun i j => p t (x i) (y j) : Matrix (Fin N) (Fin N) ℝ)

/-- Extension of the first space variable to a neighbourhood of the real interval.
The analytic input in §1.1 and §5 is explicit. -/
structure DensityExtension {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) where
  density : ℝ → ℂ → ℝ → ℂ
  region : ℝ → ℝ → Set ℂ
  analytic : ∀ t > 0, ∀ y ∈ I.carrier,
    IsOpen (region t y) ∧ AnalyticOnNhd ℂ (fun z => density t z y) (region t y)
  restricts : ∀ t > 0, ∀ y ∈ I.carrier, ∀ x ∈ I.carrier,
    (x : ℂ) ∈ region t y ∧ density t x y = (p.density t x y : ℂ)

/-- A closed continuous piecewise C¹ contour, parametrized from 0 to 1. -/
structure Contour where
  path : ℝ → ℂ
  pieces : ℕ
  knots : Fin (pieces + 1) → ℝ
  startsAtZero : knots 0 = 0
  endsAtOne : knots (Fin.last pieces) = 1
  orderedKnots : StrictMono knots
  continuous : ContinuousOn path (Icc 0 1)
  closed : path 1 = path 0
  differentiablePieces : ∀ i : Fin pieces,
    ContDiffOn ℝ 1 path (Icc (knots i.castSucc) (knots i.succ))

def contourIntegral (γ : Contour) (f : ℂ → ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, deriv γ.path u * f (γ.path u)

def contourNormalization : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def winding (γ : Contour) (z : ℂ) : ℂ :=
  contourIntegral γ (fun w => (w - z)⁻¹) / contourNormalization

/-- Includes the whole closed span of the initial data in the analytic region,
and winds once around each starting location, even when locations coincide. -/
def AdmissibleContour {N : ℕ} (x : Fin N → ℝ) (U : Set ℂ) (γ : Contour) : Prop :=
  MapsTo γ.path (Icc 0 1) U ∧
    (∀ i j, ∀ r ∈ Icc (x i) (x j), (r : ℂ) ∈ U) ∧
    (∀ i, (x i : ℂ) ∉ γ.path '' Icc 0 1 ∧ winding γ (x i) = 1) ∧
    ∀ z ∉ U, winding γ z = 0

def rootPolynomial {N : ℕ} (x : Fin N → ℝ) : Polynomial ℂ :=
  ∏ i : Fin N, (X - C (x i : ℂ))

/-- The numerator printed in (28). Retained verbatim for source comparison. -/
def printedNumerator (N : ℕ) (z : ℂ) : Polynomial ℂ :=
  (X - C z) ^ (N - 1)

                                                                           
                                                                              
def newtonNumerator {N : ℕ} (x : Fin N → ℝ) (z : ℂ) : Polynomial ℂ :=
  ∑ i : Fin N,
    (∏ k ∈ Finset.univ.filter (fun k : Fin N => k < i), (X - C (x k : ℂ))) *
      C (∏ k ∈ Finset.univ.filter (fun k : Fin N => i < k), (z - (x k : ℂ)))

/-- Equation (28), parameterized by the numerator, compares the printed
and corrected kernels with identical quantifiers. -/
def contourKernel {I : Interval} {C₀ : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C₀} (pC : DensityExtension p) (x : Fin N → ℝ)
    (numerator : ℂ → Polynomial ℂ) (γ : Contour) (s y₁ t y₂ : ℝ) : ℂ :=
  (if t < s then -(p.density (s - t) y₂ y₁ : ℂ) else 0) +
    contourIntegral γ (fun z =>
      pC.density s z y₁ * (polynomialFlow C₀ (-t : ℂ) (numerator z)).eval (y₂ : ℂ) /
        (rootPolynomial x).eval z) / contourNormalization

end
end ExactSolIPS
