module

public import ExactSolIPS.Kernels

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace ExactSolIPS

universe u

noncomputable section

def observedEvent {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (d : Direction) (P : Process Ω N) (t : ℝ≥0) (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) : Set Ω :=
  {ω | ∀ j, match d with
    | .up => P.path t ω (n j) ≤ z j
    | .down => z j ≤ P.path t ω (n j)}

def eventProbability {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (d : Direction) (P : Process Ω N) (t : ℝ≥0) (n : Fin M ↪o Fin N)
    (z : Fin M → ℝ) : ℝ :=
  (P.law (observedEvent d P t n z)).toReal

/-- Theorem 1.3 with the Fredholm minor-series interpretation of (14).
This declaration specifies a proposition; see CORRECTIONS.md, C01. -/
def Theorem1_3 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : LevelTransitions I C N) (x : Fin N → ℝ), Direction.up.chamber I x →
  ∀ (P : Process Ω N), IsReflected .up I C x P →
  ∀ (t : ℝ≥0), 0 < t → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ), (∀ j, z j ∈ I.carrier) →
  HasFredholmValue I (cutoffKernel .up n z (reflectedKernel p x t))
    (eventProbability .up P t n z)

/-- Statement of Theorem 1.5, including the reversed event inequality in (18).
This declaration is a proposition . -/
def Theorem1_5 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : LevelTransitions I C N) (x : Fin N → ℝ), Direction.down.chamber I x →
  ∀ (P : Process Ω N), IsReflected .down I C x P →
  ∀ (t : ℝ≥0), 0 < t → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ), (∀ j, z j ∈ I.carrier) →
  HasFredholmValue I (cutoffKernel .down n z (reflectedKernel p x t))
    (eventProbability .down P t n z)

/-- Statement of Theorem 1.6, including the pointwise alternate kernel (22).
The only parameter restriction is θ ≥ 2, and starts are in the weak
decreasing chamber within (0, ∞). This declaration is a proposition . -/
def Theorem1_6 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N : ℕ}, 0 < N →
  ∀ θ : ℝ, 2 ≤ θ → ∀ (x : Fin N → ℝ), Direction.down.chamber positiveHalfLine x →
  ∀ (P : Process Ω N), IsReflected .down positiveHalfLine (bessel θ) x P →
  ∀ q : KilledBesselTransitions (4 - θ - 2 * (N : ℝ)),
  ∀ (t : ℝ≥0), 0 < t →
  (∀ {M : ℕ}, 0 < M → ∀ (n : Fin M ↪o Fin N) (z : Fin M → ℝ),
    (∀ j, z j ∈ positiveHalfLine.carrier) →
    HasFredholmValue positiveHalfLine (cutoffKernel .down n z (besselKernel θ q x t))
      (eventProbability .down P t n z)) ∧
  ∀ (u v : Fin N × ℝ), u.2 ∈ positiveHalfLine.carrier → v.2 ∈ positiveHalfLine.carrier →
    besselKernel θ q x t u v = besselKernelViaDiagonal θ q x t u v

def chamberLebesgue (I : Interval) (N : ℕ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict {x | strictChamber I x}

/-- The Markov semigroup (24). For coinciding starts the law is the continuous
entrance extension of the strict-start kernel. The ratio in (24) is used only
when its Vandermonde denominator is positive. -/
structure NoncollidingSemigroup (I : Interval) (C : Coefficients) (N : ℕ)
    (p : ScalarTransitions I C) where
  transition : ℝ≥0 → (Fin N → ℝ) → Measure (Fin N → ℝ)
  zero : ∀ x, Direction.up.chamber I x → transition 0 x = Measure.dirac x
  probability : ∀ t x, Direction.up.chamber I x → IsProbabilityMeasure (transition t x)
  measurable : ∀ t A, MeasurableSet A → Measurable (fun x => transition t x A)
  compose : ∀ s t x, Direction.up.chamber I x → ∀ A, MeasurableSet A →
    transition (s + t) x A = ∫⁻ y, transition t y A ∂(transition s x)
  positiveTimeSupport : ∀ (t : ℝ≥0), 0 < t → ∀ x, Direction.up.chamber I x →
    ∀ᵐ y ∂(transition t x), strictChamber I y
  strictStartDensity : ∀ (t : ℝ≥0), 0 < t → ∀ x, strictChamber I x →
    transition t x = (chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (doobDensity C p.density t x y))
  entranceLimit : ∀ (t : ℝ≥0), 0 < t → ∀ x, Direction.up.chamber I x →
    ∀ f : (Fin N → ℝ) → ℝ, Continuous f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
    Tendsto (fun a => ∫ y, f y ∂(transition t a))
      (𝓝[{a | strictChamber I a}] x) (𝓝 (∫ y, f y ∂(transition t x)))

/-- The singular drift in (25). Its value on a collision at time zero
does not affect the time integral. -/
def repulsiveDrift {N : ℕ} (C : Coefficients) (i : Fin N) (z : Fin N → ℝ) : ℝ :=
  C.b (z i) + 2 * C.a (z i) *
    ∑ j ∈ Finset.univ.erase i, 1 / (z i - z j)

/-- The process (25), with weak initial order and strict order at every
positive time on a single event of full probability. -/
def IsNoncolliding {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {I : Interval} {C : Coefficients} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) (P : Process Ω N) : Prop :=
  (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω)) ∧
    HasDynamics P C.a (repulsiveDrift C) (fun _ _ _ => 0) ∧
    HasTransitions P Q.transition

/-- Bounded Borel tests with compact support in the product of observed
time slices and open spatial intervals, as in (26). -/
def CorrelationTest {M k : ℕ} (I : Interval)
    (f : (Fin k → Fin M × ℝ) → ℂ) : Prop :=
  Measurable f ∧ (∃ B : ℝ, ∀ u, ‖f u‖ ≤ B) ∧
    ∃ S : Set (Fin k → Fin M × ℝ), IsCompact S ∧
      (∀ u ∈ S, ∀ i, (u i).2 ∈ I.carrier) ∧ ∀ u ∉ S, f u = 0

def factorialObservable {Ω : Type*} [MeasurableSpace Ω] {N M k : ℕ}
    (P : Process Ω N) (times : Fin M → ℝ≥0) (f : (Fin k → Fin M × ℝ) → ℂ)
    (ω : Ω) : ℂ :=
  ∑ a : Fin k → Fin M × Fin N,
    if Function.Injective a then
      f (fun i => ((a i).1, P.path (times (a i).1) ω (a i).2))
    else 0

/-- Definitions 1.8 and equations (26)–(27), applied to the observed vector process.
Time labels are transported along the strictly increasing sampling times. -/
def HasDeterminantalCorrelations {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    (I : Interval) (P : Process Ω N) (times : Fin M → ℝ≥0)
    (K : (Fin M × ℝ) → (Fin M × ℝ) → ℂ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → Fin M × ℝ) → ℂ, CorrelationTest I f →
  let integrand := fun u => f u * Matrix.det (fun i j => K (u i) (u j) : Matrix (Fin k) (Fin k) ℂ)
  let reference := Measure.pi fun _ : Fin k => spaceMeasure I M
  Integrable integrand reference ∧ Integrable (factorialObservable P times f) P.law ∧
    (∫ u, integrand u ∂reference) = ∫ ω, factorialObservable P times f ω ∂P.law

/-- Source-facing target for Theorem 1.9. A contour can be chosen at each
row-time and spatial argument within the analytic region. Independence of that
choice is an analytic obligation. -/
def Theorem1_9With (numerator : {N : ℕ} → (Fin N → ℝ) → ℂ → Polynomial ℂ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ}, 0 < N → 0 < M →
  ∀ (I : Interval) (C : Coefficients), Standing I C N →
  ∀ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ),
    Direction.up.chamber I x →
  ∀ (P : Process Ω N), IsNoncolliding Q x P →
  ∀ (times : Fin M → ℝ≥0), StrictMono times → (∀ i, 0 < times i) →
  ∀ (pC : DensityExtension p) (γ : Fin M → ℝ → Contour),
    (∀ i, ∀ y ∈ I.carrier, AdmissibleContour x (pC.region (times i) y) (γ i y)) →
  HasDeterminantalCorrelations I P times (fun u v =>
    contourKernel pC x (numerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2)

/-- Theorem 1.9 with the numerator as printed in (28).
The documents a counterexample to this proposition. -/
def Theorem1_9_printed : Prop :=
  Theorem1_9With.{u} (fun {N} _ z => printedNumerator N z)

                                                                       
                                         
def Theorem1_9_proposed : Prop :=
  Theorem1_9With.{u} newtonNumerator

end
end ExactSolIPS
