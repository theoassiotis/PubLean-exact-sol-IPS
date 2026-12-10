module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Interval MeasureTheory NNReal ProbabilityTheory Topology

namespace ExactSolIPS

noncomputable section

/-- Equations (1) and (2). A Lean level `i : Fin N` denotes paper level `i + 1`. -/
structure Coefficients where
  a₂ : ℝ
  a₁ : ℝ
  a₀ : ℝ
  b₁ : ℝ
  b₀ : ℝ

def Coefficients.a (C : Coefficients) (x : ℝ) : ℝ :=
  C.a₂ * x ^ 2 + C.a₁ * x + C.a₀

def Coefficients.b (C : Coefficients) (x : ℝ) : ℝ :=
  C.b₁ * x + C.b₀

def Coefficients.atLevel (C : Coefficients) (N k : ℕ) : Coefficients :=
  { C with
    b₁ := C.b₁ + ((N : ℝ) - k) * (2 * C.a₂)
    b₀ := C.b₀ + ((N : ℝ) - k) * C.a₁ }

def Coefficients.c (C : Coefficients) (N k : ℕ) : ℝ :=
  2 * ((N : ℝ) - k - 1) * C.a₂ + C.b₁

/-- Endpoints may be infinite. Particles and thresholds always lie in the open interval. -/
structure Interval where
  lower : EReal
  upper : EReal

def Interval.carrier (I : Interval) : Set ℝ :=
  {x | I.lower < (x : EReal) ∧ (x : EReal) < I.upper}

def scaleDensity (C : Coefficients) (c x : ℝ) : ℝ :=
  Real.exp (-(∫ y in c..x, C.b y / C.a y))

def speedDensity (C : Coefficients) (c x : ℝ) : ℝ :=
  1 / (C.a x * scaleDensity C c x)

inductive End
  | lower
  | upper

def End.side (e : End) (c : ℝ) : Set ℝ :=
  match e with
  | .lower => Iic c
  | .upper => Ici c

/-- Feller's accessibility integral with normalization at an interior point. -/
def fellerSigma (I : Interval) (C : Coefficients) (c : ℝ) (e : End) : ℝ≥0∞ :=
  ∫⁻ z in I.carrier ∩ e.side c,
    ENNReal.ofReal (scaleDensity C c z * |∫ y in c..z, speedDensity C c y|)

/-- Feller's entrance integral, obtained by exchanging scale and speed. -/
def fellerN (I : Interval) (C : Coefficients) (c : ℝ) (e : End) : ℝ≥0∞ :=
  ∫⁻ z in I.carrier ∩ e.side c,
    ENNReal.ofReal (speedDensity C c z * |∫ y in c..z, scaleDensity C c y|)

def IsNatural (I : Interval) (C : Coefficients) (c : ℝ) (e : End) : Prop :=
  fellerSigma I C c e = ⊤ ∧ fellerN I C c e = ⊤

def IsEntrance (I : Interval) (C : Coefficients) (c : ℝ) (e : End) : Prop :=
  fellerSigma I C c e = ⊤ ∧ fellerN I C c e < ⊤

/-- Definition 1.1. The scalar law realizing each generator is specified by
`ScalarTransitions`, with existence and identification supplied by the receiving theorems. -/
def Standing (I : Interval) (C : Coefficients) (N : ℕ) : Prop :=
  (∀ x ∈ I.carrier, 0 < C.a x) ∧
  ∃ c ∈ I.carrier, ∀ (i : Fin N) (e : End),
    IsNatural I (C.atLevel N (i.val + 1)) c e ∨
      IsEntrance I (C.atLevel N (i.val + 1)) c e

inductive Direction
  | up
  | down

def Direction.chamber (d : Direction) (I : Interval) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ I.carrier) ∧
    match d with
    | .up => Monotone x
    | .down => Antitone x

def strictChamber (I : Interval) {N : ℕ} (x : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ I.carrier) ∧ StrictMono x

def Direction.sign (d : Direction) : ℝ :=
  match d with
  | .up => 1
  | .down => -1

/-- A vector process on a filtered probability space. -/
structure Process (Ω : Type*) [mΩ : MeasurableSpace Ω] (N : ℕ) where
  law : Measure Ω
  probabilityLaw : IsProbabilityMeasure law
  filtration : Filtration ℝ≥0 mΩ
  path : ℝ≥0 → Ω → (Fin N → ℝ)
  adapted : StronglyAdapted filtration path
  continuous : ∀ᵐ sample ∂law, Continuous (fun t => path t sample)

/-- A local martingale is specified using stopping times increasing to infinity.
Continuity of the martingale parts is imposed by `HasDynamics`. -/
def IsLocalMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ sample ∂μ, Monotone (fun n => τ n sample) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < τ n sample) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) F μ

/-- Intrinsic weak SDE formulation. The martingale parts have the diagonal
covariations of the independent Brownian drivers, with variance rate `2a`.
Recovering the Brownian stochastic-integral form and the strong laws is an explicit bridge. -/
def HasDynamics {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (a : ℝ → ℝ)
    (drift : Fin N → (Fin N → ℝ) → ℝ)
    (regulator : Fin N → ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M : Fin N → ℝ≥0 → Ω → ℝ,
    (∀ i, StronglyAdapted P.filtration (M i) ∧ IsLocalMartingale P.law P.filtration (M i)) ∧
    (∀ᵐ sample ∂P.law, ∀ i, M i 0 sample = 0 ∧ Continuous (fun t => M i t sample) ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => drift i (P.path u.toNNReal sample)) volume 0 (t : ℝ) ∧
        P.path t sample i = P.path 0 sample i + M i t sample +
          (∫ u in (0 : ℝ)..(t : ℝ), drift i (P.path u.toNNReal sample)) + regulator i t sample) ∧
    ∀ i j, IsLocalMartingale P.law P.filtration (fun t sample =>
      M i t sample * M j t sample -
        if i = j then (∫ u in (0 : ℝ)..(t : ℝ), 2 * a (P.path u.toNNReal sample i)) else 0)

/-- Equations (3)–(6). `localTime` is normalized so the push is ± one half.
The support condition specifies its Skorokhod characterization. -/
def IsReflected {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (d : Direction) (I : Interval) (C : Coefficients) (x : Fin N → ℝ)
    (P : Process Ω N) : Prop :=
  ∃ localTime : Fin N → ℝ≥0 → Ω → ℝ,
    (∀ i, StronglyAdapted P.filtration (localTime i)) ∧
    (∀ᵐ sample ∂P.law, P.path 0 sample = x ∧ (∀ t, d.chamber I (P.path t sample)) ∧
      ∀ i,
        localTime i 0 sample = 0 ∧ Continuous (fun t => localTime i t sample) ∧
        Monotone (fun t => localTime i t sample) ∧
        (i.val = 0 → ∀ t, localTime i t sample = 0) ∧
        ∀ j : Fin N, j.val + 1 = i.val → ∀ s t, s ≤ t →
          (∀ u ∈ Icc s t, P.path u sample i ≠ P.path u sample j) → localTime i t sample = localTime i s sample) ∧
    HasDynamics P C.a (fun i z => (C.atLevel N (i.val + 1)).b (z i))
      (fun i t sample => d.sign * localTime i t sample / 2)

/-- Markov property at deterministic times in its conditional-expectation form. -/
def HasTransitions {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Process Ω N)
    (Q : ℝ≥0 → (Fin N → ℝ) → Measure (Fin N → ℝ)) : Prop :=
  ∀ s t : ℝ≥0, ∀ A : Set (Fin N → ℝ), MeasurableSet A →
    (condExp (P.filtration s) P.law
      (fun sample => A.indicator (fun _ => (1 : ℝ)) (P.path (s + t) sample))) =ᵐ[P.law]
      (fun sample => (Q t (P.path s sample) A).toReal)

abbrev ScalarSample := C(ℝ≥0, Fin 1 → ℝ)

instance scalarSampleMeasurableSpace : MeasurableSpace ScalarSample := borel _

abbrev ScalarDensity := ℝ → ℝ → ℝ → ℝ

def IsScalarDiffusion {Ω : Type*} [MeasurableSpace Ω]
    (I : Interval) (C : Coefficients) (x : ℝ) (P : Process Ω 1) : Prop :=
  HasDynamics P C.a (fun i z => C.b (z i)) (fun _ _ _ => 0) ∧
    ∀ᵐ sample ∂P.law, P.path 0 sample 0 = x ∧ ∀ t, P.path t sample 0 ∈ I.carrier

/-- Real positive-time Lebesgue kernel of the scalar SDE. Existence, uniqueness
of the law and choice of smooth density version are named obligations. -/
structure ScalarTransitions (I : Interval) (C : Coefficients) where
  density : ScalarDensity
  transition : ℝ≥0 → (Fin 1 → ℝ) → Measure (Fin 1 → ℝ)
  law : ℝ → Process ScalarSample 1
  dynamics : ∀ x ∈ I.carrier, IsScalarDiffusion I C x (law x)
  transitionZero : ∀ x ∈ I.carrier, transition 0 (fun _ => x) = Measure.dirac (fun _ => x)
  transitionProbability : ∀ t, ∀ x ∈ I.carrier,
    IsProbabilityMeasure (transition t (fun _ => x))
  transitionMeasurable : ∀ t A, MeasurableSet A → Measurable (fun x => transition t x A)
  markov : ∀ x ∈ I.carrier, HasTransitions (law x) transition
  densityFormula : ∀ (t : ℝ≥0), 0 < t → ∀ x ∈ I.carrier,
    Measure.map (fun z : Fin 1 → ℝ => z 0) (transition t (fun _ => x)) =
      (volume.restrict I.carrier).withDensity (fun y => ENNReal.ofReal (density t x y))
  nonnegative : ∀ t > 0, ∀ x ∈ I.carrier, ∀ y ∈ I.carrier, 0 ≤ density t x y
  smooth : ∀ t > 0, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => density t z.1 z.2)
    (I.carrier ×ˢ I.carrier)

abbrev LevelTransitions (I : Interval) (C : Coefficients) (N : ℕ) :=
  (i : Fin N) → ScalarTransitions I (C.atLevel N (i.val + 1))

def positiveHalfLine : Interval := ⟨0, ⊤⟩

def bessel (θ : ℝ) : Coefficients := ⟨0, 2, 0, 0, θ⟩

/-- The sub-Markovian BESQ kernel is defined by killing at zero.
The continuous scalar realization is absorbed as a bookkeeping state at zero.
Defining it by its law avoids using the printed special-function expression (20). -/
structure KilledBesselTransitions (δ : ℝ) where
  density : ScalarDensity
  law : ℝ → Process ScalarSample 1
  dynamics : ∀ x > 0,
    HasDynamics (law x) (bessel δ).a (fun i y => if 0 < y i then δ else 0)
      (fun _ _ _ => 0)
  absorbedAtZero : ∀ x > 0, ∀ᵐ sample ∂(law x).law,
    (law x).path 0 sample 0 = x ∧ (∀ t, 0 ≤ (law x).path t sample 0) ∧
      ∀ s t, s ≤ t → (law x).path s sample 0 = 0 → (law x).path t sample 0 = 0
  densityFormula : ∀ (t : ℝ≥0), 0 < t → ∀ x > 0,
    (Measure.map (fun sample => (law x).path t sample 0) (law x).law).restrict (Ioi 0) =
      (volume.restrict (Ioi 0)).withDensity (fun y => ENNReal.ofReal (density t x y))
  nonnegative : ∀ t > 0, ∀ x > 0, ∀ y > 0, 0 ≤ density t x y
  smooth : ∀ t > 0, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => density t z.1 z.2)
    (Ioi 0 ×ˢ Ioi 0)

end
end ExactSolIPS
