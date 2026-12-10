module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Extended initial data, Assiotis–Li (1.2)–(1.4), Definitions 2.11–2.14 and 2.18. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

structure ReciprocalTail (b : ℝ) where
  value : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ value j
  ordered : Antitone value
  belowCutoff : value 0 < b⁻¹
  squareSummable : Summable (fun j => value j ^ 2)

structure InnerRoots (b : ℝ) where
  value : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ value j
  ordered : Antitone value
  belowCutoff : value 0 < b
  finitelyMany : {j | 0 < value j}.Finite
  zeroCount : ℕ

noncomputable def InnerRoots.indices {b : ℝ} (a : InnerRoots b) : Finset ℕ :=
  a.finitelyMany.toFinset

noncomputable def InnerRoots.degree {b : ℝ} (a : InnerRoots b) : ℕ :=
  a.indices.card + a.zeroCount

structure ExtendedInitial (b : ℝ) where
  posTail : ReciprocalTail b
  negTail : ReciprocalTail b
  posInner : InnerRoots b
  negInner : InnerRoots b
  zeroConvention : negInner.zeroCount = 0
  gamma1 : ℝ
  delta : ℝ
  squareBound : (∑' j, posTail.value j ^ 2) + (∑' j, negTail.value j ^ 2) ≤ delta

noncomputable section

def ExtendedInitial.tailSquares {b : ℝ} (v : ExtendedInitial b) : ℝ :=
  (∑' j, v.posTail.value j ^ 2) + (∑' j, v.negTail.value j ^ 2)

def ExtendedInitial.gamma2 {b : ℝ} (v : ExtendedInitial b) : ℝ :=
  v.delta - v.tailSquares

/-- Positive time below the reciprocal of the defect, with an infinite horizon at defect zero. -/
def ExtendedInitial.times {b : ℝ} (v : ExtendedInitial b) : Set ℝ :=
  {t | 0 < t ∧ v.gamma2 * t < 1}

def ExtendedInitial.Converges {b : ℝ} (u : ℕ → ExtendedInitial b)
    (v : ExtendedInitial b) : Prop :=
  (∀ j, Tendsto (fun N => (u N).posTail.value j) atTop (𝓝 (v.posTail.value j))) ∧
  (∀ j, Tendsto (fun N => (u N).negTail.value j) atTop (𝓝 (v.negTail.value j))) ∧
  (∀ j, Tendsto (fun N => (u N).posInner.value j) atTop (𝓝 (v.posInner.value j))) ∧
  (∀ j, Tendsto (fun N => (u N).negInner.value j) atTop (𝓝 (v.negInner.value j))) ∧
  (∀ᶠ N in atTop, (u N).posInner.degree = v.posInner.degree ∧
    (u N).negInner.degree = v.negInner.degree) ∧
  Tendsto (fun N => (u N).gamma1) atTop (𝓝 v.gamma1) ∧
  Tendsto (fun N => (u N).delta) atTop (𝓝 v.delta)

def ExtendedInitial.withScalars {b : ℝ} (v : ExtendedInitial b) (r d : ℝ) (hd : 0 ≤ d) :
    ExtendedInitial b :=
  { v with
    gamma1 := r
    delta := v.tailSquares + d
    squareBound := le_add_of_nonneg_right hd }

def genusFactor (w : ℂ) : ℂ := Complex.exp w * (1 - w)

def ExtendedInitial.canonical {b : ℝ} (v : ExtendedInitial b) (z : ℂ) : ℂ :=
  Complex.exp (-(v.gamma1 : ℂ) * z - (v.gamma2 : ℂ) * z ^ 2 / 2) *
    z ^ (v.posInner.zeroCount + v.negInner.zeroCount) *
    (∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))) *
    (∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))) *
    (∏' j, genusFactor (z * (v.posTail.value j : ℂ))) *
    (∏' j, genusFactor (-z * (v.negTail.value j : ℂ)))

def ExtendedInitial.rootMeasure {b : ℝ} (v : ExtendedInitial b) : Measure ℝ :=
  (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
    (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) +
    (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) +
    Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0) +
    Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)

def ExtendedInitial.IsEmbedding {b : ℝ} (v : ExtendedInitial b)
    (μ : Measure ℝ) (r : ℝ) : Prop :=
  v.rootMeasure = μ ∧ v.gamma1 = r ∧ v.gamma2 = 0

end
end InfiniteDyson
