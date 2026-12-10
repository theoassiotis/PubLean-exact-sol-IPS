module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Finite and regular labelled Dyson systems, (1.1), (1.12)–(1.16) and §8.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace InfiniteDyson

noncomputable section

abbrev Time := ℝ≥0
abbrev Particles (Ω : Type*) := ℤ → Time → Ω → ℝ

def BrownianFamily {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (B : Particles Ω) : Prop :=
  (∀ i, IsBrownianReal (B i) P ∧ Adapted F (B i)) ∧
  iIndepFun (fun i ω t => B i t ω) P ∧
  ∀ s t : Time, s ≤ t →
    Indep (F s) (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω)
      (inferInstance : MeasurableSpace (ℤ → ℝ))) P

@[instance_reducible]
def brownianPast {Ω : Type*} (B : Particles Ω) (t : Time) : MeasurableSpace Ω :=
  ⨆ u : Set.Iic t, MeasurableSpace.comap (fun ω i => B i u ω)
    (inferInstance : MeasurableSpace (ℤ → ℝ))

@[instance_reducible]
def augmentedBrownianPast {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Particles Ω) (t : Time) : MeasurableSpace Ω :=
  ⨅ u : Set.Ioi t, brownianPast B u ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0}

def StrongFor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B X : Particles Ω) : Prop :=
  ∀ i t, @Measurable Ω ℝ (augmentedBrownianPast P B t) _ (X i t)

def finiteDrift (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ j ∈ I.erase i, (x i - x j)⁻¹

def FiniteDysonSolution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (B : Particles Ω) (β : ℝ) (I : Finset ℤ)
    (x : ℤ → ℝ) (X : Particles Ω) : Prop :=
  (∀ i ∈ I, Adapted F (X i)) ∧
  ∀ᵐ ω ∂P,
    (∀ i ∈ I, Continuous (fun t => X i t ω)) ∧
    (∀ t i j, i ∈ I → j ∈ I → i < j → X i t ω < X j t ω) ∧
    ∀ i ∈ I, ∀ t : Time,
      IntervalIntegrable (fun s : ℝ => finiteDrift I (fun j => X j (Real.toNNReal s) ω) i)
        volume 0 (t : ℝ) ∧
      X i t ω = x i + B i t ω + β / 2 *
        (∫ s in (0 : ℝ)..(t : ℝ), finiteDrift I (fun j => X j (Real.toNNReal s) ω) i)

/-- The integer (i) denotes the gap at (i+1/2). A finite row is padded at either end. -/
structure FiniteRow where
  left : ℤ
  right : ℤ
  positions : ℤ → ℝ
  ordered : StrictMonoOn positions (Icc left right)

def FiniteRow.labels (a : FiniteRow) : Finset ℤ := Finset.Icc a.left a.right

noncomputable def FiniteRow.padded (a : FiniteRow) (i : ℤ) : EReal :=
  if i < a.left then ⊥ else if a.right < i then ⊤ else a.positions i

noncomputable def FiniteRow.HasGap (a : FiniteRow) (i : ℤ) : Prop :=
  i ∈ a.labels ∧ i + 1 ∈ a.labels

noncomputable def FiniteRow.gap (a : FiniteRow) (i : ℤ) : ℝ≥0∞ := by
  classical
  exact if a.HasGap i then ENNReal.ofReal (a.positions (i + 1) - a.positions i) else ⊤

def realGaps (x : ℤ → ℝ) (i : ℤ) : ℝ := x (i + 1) - x i

def gapBlock (m : ℤ) : Finset ℤ := Finset.Ico (min 0 m) (max 0 m)

noncomputable def gapAverage (l : ℤ → ℝ) (r : ℝ) (m : ℤ) : ℝ :=
  (∑ i ∈ gapBlock m, Real.rpow (l i) r) / (gapBlock m).card

def GapControls (κ ρ p : ℝ) (l : ℤ → ℝ) (D M : ℝ) : Prop :=
  ∀ m : ℤ, m ≠ 0 →
    Real.rpow |(m : ℝ)| κ * |gapAverage l 1 m - ρ| ≤ D ∧ gapAverage l p m ≤ M

def RegularGaps (κ ρ p : ℝ) (l : ℤ → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧ ∃ D M : ℝ, GapControls κ ρ p l D M

def RegularGapPath (κ ρ p : ℝ) (x : Time → ℤ → ℝ) : Prop :=
  (∀ t i, 0 < realGaps (x t) i) ∧
  (∀ i, Continuous (fun t => realGaps (x t) i)) ∧
  ∀ T : Time, ∃ D M : ℝ, ∀ t ≤ T, GapControls κ ρ p (realGaps (x t)) D M

noncomputable def infGaps (a : ℕ → FiniteRow) (N : ℕ) (i : ℤ) : ℝ≥0∞ :=
  ⨅ n : {n : ℕ // N ≤ n}, (a n).gap i

def RegularApproximation (κ ρ p : ℝ) (a : ℕ → FiniteRow) (x : ℤ → ℝ) : Prop :=
  (∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) ∧
  ∃ C : ℝ, ∃ N₀ : ℕ, ∃ density : ℕ → ℝ,
    (∀ N, 0 < density N) ∧ Tendsto density atTop (𝓝 ρ) ∧
    (∀ N ≥ N₀,
      (∀ i, infGaps a N i ≠ ⊤) ∧
      RegularGaps κ (density N) p (fun i => (infGaps a N i).toReal) ∧
      ∀ m : ℤ, m ≠ 0 →
        Real.rpow |(m : ℝ)| κ *
          |gapAverage (fun i => (infGaps a N i).toReal) 1 m - density N| ≤ C) ∧
    ∀ N i, (a N).HasGap i → realGaps (a N).positions i ≤ C

def labelBlock (K : ℕ) : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)

def labelReciprocal (b : ℝ) (x : ℤ → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ labelBlock K, if b < |x i| then (x i)⁻¹ else 0

def FiniteRow.reciprocal (a : FiniteRow) (b : ℝ) : ℝ :=
  ∑ i ∈ a.labels, if b < |a.positions i| then (a.positions i)⁻¹ else 0

def AdmissibleLabelCutoff (b : ℝ) (a : ℕ → FiniteRow) (x : ℤ → ℝ) : Prop :=
  0 < b ∧ (∀ i, |x i| ≠ b) ∧ ∀ N i, i ∈ (a N).labels → |(a N).positions i| ≠ b

def HasReciprocalDiscrepancy (b : ℝ) (a : ℕ → FiniteRow) (x : ℤ → ℝ) (γ : ℝ) : Prop :=
  ∃ r : ℝ, Tendsto (labelReciprocal b x) atTop (𝓝 r) ∧
    Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 (r + γ))

def principalDriftPartial (x : ℤ → ℝ) (i : ℤ) (K : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc (i - (K : ℤ)) (i + (K : ℤ))).erase i, (x i - x j)⁻¹

noncomputable def principalDrift (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  lim (Filter.map (principalDriftPartial x i) atTop)

def RegularDysonSolution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p γ : ℝ)
    (x : ℤ → ℝ) (X : Particles Ω) : Prop :=
  (∀ i, Adapted F (X i)) ∧
  ∀ᵐ ω ∂P,
    (∀ i, Continuous (fun t => X i t ω)) ∧
    RegularGapPath κ ρ p (fun t i => X i t ω) ∧
    (∀ t i, Tendsto (principalDriftPartial (fun j => X j t ω) i) atTop
      (𝓝 (principalDrift (fun j => X j t ω) i))) ∧
    ∀ i (t : Time),
      IntervalIntegrable (fun s : ℝ =>
        principalDrift (fun j => X j (Real.toNNReal s) ω) i - γ) volume 0 (t : ℝ) ∧
      X i t ω = x i + B i t ω + β / 2 * (∫ s in (0 : ℝ)..(t : ℝ),
        principalDrift (fun j => X j (Real.toNNReal s) ω) i - γ)

end
end InfiniteDyson
