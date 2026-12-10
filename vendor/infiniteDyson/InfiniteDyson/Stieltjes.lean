module

public import InfiniteDyson.Particles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Stieltjes transforms and the two covariations, (1.15), (1.17) and (8.67)–(8.77). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

universe u

def upperHalfPlane : Set ℂ := {z | 0 < z.im}

noncomputable def resolvent (x : ℝ) (z : ℂ) : ℂ := ((x : ℂ) - z)⁻¹

noncomputable def stieltjesPartial (x : ℤ → ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ labelBlock K, resolvent (x i) z

noncomputable def stieltjes (x : ℤ → ℝ) (z : ℂ) : ℂ :=
  lim (Filter.map (fun K => stieltjesPartial x K z) atTop)

noncomputable def finiteStieltjes (I : Finset ℤ) (x : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ I, resolvent (x i) z

noncomputable def shiftedStieltjes {Ω : Type*} (X : Particles Ω) (γ : ℝ)
    (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  stieltjes (fun i => X i t ω) z + γ

noncomputable def burgersDrift (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (β : ℂ) / 4 * deriv (fun w => f w ^ 2) z +
    (2 - (β : ℂ)) / 4 * deriv (deriv f) z

noncomputable def dividedDifference (f : ℂ → ℂ) (z w : ℂ) : ℂ := by
  classical
  exact if z = w then deriv f z else (f z - f w) / (z - w)

def ComplexLocalMartingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (U : Time → Ω → ℂ) : Prop :=
  Adapted F U ∧ (∀ᵐ ω ∂P, Continuous (fun t => U t ω)) ∧
  ∃ τ : ℕ → Ω → WithTop Time,
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n => τ n ω) ∧
      Tendsto (fun n => τ n ω) atTop (𝓝 ⊤)) ∧
    ∀ n, Martingale (stoppedProcess U (τ n)) F P

noncomputable def reflected (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.im < 0 then star (f (star z)) else f z

noncomputable def covarianceDensity (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  deriv (fun z' => deriv (dividedDifference (reflected f) z') w) z

noncomputable def integratedCovariance {Ω : Type*} (X : Particles Ω)
    (t : Time) (ω : Ω) (z w : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..(t : ℝ),
    covarianceDensity (stieltjes (fun i => X i (Real.toNNReal s) ω)) z w

/-- The two bracket densities are the mixed derivatives in (8.76)–(8.77).
A continuous finite-variation compensator specifies each bracket through its product. -/
def HasStieltjesBrackets {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (X : Particles Ω)
    (U : Time → Ω → ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, ∀ w ∈ upperHalfPlane,
    (∀ᵐ ω ∂P, ∀ t : Time, ∀ w' ∈ ({w, star w} : Set ℂ),
      IntervalIntegrable (fun s : ℝ =>
        covarianceDensity (stieltjes (fun i => X i (Real.toNNReal s) ω)) z w') volume 0 (t : ℝ)) ∧
    ComplexLocalMartingale P F
      (fun t ω => U t ω z * U t ω w - integratedCovariance X t ω z w) ∧
    ComplexLocalMartingale P F
      (fun t ω => U t ω z * star (U t ω w) - integratedCovariance X t ω z (star w))

def HolomorphicField (f : Time → ℂ → ℂ) : Prop :=
  ContinuousOn (fun q : Time × ℂ => f q.1 q.2) (univ ×ˢ upperHalfPlane) ∧
    ∀ t, DifferentiableOn ℂ (f t) upperHalfPlane

def BurgersEquation {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (β γ : ℝ) (X : Particles Ω)
    (U : Time → Ω → ℂ → ℂ) : Prop :=
  (∀ z ∈ upperHalfPlane, ComplexLocalMartingale P F (fun t ω => U t ω z)) ∧
  HasStieltjesBrackets P F X U ∧
  ∀ᵐ ω ∂P,
    HolomorphicField (fun t => U t ω) ∧
    HolomorphicField (fun t => shiftedStieltjes X γ t ω) ∧
    ∀ z ∈ upperHalfPlane, U 0 ω z = 0 ∧ ∀ t : Time,
      IntervalIntegrable (fun s : ℝ =>
        burgersDrift β (shiftedStieltjes X γ (Real.toNNReal s) ω) z) volume 0 (t : ℝ) ∧
      shiftedStieltjes X γ t ω z = shiftedStieltjes X γ 0 ω z + U t ω z +
        (∫ s in (0 : ℝ)..(t : ℝ), burgersDrift β (shiftedStieltjes X γ (Real.toNNReal s) ω) z)

def CoupledLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : ℕ → FiniteRow) (XN : ℕ → Particles Ω) (X : Particles Ω) (γ : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    (∀ i, TendstoLocallyUniformly (fun N (t : Time) => XN N i t ω)
      (fun t : Time => X i t ω) atTop) ∧
    (∀ t z, z ∈ upperHalfPlane →
      Tendsto (fun K => stieltjesPartial (fun i => X i t ω) K z) atTop
        (𝓝 (stieltjes (fun i => X i t ω) z))) ∧
    TendstoLocallyUniformlyOn
      (fun N (q : Time × ℂ) => finiteStieltjes (a N).labels (fun i => XN N i q.1 ω) q.2)
      (fun q : Time × ℂ => shiftedStieltjes X γ q.1 ω q.2) atTop
      (univ ×ˢ upperHalfPlane)

                                                                                  
def TheoremB : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ ρ p : ℝ)
    (x : ℤ → ℝ) (a : ℕ → FiniteRow) (b reciprocalLimit : ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p →
    BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) → RegularApproximation κ ρ p a x →
    AdmissibleLabelCutoff b a x →
    Tendsto (fun N => (a N).reciprocal b) atTop (𝓝 reciprocalLimit) →
    let γ := reciprocalLimit - limUnder atTop (labelReciprocal b x)
    (∀ b', AdmissibleLabelCutoff b' a x → HasReciprocalDiscrepancy b' a x γ) ∧
    (∃ XN : ℕ → Particles Ω, ∀ N,
      FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N) ∧
      StrongFor P B (XN N)) ∧
    ∃ X : Particles Ω, ∃ U : Time → Ω → ℂ → ℂ,
      RegularDysonSolution P F B β κ ρ p γ x X ∧ StrongFor P B X ∧
      (∀ Y : Particles Ω, RegularDysonSolution P F B β κ ρ p γ x Y →
        ∀ᵐ ω ∂P, ∀ i t, Y i t ω = X i t ω) ∧
      (∀ XN : ℕ → Particles Ω, (∀ N,
        FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N)) →
        CoupledLimit P a XN X γ) ∧
      BurgersEquation P F β γ X U

end
end InfiniteDyson
