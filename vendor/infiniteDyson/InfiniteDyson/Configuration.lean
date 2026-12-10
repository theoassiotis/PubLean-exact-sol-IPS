module

public import InfiniteDyson.Parameters
public import InfiniteDyson.Particles
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Configuration laws, convergence and factorial correlations, §1.2 and §2.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace InfiniteDyson

noncomputable section

structure Configuration where
  mass : Measure ℝ
  locallyFinite : IsLocallyFiniteMeasure mass
  integerOnCompacts : ∀ A : Set ℝ, MeasurableSet A → IsCompact (closure A) →
    ∃ n : ℕ, mass A = n

noncomputable def vagueTest (f : C_c(ℝ, ℝ)) (ξ : Configuration) : ℝ := ∫ x, f x ∂ξ.mass

instance : TopologicalSpace Configuration :=
  ⨅ f : C_c(ℝ, ℝ), TopologicalSpace.induced (vagueTest f) inferInstance

instance : MeasurableSpace Configuration := borel Configuration
instance : BorelSpace Configuration := ⟨rfl⟩

def Configuration.Simple (ξ : Configuration) : Prop := ∀ x : ℝ, ξ.mass {x} ≤ 1
def Configuration.Infinite (ξ : Configuration) : Prop := ξ.mass univ = ⊤
def Configuration.HasAtom (ξ : Configuration) (x : ℝ) : Prop := 0 < ξ.mass {x}

def Configuration.Cutoff (ξ : Configuration) (b : ℝ) : Prop :=
  0 < b ∧ ξ.mass {b} = 0 ∧ ξ.mass {-b} = 0

noncomputable def squareTail (ξ : Configuration) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℝ | b < |x|}, ENNReal.ofReal (x ^ 2)⁻¹ ∂ξ.mass

noncomputable def reciprocalPartial (ξ : Configuration) (b : ℝ) (R : ℕ) : ℝ :=
  ∫ x in {x : ℝ | b < |x| ∧ |x| ≤ R}, x⁻¹ ∂ξ.mass

def NaturalData {b : ℝ} (ξ : Configuration) (v : ExtendedInitial b) : Prop :=
  ξ.Cutoff b ∧ squareTail ξ b < ⊤ ∧ v.IsEmbedding ξ.mass v.gamma1 ∧
  Tendsto (reciprocalPartial ξ b) atTop (𝓝 v.gamma1)

def NaturalConfiguration (ξ : Configuration) : Prop :=
  ∃ b : ℝ, ∃ v : ExtendedInitial b, NaturalData ξ v

abbrev ConfigurationLaw := Measure (ℝ → Configuration)

def WeakLimit {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E] (l : Filter ι)
    (μ : ι → Measure E) (ν : Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun N => ∫ x, f x ∂μ N) l (𝓝 (∫ x, f x ∂ν))

def marginals (J : Finset ℝ) (P : ConfigurationLaw) : Measure (J → Configuration) :=
  P.map (fun x j => x j)

def MarginalsConverge {ι : Type*} (l : Filter ι) (S : Set ℝ)
    (P : ι → ConfigurationLaw) (Q : ConfigurationLaw) : Prop :=
  ∀ J : Finset ℝ, ↑J ⊆ S → WeakLimit l (fun N => marginals J (P N)) (marginals J Q)

def SameLawOn (S : Set ℝ) (P Q : ConfigurationLaw) : Prop :=
  ∀ J : Finset ℝ, ↑J ⊆ S → marginals J P = marginals J Q

def PushLaw (P : ConfigurationLaw) (θ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (Q : ConfigurationLaw) (S : Set ℝ) : Prop :=
  ∃ f : (ℝ → Configuration) → (ℝ → Configuration),
    Measurable f ∧
    (∀ᵐ x ∂P, ∀ t ∈ S, (f x t).mass = (x (θ t)).mass.map (φ t)) ∧
    SameLawOn S (P.map f) Q

abbrev CorrelationKernel := ℝ → ℝ → ℝ → ℝ → ℂ

noncomputable def SpaceTimeAtoms (J : Finset ℝ) (x : ℝ → Configuration) :=
  {a : (J × ℝ) × ℕ // (↑a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2}}

noncomputable def factorialCount (J : Finset ℝ) (x : ℝ → Configuration)
    (n : ℕ) (A : Set (Fin n → J × ℝ)) : ℝ≥0∞ := by
  classical
  exact ∑' e : Fin n ↪ SpaceTimeAtoms J x,
    if (fun i => (e i).val.1) ∈ A then 1 else 0

noncomputable def correlationDet (K : CorrelationKernel) (J : Finset ℝ)
    (n : ℕ) (u : Fin n → J × ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin n => K (u i).1 (u i).2 (u j).1 (u j).2)

noncomputable def spaceTimeReference (J : Finset ℝ) (n : ℕ) : Measure (Fin n → J × ℝ) :=
  Measure.pi (fun _ => (Measure.count : Measure J).prod volume)

def Determinantal (S : Set ℝ) (P : ConfigurationLaw) (K : CorrelationKernel) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ s ∈ S, ∀ t ∈ S,
    Measurable (fun p : ℝ × ℝ => K s p.1 t p.2) ∧
    ∀ C : Set (ℝ × ℝ), IsCompact C →
      ∃ M : ℝ, ∀ p ∈ C, ‖K s p.1 t p.2‖ ≤ M) ∧
  ∀ J : Finset ℝ, ↑J ⊆ S → ∀ n : ℕ,
    (∀ᵐ u ∂spaceTimeReference J n, (correlationDet K J n u).im = 0 ∧
      0 ≤ (correlationDet K J n u).re) ∧
    ∀ A : Set (Fin n → J × ℝ), MeasurableSet A →
      AEMeasurable (fun x => factorialCount J x n A) P ∧
      (∫⁻ x, factorialCount J x n A ∂P) =
        ∫⁻ u in A, ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n

abbrev ConfigurationPath := C(Time, Configuration)
abbrev ConfigurationPathLaw := Measure ConfigurationPath

def ContinuousVersion (P : ConfigurationLaw) (Q : ConfigurationPathLaw)
    (ξ : Configuration) : Prop :=
  IsProbabilityMeasure Q ∧
  (∀ᵐ x ∂Q, x 0 = ξ) ∧
  SameLawOn (Ioi 0) (Q.map (fun x t => x (Real.toNNReal t))) P

noncomputable def countingMeasure (I : Finset ℤ) (x : ℤ → ℝ) : Measure ℝ :=
  ∑ i ∈ I, Measure.dirac (x i)

def HasCardinality (ξ : Configuration) (n : ℕ) : Prop := ξ.mass univ = n

/-- Law of the finite SDE (1.1) for distinct initial atoms. The witness space is the
countable product of continuous Brownian path spaces. Only active labels enter the equation. -/
def FiniteSimpleDysonLaw (ξ : Configuration) (P : ConfigurationLaw) : Prop :=
  IsProbabilityMeasure P ∧ ξ.Simple ∧
  ∃ I : Finset ℤ, ∃ x : ℤ → ℝ,
    StrictMonoOn x (↑I : Set ℤ) ∧ ξ.mass = countingMeasure I x ∧
    ∃ μ : Measure (ℤ → C(Time, ℝ)), IsProbabilityMeasure μ ∧
    ∃ F : Filtration Time (inferInstance : MeasurableSpace (ℤ → C(Time, ℝ))),
    ∃ X : Particles (ℤ → C(Time, ℝ)), ∃ f : (ℤ → C(Time, ℝ)) → (ℝ → Configuration),
      BrownianFamily μ F (fun i t ω => ω i t) ∧
      FiniteDysonSolution μ F (fun i t ω => ω i t) 2 I x X ∧
      Measurable f ∧
      (∀ᵐ ω ∂μ, ∀ t : Time, (f ω t).mass = countingMeasure I (fun i => X i t ω)) ∧
      SameLawOn (Ici 0) (μ.map f) P

/-- Finite `β=2` law including the entrance from repeated atoms, Proposition 2.21. -/
def FiniteDysonLaw (ξ : Configuration) (P : ConfigurationLaw) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x 0 = ξ) ∧
  ∃ n : ℕ, HasCardinality ξ n ∧
    (ξ.Simple → FiniteSimpleDysonLaw ξ P) ∧
    (∃ ξN : ℕ → Configuration, ∃ PN : ℕ → ConfigurationLaw,
      (∀ N, HasCardinality (ξN N) n ∧ FiniteSimpleDysonLaw (ξN N) (PN N)) ∧
      Tendsto ξN atTop (𝓝 ξ)) ∧
    ∀ ξN : ℕ → Configuration, ∀ PN : ℕ → ConfigurationLaw,
      (∀ N, HasCardinality (ξN N) n ∧ FiniteSimpleDysonLaw (ξN N) (PN N)) →
      Tendsto ξN atTop (𝓝 ξ) → MarginalsConverge atTop (Ioi 0) PN P

end
end InfiniteDyson
