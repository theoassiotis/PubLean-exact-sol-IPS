module

public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The random-start, finite-horizon version of the Markov-functions
argument. It consumes the genuine earlier-event killed law and the
normalized link at the original initial state. -/
theorem markovFunctions_randomKilledDoob_at_horizon {Ω E A : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {S : Set E}
    (P : Measure Ω) [IsProbabilityMeasure P] (fallback : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath fallback Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hTransition : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) fallback Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) fallback Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (U : ℝ≥0 → Kernel A A) (hU : ∀ d, IsMarkovKernel (U d))
    (hU₀ : U 0 = Kernel.id) (hUAdd : ∀ s t, U (s+t) = U t ∘ₖ U s)
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Λ : Kernel A S) [IsMarkovKernel Λ] (φ : S → A) (hφ : Measurable φ)
    (hsupport : ∀ x, ∀ᵐ z ∂Λ x, φ z = x)
    (hIntert : ∀ d, Λ ∘ₖ U d = hTransform (K d) (η d) h ∘ₖ Λ)
    (hInitial : P.map (liveCarrierPath fallback Z 0) = Λ ∘ₘ ν) (T : ℝ≥0) :
    let μ := nnrealKilledRandomInitialDoobMeasure P fallback Z τ h η T
    let X (t : ℝ≥0) (ω : Ω) := φ (liveCarrierPath fallback Z (min t T : ℝ≥0) ω)
    IsProbabilityMeasure μ ∧ μ.map (X 0) = ν ∧
      ∃ hX : ∀ t, StronglyMeasurable (X t),
        HasNaturalMarkovProperty μ X hX (MarkovTransitionFamily.ofStoppedSemigroup U hU hU₀ hUAdd T) := by
  intro μ X
  let Obs (t : ℝ≥0) := liveCarrierPath fallback Z (min t T : ℝ≥0)
  let H := hTransform_semigroup K η hh hPosFin hη hη₀ hηAdd hK₀ hKAdd heigen
  let Q := MarkovTransitionFamily.ofStoppedSemigroup (fun d => hTransform (K d) (η d) h)
    H.2.1 H.1 H.2.2 T
  let R := MarkovTransitionFamily.ofStoppedSemigroup U hU hU₀ hUAdd T
  have hData := nnrealKilledRandomInitialDoobMeasure_finite_laws P fallback Z τ ℱ hτ hAdapt K hK₀ hKAdd
    h hh hPosFin η hη₀ hη hηAdd heigen hTransition hAlive T
  have hProb : IsProbabilityMeasure μ := hData.1
  have hFDD : HasMarkovFiniteDimensionalLaws μ Obs (Λ ∘ₘ ν) Q := by
    rw [← hInitial]
    exact hData.2
  have hObs (t : ℝ≥0) : Measurable (Obs t) := (hAdapt _).mono (ℱ.le _) le_rfl
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) := (hφ.comp (hObs t)).stronglyMeasurable
  have hInt (s t : ℝ≥0) (_ : s ≤ t) : Λ ∘ₖ R.kernel s t = Q.kernel s t ∘ₖ Λ :=
    hIntert (min t T - min s T)
  obtain ⟨hInit,hMarkov⟩ := markovFunctions_process μ ν R Q Λ φ hφ hsupport hInt Obs hObs hX hFDD
  exact ⟨hProb,hInit,hX,hMarkov⟩

end InterlacingDiffusions
