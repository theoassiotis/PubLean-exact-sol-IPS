module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltConsistency
public import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! The actual earlier-event killed transition gives the full pair's
natural-filtration Doob Markov law, retaining its random initial law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- Apply the live-carrier observation at a fixed time also in a smaller
measurable space, using only that time's adapted observation. -/
theorem liveCarrierPath_measurable_at {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {S : Set E} (hS : MeasurableSet S) (z₀ : S) (Z : ℝ≥0 → Ω → E) (t : ℝ≥0)
    (ht : Measurable (Z t)) : Measurable (liveCarrierPath z₀ Z t) := by
  classical
  let U := fun _ : ℝ≥0 => Z t
  have h := liveCarrierPath_measurable hS z₀ U (fun _ => ht) (t : ℝ)
  have he : liveCarrierPath z₀ U t = liveCarrierPath z₀ Z t := by
    funext ω
    by_cases hm : Z t ω ∈ S
    · have hm' : Z (t:ℝ).toNNReal ω ∈ S := by simpa only [Real.toNNReal_coe] using hm
      apply Subtype.ext
      rw [liveCarrierPath_coe_of_mem z₀ U t ω hm,liveCarrierPath_coe_of_mem z₀ Z t ω hm',
        Real.toNNReal_coe]
    · have hm' : Z (t:ℝ).toNNReal ω ∉ S := by simpa only [Real.toNNReal_coe] using hm
      unfold liveCarrierPath
      rw [dite_eq_right hm,dite_eq_right hm']
  exact he ▸ h

/-- The joint, rather than projected, h-transformed process has the actual
natural Markov property through the chosen horizon. -/
theorem nnrealKilledRandomInitialDoobMeasure_joint_natural_markov
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {S : Set E}
    (P : Measure Ω) [IsProbabilityMeasure P] (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hAdapt : ∀ u : ℝ≥0, Measurable[ℱ u] (liveCarrierPath z₀ Z u))
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω) (T : ℝ≥0) :
    let Q := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T
    let Obs (t : ℝ≥0) := liveCarrierPath z₀ Z (min t T : ℝ≥0)
    let U (d : ℝ≥0) := hTransform (K d) (η d) h
    IsProbabilityMeasure Q ∧ Q.map (Obs 0) = P.map (liveCarrierPath z₀ Z 0) ∧
    ∃ (M : MarkovTransitionFamily S) (hO : ∀ t, StronglyMeasurable (Obs t)),
      (∀ s t, M.kernel s t = U (min t T-min s T)) ∧ HasNaturalMarkovProperty Q Obs hO M := by
  intro Q Obs U
  have hP (u : ℝ≥0) : Measurable (liveCarrierPath z₀ Z u) := (hAdapt u).mono (ℱ.le u) le_rfl
  have hO (t : ℝ≥0) : StronglyMeasurable (Obs t) := (hP (min t T)).stronglyMeasurable
  obtain ⟨hQ,hFDD⟩ := nnrealKilledRandomInitialDoobMeasure_finite_laws P z₀ Z τ ℱ hτ hAdapt K
    hK₀ hKAdd h hh hPosFin η hη₀ hη hηAdd heigen hStep hAlive T
  let _ : IsProbabilityMeasure Q := hQ
  let _ : IsProbabilityMeasure (P.map (liveCarrierPath z₀ Z 0)) := by
    have hm : Measurable (liveCarrierPath z₀ Z 0) := by simpa only [NNReal.coe_zero] using hP 0
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hInitial := nnrealKilledRandomInitialDoobMeasure_initial_map P z₀ Z τ ℱ hτ hAdapt K
    h hh hPosFin η hη hηAdd heigen hStep hη₀ hAlive T
  let H := hTransform_semigroup K η hh hPosFin hη hη₀ hηAdd hK₀ hKAdd heigen
  let M := MarkovTransitionFamily.ofStoppedSemigroup U H.2.1 H.1 H.2.2 T
  refine ⟨hQ,?_,M,hO,fun _ _ => rfl,?_⟩
  · change Q.map (liveCarrierPath z₀ Z ((min (0 : ℝ≥0) T : ℝ≥0) : ℝ)) = _
    have ht : (0 : ℝ≥0) ≤ T := bot_le
    have hmin : min (0 : ℝ≥0) T = 0 := min_eq_left ht
    rw [hmin,NNReal.coe_zero]
    exact hInitial
  · exact hasNaturalMarkovProperty_of_markovFDD Q (P.map (liveCarrierPath z₀ Z 0)) M Obs hO hFDD

end InterlacingDiffusions
