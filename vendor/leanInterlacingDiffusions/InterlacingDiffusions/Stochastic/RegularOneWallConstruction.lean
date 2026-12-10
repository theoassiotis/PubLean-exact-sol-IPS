module

public import InterlacingDiffusions.Stochastic.CompactOneWallScaleConstruction
public import InterlacingDiffusions.Stochastic.OneWallRegularChartConsistency
public import InterlacingDiffusions.Stochastic.ScalarOneWallMaximal

/-! Original regular coefficients with (BC+) determine an actual
one-wall path without an additional YW modulus or Lipschitz drift
assumption. The coefficients are put in natural scale on each chart. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

theorem exists_scalarOneWallFamily_of_bcPlus_noYW
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {isLower : Bool} {wall : ℝ} (D : ScalarRegularEndpointLimits a b I wall)
    (E : ScalarOneWallExhaustion I isLower wall)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ n ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hGap : ∀ n ω, if isLower then ξ ω < E.cutoff n else E.cutoff n < ξ ω) :
    Nonempty (ScalarOneWallFamily P B hB ℱ hBa hind (fun x => Real.sqrt (2 * a x)) b E ξ) := by
  let A (n : ℕ) := Classical.choice (E.exists_twoRegularExtension_of_bcPlus R D n)
  have hEx (n : ℕ) : Nonempty (CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower (E.lower n) (E.upper n) ξ) := by
    obtain ⟨C⟩ := exists_compactScalarOneWallSolution_of_regular_chart hB ℱ hBa hind hnull
      (A n).regular isLower (E.lower n) (E.upper n) (E.lower_lt_upper n) ξ hξa (hξ n)
    have he : EqOn (fun z => Real.sqrt (2 * (A n).diffusion z)) (fun z => Real.sqrt (2 * a z))
        (Icc (E.lower n) (E.upper n)) := fun _ hz =>
      congrArg (fun d : ℝ => Real.sqrt (2 * d)) ((A n).diffusion_eq hz)
    exact ⟨C.congrCoefficients (hξ n) _ _ he (A n).drift_eq⟩
  let S (n : ℕ) := Classical.choice (hEx n)
  exact ⟨⟨hξ,hGap,S,fun n m hnm => compactScalarOneWall_nested_consistency_of_regular_chart hnm
    (A m) (S n) (S m) (hξ n) (hξ m)⟩⟩

theorem exists_scalarOneWallLifetime_of_bcPlus_noYW
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) {wall : ℝ} (D : ScalarRegularEndpointLimits a b I wall)
    (hWall : wall ∈ closure I)
    (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall)
    {x : ℝ} (hx : x ∈ insert wall I) :
    ∃ E : ScalarOneWallExhaustion I isLower wall,
      Nonempty (ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E
        (fun _ => x)) := by
  obtain ⟨E,hE⟩ := ScalarOneWallExhaustion.exists_for_initial R.isOpen R.ordConnected hWall hSide hx
  exact ⟨E,exists_scalarOneWallFamily_of_bcPlus_noYW hB ℱ hBa hind hnull R D E
    (fun _ => x) stronglyMeasurable_const (fun n _ => (hE n).1) (fun n _ => (hE n).2)⟩

end InterlacingDiffusions.Stochastic
