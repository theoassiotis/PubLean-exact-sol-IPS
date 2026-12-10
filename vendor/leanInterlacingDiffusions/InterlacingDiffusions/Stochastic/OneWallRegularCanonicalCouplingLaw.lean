module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER

/-! A single continuous law of the actual positions, individual pushes, and
independent original Brownian drivers at a regular reflecting wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic
open ContinuousPathHorizon

/-- Extend genuine coherent reflected horizons and inherit the original
equations, contact measures, and joint Brownian driver properties. -/
theorem exists_oneWallCanonicalReflectedLaw_of_horizons
    {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Fintype κ] [LT κ]
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall)
    (hPhysical : IsLocallyClosed (insert wall I))
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → (ι → ℝ) × (κ → ℝ))
    (L U : ℝ≥0 → Ω → ι → ℝ) (B : ι → ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : StronglyAdapted ℱ Z) (hL : StronglyAdapted ℱ L) (hU : StronglyAdapted ℱ U)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hZc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Z s ω) t)
    (hLUc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousOn (fun s => L s ω) (Iic t) ∧ ContinuousOn (fun s => U s ω) (Iic t))
    (hBc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => B i t ω))
    (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (hAC : ∀ n, Q n ≪ P)
    (hAlive : ∀ n : ℕ, ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hQ : ∀ m n : ℕ, m ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ (m : ℝ≥0)] A → Q n A = Q m A)
    (hB : ∀ (n : ℕ) i, IsBrownianReal (B i) (Q n))
    (hind : ∀ (n : ℕ) i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) (Q n))
    (hVec : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (fun i => B i t ω) - (fun i => B i s ω)) inferInstance)
      (ℱ s) (Q n))
    (hDrivers : ∀ n : ℕ, iIndepFun (fun i ω t => B i t ω) (Q n))
    (hLower : ∀ n : ℕ, IndepFun (fun ω t i => B i t ω) (fun ω t => (Z t ω).2) (Q n))
    (C : ∀ n : ℕ, ReflectedContactHorizon (Q n) (hB n) ℱ hBa (hind n) a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z (n : ℝ≥0))
    (hPush : ∀ n : ℕ, (C n).lowerPush = L ∧ (C n).upperPush = U)
    (hX : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I) :
    let W := reflectedPathValues Z L U B
    ∃ (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ))
      (F : ∀ n : ℕ, Ω → Segment (ReflectedPathValues ι κ) n)
      (hν : IsProbabilityMeasure ν),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,ReflectedPathValues ι κ) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,ReflectedPathValues ι κ)) =>
        (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,ReflectedPathValues ι κ) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) ∧
      (∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n)) := by
  intro W
  obtain ⟨ν,F,hν,hF,hPath,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons
    P ℱ Z L U B τ hτ hNull hZ hL hU hBa hZc hLUc hBc Q hAC hAlive hQ
  letI := hν
  have hFm (n : ℕ) : Measurable (F n) := (hF n).mono (ℱ.le _) le_rfl
  have hEq (n : ℕ) : ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω := by
    filter_upwards [(hAC n).ae_le hPath,hAlive n] with ω hω hωa t
    exact hω n hωa t
  have hDist (n : ℕ) : IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν :=
    ⟨(hFm n).aemeasurable,(measurable_restrict n).aemeasurable,(hLaw n).symm⟩
  have hW : StronglyAdapted ℱ W := reflectedPathValues_adapted hZ hL hU hBa
  exact ⟨ν,F,hν,
    hasCanonicalOneWallReflectedSDER_of_horizons R w D hPhysical ν Q F hFm hLaw
      Z L U B hEq hZ hL hU hBa hB hind C hPush hX,
    vector_increment_indep_canonicalFiltration_of_windows Q W F hEq hDist
      canonicalReflectedDriverVector ℱ hW hVec,
    iIndepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq canonicalReflectedDriver hDrivers,
    indepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq
      canonicalReflectedDriverVector canonicalReflectedLowerRow hLower,
    hF,hPath,hLaw⟩

end InterlacingDiffusions.Stochastic
