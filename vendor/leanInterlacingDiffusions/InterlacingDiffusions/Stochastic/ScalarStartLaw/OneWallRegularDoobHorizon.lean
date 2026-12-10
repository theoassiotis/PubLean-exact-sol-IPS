module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonDoob
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! The continuous position law of an actual killed process under the
lower-observable Doob tilt. The physical carrier may be half-closed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

set_option backward.isDefEq.respectTransparency false in
/-- Coherent actual finite-horizon tilts yield one continuous law on the
ambient position paths. Its original live carrier is retained simultaneously
at all times, and its latent law is the given Doob semigroup. -/
theorem exists_continuousPositionLaw_of_killedDoob
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {S : Set E} (hS : IsLocallyClosed S) (z₀ : S)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hZ : StronglyAdapted ℱ Z)
    (hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun u => Z u ω) t)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ S)
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s))) :
    ∃ (ν : Measure C(ℝ≥0,E)) (F : ∀ n : ℕ, Ω → Segment E n),
      let Q (n : ℕ) := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0)
      let J (t : ℝ≥0) (f : C(ℝ≥0,E)) := observationIn z₀ id (f t)
      ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      (∀ n : ℕ, Measurable[ℱ (n : ℝ≥0)] (F n)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω →
        ∀ t : Iic (n : ℝ≥0), F n ω t = Z t ω) ∧
      (∀ n : ℕ, ν.map (restrict n) = (Q n).map (F n)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (J t f).val = f t) ∧
      ν.map (J 0) = P.map (liveCarrierPath z₀ Z 0) ∧
      ∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (J t)),
        (∀ s t, M.kernel s t = hTransform (K (t-s)) (η (t-s)) h) ∧
        HasNaturalMarkovProperty ν J hJ M := by
  have hSMeas : MeasurableSet S := by
    obtain ⟨U,V,hU,hV,rfl⟩ := hS
    exact hU.measurableSet.inter hV.measurableSet
  have hStop (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    simpa only [Set.compl_ofPred,not_le] using (ℱ.le t _ (hτ t)).compl
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω E (ℱ t) _ S hSMeas z₀ Z t (hZ t).measurable
  let Q (n : ℕ) := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0)
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) :=
    (nnrealKilledRandomInitialDoobMeasure_finite_laws P z₀ Z τ ℱ hStop hAdapt K
      hK₀ hKAdd h hh hPosFin η hη₀ hη hηAdd heigen hStep hAlive _).1
  have hAC (n : ℕ) : Q n ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv (n : ℕ) : ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η _ (hStop _)).mono
      (fun _ hω => hω _ le_rfl)
  have hCoherence (m n : ℕ) (hmn : m ≤ n) (A : Set Ω)
      (hA : MeasurableSet[ℱ (m : ℝ≥0)] A) : Q n A = Q m A :=
    nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hStop hAdapt K h hh hPosFin
      η hη hηAdd heigen hStep (m : ℝ≥0) (n : ℝ≥0) (Nat.cast_le.mpr hmn) A hA
  obtain ⟨ν,F,hν,hF,hFE,hLaw⟩ := exists_measure_of_consistent_surviving_horizons P ℱ Z τ
    hτ hNull (fun t => (hZ t).measurable) hCont Q hAC hSurv hCoherence
  let _ : IsProbabilityMeasure ν := hν
  have hFm (n : ℕ) : Measurable (F n) := (hF n).mono (ℱ.le _) le_rfl
  have hEq (n : ℕ) : ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = Z t ω := by
    filter_upwards [(hAC n).ae_le hFE,hSurv n] with ω he hs t
    exact he n hs t
  have hJ := canonicalJointDoobMarkov_of_horizons hS z₀ id continuous_id
    P ℱ Z Z (fun _ _ => rfl) τ hτ hZ hLive K hK₀ hKAdd h hh hPosFin
    η hη₀ hη hηAdd heigen hStep hAlive Q (fun _ => rfl) ν F hFm hLaw hEq
  exact ⟨ν,F,hν,hF,hFE,hLaw,hJ⟩

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
