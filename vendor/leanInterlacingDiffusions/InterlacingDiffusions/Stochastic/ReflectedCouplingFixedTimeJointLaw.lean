module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! The continuous physical path can visit a reflecting endpoint. Joint
Markov observations in an interior carrier require membership only at
each deterministic time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

theorem canonicalJointDoobMarkov_of_fixedTime_horizons
    {Ω E A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    {S : Set A} (hS : MeasurableSet S) (z₀ : S) (raw : E → A) (hRaw : Measurable raw)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → E) (Z : ℝ≥0 → Ω → A) (hRawZ : ∀ t ω, raw (W t ω) = Z t ω)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hZ : StronglyAdapted ℱ Z)
    (hLive : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ S)
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d * h z)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (ν : Measure C(ℝ≥0,E)) [IsProbabilityMeasure ν]
    (F : ∀ n, Ω → Segment E n) (hF : ∀ n, Measurable (F n))
    (hLaw : ∀ n : ℕ, ν.map (ContinuousPathHorizon.restrict n) =
      (nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0)).map (F n))
    (hEq : ∀ (n : ℕ), ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0),
      ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) :
    let J (t : ℝ≥0) (f : C(ℝ≥0,E)) := observationIn z₀ raw (f t)
    (∀ t : ℝ≥0, ∀ᵐ f ∂ν, (J t f).val = raw (f t)) ∧
    ν.map (J 0) = P.map (liveCarrierPath z₀ Z 0) ∧
    ∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (J t)),
      (∀ s t, M.kernel s t = hTransform (K (t-s)) (η (t-s)) h) ∧
      HasNaturalMarkovProperty ν J hJ M := by
  let Q (n : ℕ) := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0)
  have hStop (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hτ.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω A (ℱ t) _ S hS z₀ Z t (hZ t).measurable
  let J₀ (n : ℕ) (t : ℝ≥0) := liveCarrierPath z₀ Z (min t (n : ℝ≥0) : ℝ≥0)
  have hHorizon (n : ℕ) := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov P z₀ Z τ ℱ
    hStop hAdapt K hK₀ hKAdd h hh hPosFin η hη₀ hη hηAdd heigen hStep hAlive (n : ℝ≥0)
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := (hHorizon n).1
  have hPair (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
      ∀ᵐ ω ∂Q n, (J₀ n t ω).val = raw (F n ω ⟨t,ht⟩) := by
    have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η
      (n : ℝ≥0) (hStop n)
    have hAC : Q n ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hEq n,hAC.ae_le (hLive t),hSurv] with ω he hl hs
    have hm : Z (t : ℝ).toNNReal ω ∈ S := by
      simpa only [Real.toNNReal_coe] using hl (hs t ht)
    simp only [J₀,min_eq_left ht,he ⟨t,ht⟩,hRawZ,liveCarrierPath_coe_of_mem _ _ _ _ hm,
      Real.toNNReal_coe]
  obtain ⟨hFixed,hInit,hMarkov⟩ := naturalMarkov_physicalObservation_of_horizons ν Q F hF hLaw
    hS z₀ raw hRaw J₀ hPair (fun d => hTransform (K d) (η d) h)
    (fun n => (hHorizon n).2.2)
  exact ⟨hFixed,hInit.trans (hHorizon 0).2.1,hMarkov⟩

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
