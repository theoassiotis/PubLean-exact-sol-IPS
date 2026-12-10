module

public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalGeometry
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! The complete pair's Doob block semigroup on the same canonical
continuous probability space. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ContinuousPathHorizon

/-- Simultaneous membership in a locally closed carrier transfers across
the exact window laws. The whole compact path condition is measurable. -/
theorem ae_all_time_mem_locallyClosed_of_windows
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : Measure C(ℝ≥0,E)} (Q : ℕ → Measure Ω) (W : ℝ≥0 → Ω → E)
    (F : ∀ n, Ω → Segment E n)
    (hEq : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω)
    (hLaw : ∀ (n : ℕ), IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν)
    {A : Set E} (hA : IsLocallyClosed A)
    (hLive : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), W t ω ∈ A) :
    ∀ᵐ f ∂ν, ∀ t, f t ∈ A := by
  refine ae_all_time_mem_of_windows Q W F hEq hLaw ?_ hLive
  intro n
  obtain ⟨U,Z,hU,hZ,hA'⟩ := hA
  letI : CompactSpace (Iic (n : ℝ≥0)) := isCompact_iff_compactSpace.mp (isCompact_horizon n)
  rw [hA']
  have he : {f : Segment E n | MapsTo f univ (U ∩ Z)} =
      {f : Segment E n | MapsTo f univ U} ∩ {f : Segment E n | MapsTo f univ Z} := by
    ext f
    exact ⟨fun hf => ⟨fun _ ht => (hf ht).1,fun _ ht => (hf ht).2⟩,
      fun hf _ ht => ⟨hf.1 ht,hf.2 ht⟩⟩
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).measurableSet.inter
    (ContinuousMap.isClosed_setOfPred_mapsTo hZ univ).measurableSet

/-- Exact joint initial law and Doob block transitions on a continuous
canonical path law realizing the genuine earlier-event killed process. -/
theorem canonicalJointDoobMarkov_of_horizons
    {Ω E A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    {S : Set A} (hS : IsLocallyClosed S) (z₀ : S) (raw : E → A) (hRaw : Continuous raw)
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → E) (Z : ℝ≥0 → Ω → A) (hRawZ : ∀ t ω, raw (W t ω) = Z t ω)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hZ : StronglyAdapted ℱ Z)
    (hLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ S)
    (K : ℝ≥0 → Kernel S S) [∀ d, IsSFiniteKernel (K d)]
    (hK₀ : K 0 = Kernel.id) (hKAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (hStep : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)))
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (Q : ℕ → Measure Ω)
    (hQ : ∀ n : ℕ, Q n = nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η (n : ℝ≥0))
    (ν : Measure C(ℝ≥0,E)) [IsProbabilityMeasure ν]
    (F : ∀ n, Ω → Segment E n) (hF : ∀ n, Measurable (F n))
    (hLaw : ∀ n, ν.map (ContinuousPathHorizon.restrict n) = (Q n).map (F n))
    (hEq : ∀ (n : ℕ), ∀ᵐ ω ∂Q n, ∀ t : Iic (n : ℝ≥0), F n ω t = W t ω) :
    let J (t : ℝ≥0) (f : C(ℝ≥0,E)) := observationIn z₀ raw (f t)
    (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (J t f).val = raw (f t)) ∧
    ν.map (J 0) = P.map (liveCarrierPath z₀ Z 0) ∧
    ∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (J t)),
      (∀ s t, M.kernel s t = hTransform (K (t-s)) (η (t-s)) h) ∧
      HasNaturalMarkovProperty ν J hJ M := by
  intro J
  have hSMeas : MeasurableSet S := by
    obtain ⟨U,Z,hU,hZ,rfl⟩ := hS
    exact hU.measurableSet.inter hZ.measurableSet
  have hStop (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    simpa only [Set.compl_ofPred,not_le] using (ℱ.le t _ (hτ t)).compl
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω A (ℱ t) _ S hSMeas z₀ Z t (hZ t).measurable
  let J₀ (n : ℕ) (t : ℝ≥0) (ω : Ω) := liveCarrierPath z₀ Z (min t (n:ℝ≥0) : ℝ≥0) ω
  have hhorizon (n : ℕ) := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov P z₀ Z τ ℱ
    hStop hAdapt K hK₀ hKAdd h hh hPosFin η hη₀ hη hηAdd heigen hStep hAlive (n:ℝ≥0)
  have hHorizon (n : ℕ) :
      IsProbabilityMeasure (Q n) ∧ (Q n).map (J₀ n 0) = P.map (liveCarrierPath z₀ Z 0) ∧
      ∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (J₀ n t)),
        (∀ s t, M.kernel s t = hTransform (K (min t (n:ℝ≥0)-min s (n:ℝ≥0)))
          (η (min t (n:ℝ≥0)-min s (n:ℝ≥0))) h) ∧
        HasNaturalMarkovProperty (Q n) (J₀ n) hJ M := by
    rw [hQ n]
    exact hhorizon n
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := (hHorizon n).1
  have hSurv (n : ℕ) : ∀ᵐ ω ∂Q n, ((n : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
    rw [hQ n]
    exact (ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η _ (hStop _)).mono
      fun _ hs => hs _ le_rfl
  have hAC (n : ℕ) : Q n ≪ P := by
    rw [hQ n]
    exact withDensity_absolutelyContinuous _ _
  have hOn (n : ℕ) : ∀ᵐ ω ∂Q n, ∀ t ≤ (n : ℝ≥0), Z t ω ∈ S := by
    filter_upwards [(hAC n).ae_le hLive,hSurv n] with ω hL hs t ht
    exact hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  have hPair (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
      ∀ᵐ ω ∂Q n, (J₀ n t ω).val = raw (F n ω ⟨t,ht⟩) := by
    filter_upwards [hEq n,hOn n] with ω he ho
    have hm : Z (t:ℝ).toNNReal ω ∈ S := by simpa only [Real.toNNReal_coe] using ho t ht
    simp only [J₀,min_eq_left ht,he ⟨t,ht⟩,hRawZ,liveCarrierPath_coe_of_mem _ _ _ _ hm,Real.toNNReal_coe]
  obtain ⟨_,hInit,hMarkov⟩ := naturalMarkov_physicalObservation_of_horizons ν Q F hF hLaw
    hSMeas z₀ raw hRaw.measurable J₀ hPair (fun d => hTransform (K d) (η d) h)
    (fun n => (hHorizon n).2.2)
  have hDist (n : ℕ) : IdentDistrib (F n) (ContinuousPathHorizon.restrict n) (Q n) ν :=
    ⟨(hF n).aemeasurable,(measurable_restrict n).aemeasurable,(hLaw n).symm⟩
  have hAll : ∀ᵐ f ∂ν, ∀ t, raw (f t) ∈ S := by
    apply ae_all_time_mem_locallyClosed_of_windows Q W F hEq hDist (hS.preimage hRaw)
    intro n
    filter_upwards [hOn n] with ω hL t ht
    change raw (W t ω) ∈ S
    rw [hRawZ t ω]
    exact hL t ht
  exact ⟨hAll.mono fun _ hL t => observationIn_coe_of_mem z₀ raw _ (hL t),
    hInit.trans (hHorizon 0).2.1,hMarkov⟩

end InterlacingDiffusions.Stochastic.ContinuousPathHorizon
