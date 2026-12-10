module

public import InterlacingDiffusions.Stochastic.PositiveTimeMarkovPathLaw
public import InterlacingDiffusions.Kernel.MarkovInitialMixture

/-! Conditional restart laws on continuous physical paths, retaining events
from the entire positive-time joint position history. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- A deterministic restart event can have subprobability mass. Scaling
the starting measure scales every chronological cylinder law. -/
theorem HasMarkovFiniteDimensionalLaws.smul_measure
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {Z : ℝ≥0 → Ω → A} {ν : Measure A} {M : MarkovTransitionFamily A}
    (h : HasMarkovFiniteDimensionalLaws μ Z ν M) (hZ : ∀ t, Measurable (Z t))
    (c : ℝ≥0∞) : HasMarkovFiniteDimensionalLaws (c • μ) Z (c • ν) M := by
  intro ts hs t ht U hU
  rw [Measure.restrict_smul,Measure.map_smul _ (hZ t).aemeasurable,
    Measure.comp_smul,h ts hs t ht U hU]

/-- A measurable path observation preserves chronological laws of any
finite measure whenever the coordinates factor through that observation. -/
theorem HasMarkovFiniteDimensionalLaws.map_measurable_readout
    {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} {M : MarkovTransitionFamily A}
    (F : Ω → Ω') (hF : Measurable F)
    (obs : ℝ≥0 → Ω' → A) (hObs : ∀ t, Measurable (obs t))
    (h : HasMarkovFiniteDimensionalLaws μ (fun t => obs t ∘ F) ν M) :
    HasMarkovFiniteDimensionalLaws (μ.map F) obs ν M := by
  have hObsAll : Measurable (fun p t => obs t p) := Measurable.of_eval hObs
  have hIdent : IdentDistrib (fun p t => obs t p) (fun ω t => obs t (F ω)) (μ.map F) μ :=
    ⟨hObsAll.aemeasurable,(hObsAll.comp hF).aemeasurable,Measure.map_map hObsAll hF⟩
  exact Stochastic.ScalarStartLaw.hasMarkovFiniteDimensionalLaws_of_identDistrib hObs
    (fun t => (hObs t).comp hF) hIdent h

section History

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

omit [MeasurableSpace Ω] [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] in
/-- The positive-time history is increasing, with time zero excluded. -/
theorem entranceHistorySpace_mono (Z : ℝ≥0 → Ω → A) :
    Monotone (entranceHistorySpace Z) := by
  intro s t hst
  apply observationSpace_le
  intro r
  exact measurable_observationSpace (fun q : Ioc (0 : ℝ≥0) t => Z q.val)
    ⟨r.val,r.property.1,r.property.2.trans hst⟩

/-- The single-time transition law keeps any event in the entire positive
past, including events that involve arbitrarily small observation times. -/
theorem entranceHistory_map_future_of_fdd
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (η : ℝ≥0 → Measure A) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (M : MarkovTransitionFamily A)
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z η M)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (C : Set Ω) (hC : MeasurableSet[entranceHistorySpace Z s] C) :
    (μ.restrict C).map (Z t) = M.kernel s t ∘ₘ ((μ.restrict C).map (Z s)) := by
  have hMk : HasEntranceHistoryMarkovProperty μ Z M := by
    apply entranceHistoryMarkov_of_shifted_natural_markov μ Z hZ M
    intro u hu
    let : IsProbabilityMeasure (η u) := hη u hu
    exact hasNaturalMarkovProperty_of_markovFDD μ (η u) (entranceShiftTransitions M u)
      (fun r => Z (u+r)) (fun r => hZ (u+r)) (hFDD u hu)
  classical
  ext D hD
  let f : A → ℝ := D.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hD
  have hbound (a : A) : ‖f a‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    by_cases ha : a ∈ D <;> simp [f,ha]
  have hfi : Integrable (fun ω => f (Z t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hZ t).measurable) 1 (fun ω => hbound _)
  have hcond := hMk s t hs hst f hf 1 hbound
  have hCE := setIntegral_condExp (entranceHistorySpace_le Z (fun t => (hZ t).measurable) s) hfi hC
  have hreal : (∫ a, f a ∂(μ.restrict C).map (Z t)) =
      ∫ a, f a ∂(M.kernel s t ∘ₘ ((μ.restrict C).map (Z s))) := by
    rw [integral_map_of_stronglyMeasurable (hZ t).measurable hf.stronglyMeasurable,
      markov_integral_measure_comp _ (M.kernel s t) f hf 1 hbound,
      integral_map_of_stronglyMeasurable (hZ s).measurable hf.stronglyMeasurable.integral_kernel]
    exact hCE.symm.trans (integral_congr_ae (ae_restrict_of_ae hcond))
  have he := congrArg ENNReal.ofReal hreal
  simpa only [f,integral_indicator hD,ofReal_setIntegral_one] using he

/-- After retaining an event in the entire past at a positive restart,
the full chronological laws use the restricted initial position measure. -/
theorem hasMarkovFiniteDimensionalLaws_restrict_entranceHistory
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (η : ℝ≥0 → Measure A) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (M : MarkovTransitionFamily A)
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z η M)
    (s : ℝ≥0) (hs : 0 < s) (C : Set Ω)
    (hC : MeasurableSet[entranceHistorySpace Z s] C) :
    HasMarkovFiniteDimensionalLaws (μ.restrict C) (fun t => Z (s+t))
      ((μ.restrict C).map (Z s)) (entranceShiftTransitions M s) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    ⟨fun t => entranceHistorySpace Z (s+t),
      fun _ _ huv => entranceHistorySpace_mono Z (add_le_add le_rfl huv),
      fun t => entranceHistorySpace_le Z (fun t => (hZ t).measurable) _⟩
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event _ _ _ F (fun t => Z (s+t))
    (fun t => measurable_entranceHistorySpace_current Z _ (hs.trans_le le_self_add))
    (by rw [add_zero])
  intro u v huv D hD
  have hs_u : s ≤ s+u := le_self_add
  have hC' : MeasurableSet[entranceHistorySpace Z (s+u)] C :=
    entranceHistorySpace_mono Z hs_u _ hC
  have hD' : MeasurableSet D := F.le u _ hD
  rw [Measure.restrict_restrict hD']
  exact entranceHistory_map_future_of_fdd μ Z hZ η hη M hFDD
    (hs.trans_le hs_u) (add_le_add le_rfl huv) _ (hD.inter hC')

end History

namespace Stochastic.ContinuousPathHorizon

/-- Equal latent chronological laws determine subprobability as well as
probability laws of continuous physical readouts. -/
theorem measure_eq_of_common_finite_markovFDD_readout
    {E A : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]
    (P Q : Measure C(ℝ≥0,E)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (Z Z' : ℝ≥0 → C(ℝ≥0,E) → A)
    (hZ : ∀ t, Measurable (Z t)) (hZ' : ∀ t, Measurable (Z' t))
    (read : A → E) (hRead : Measurable read)
    (hP : ∀ t, (fun f => read (Z t f)) =ᵐ[P] fun f => f t)
    (hQ : ∀ t, (fun f => read (Z' t f)) =ᵐ[Q] fun f => f t)
    (ν : Measure A) (M : MarkovTransitionFamily A)
    (hFDD : HasMarkovFiniteDimensionalLaws P Z ν M)
    (hFDD' : HasMarkovFiniteDimensionalLaws Q Z' ν M) : P = Q := by
  have hMass : P univ = Q univ := by
    calc P univ = (P.map (Z 0)) univ := by
           rw [Measure.map_apply (hZ 0) MeasurableSet.univ,preimage_univ]
      _ = (Q.map (Z' 0)) univ := by rw [hFDD.initial,hFDD'.initial]
      _ = Q univ := by rw [Measure.map_apply (hZ' 0) MeasurableSet.univ,preimage_univ]
  by_cases hzero : P univ = 0
  · exact (Measure.measure_univ_eq_zero.mp hzero).trans
      (Measure.measure_univ_eq_zero.mp (hMass.symm.trans hzero)).symm
  have htop : P univ ≠ ∞ := measure_ne_top _ _
  let c : ℝ≥0∞ := (P univ)⁻¹
  let : IsProbabilityMeasure (c • P) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.inv_mul_cancel hzero htop⟩
  let : IsProbabilityMeasure (c • Q) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,← hMass]; exact ENNReal.inv_mul_cancel hzero htop⟩
  have hEq := measure_eq_of_common_markovFDD_readout (c • P) (c • Q)
    Z Z' hZ hZ' read hRead
    (fun t => Measure.ae_smul_measure (hP t) c) (fun t => Measure.ae_smul_measure (hQ t) c)
    (c • ν) M (hFDD.smul_measure hZ c) (hFDD'.smul_measure hZ' c)
  have he := congrArg (fun R : Measure C(ℝ≥0,E) => P univ • R) hEq
  simpa only [smul_smul,c,ENNReal.mul_inv_cancel hzero htop,one_smul] using he

/-- A whole continuous restart given the past is a mixture of genuine
joint-state continuation laws against the past-restricted initial state.
The fixed-time readout hypotheses identify the physical paths of the
latent transition family. -/
theorem map_continuousRestart_restrict_of_entranceFDD
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (η : ℝ≥0 → Measure A) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (M : MarkovTransitionFamily A) (hFDD : HasEntranceFiniteDimensionalLaws μ Z η M)
    (s : ℝ≥0) (hs : 0 < s) (C : Set Ω) (hC : MeasurableSet[entranceHistorySpace Z s] C)
    (F : Ω → C(ℝ≥0,E)) (hF : Measurable F)
    (K : Kernel A C(ℝ≥0,E)) [IsMarkovKernel K]
    (obs : ℝ≥0 → C(ℝ≥0,E) → A) (hObs : ∀ t, Measurable (obs t))
    (read : A → E) (hRead : Measurable read)
    (hReconstruct : ∀ t, Z (s+t) =ᵐ[μ] obs t ∘ F)
    (hReadF : ∀ t, (fun p => read (obs t (F p))) =ᵐ[μ] fun p => F p t)
    (hRows : ∀ᵐ z ∂μ.map (Z s), HasMarkovFiniteDimensionalLaws (K z) obs (Measure.dirac z)
      (entranceShiftTransitions M s))
    (hReadK : ∀ᵐ z ∂μ.map (Z s), ∀ t, (fun p => read (obs t p)) =ᵐ[K z] fun p => p t) :
    (μ.restrict C).map F = K ∘ₘ ((μ.restrict C).map (Z s)) := by
  let ν := (μ.restrict C).map (Z s)
  have hν : ν ≤ μ.map (Z s) := Measure.map_mono (Measure.restrict_le_self) (hZ s).measurable
  have hR := hasMarkovFiniteDimensionalLaws_restrict_entranceHistory μ Z hZ η hη M hFDD s hs C hC
  have hRF : HasMarkovFiniteDimensionalLaws (μ.restrict C) (fun t => obs t ∘ F)
      ν (entranceShiftTransitions M s) :=
    hR.congr_observations (fun t => ae_restrict_of_ae (hReconstruct t))
  have hLeft := HasMarkovFiniteDimensionalLaws.map_measurable_readout F hF obs hObs hRF
  have hRight := hasMarkovFiniteDimensionalLaws_initialMixture ν K
    (Kernel.id : Kernel A A) obs hObs (entranceShiftTransitions M s)
    ((hRows.filter_mono (ae_mono hν)).mono fun z hz => by simpa only [Kernel.id_apply] using hz)
  rw [Measure.id_comp] at hRight
  have hL (t : ℝ≥0) : (fun p => read (obs t p)) =ᵐ[(μ.restrict C).map F] fun p => p t :=
    (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (hRead.comp (hObs t))
      (ContinuousMap.measurable_eval t))).mpr (ae_restrict_of_ae (hReadF t))
  have hRK (t : ℝ≥0) : (fun p => read (obs t p)) =ᵐ[K ∘ₘ ν] fun p => p t :=
    Measure.ae_comp_of_ae_ae
      (measurableSet_eq_fun (hRead.comp (hObs t)) (ContinuousMap.measurable_eval t))
      ((hReadK.filter_mono (ae_mono hν)).mono fun _ hz => hz t)
  exact measure_eq_of_common_finite_markovFDD_readout _ _ obs obs hObs hObs read hRead
    hL hRK ν (entranceShiftTransitions M s) hLeft hRight

end Stochastic.ContinuousPathHorizon

end InterlacingDiffusions
