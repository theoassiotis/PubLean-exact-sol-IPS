module

public import InterlacingDiffusions.Stochastic.PositiveTimePathLaw
public import InterlacingDiffusions.Kernel.EntranceHistoryIntertwining
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! The continuous position laws of genuine Markov restarts are coherent
when their initial marginals form an entrance law. The resulting continuous
positive-time law has the prescribed full finite-dimensional laws at every
positive restart time. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- Two deterministic time shifts add, including for an inhomogeneous
transition family. -/
theorem entranceShiftTransitions_add {A : Type*} [MeasurableSpace A]
    (M : MarkovTransitionFamily A) (a b : ℝ≥0) :
    entranceShiftTransitions (entranceShiftTransitions M a) b = entranceShiftTransitions M (a+b) := by
  unfold entranceShiftTransitions
  congr 1
  funext s t
  simp only [add_assoc]

/-- A homogeneous elapsed-time transition family is unchanged by moving
the absolute time origin. -/
theorem entranceShiftTransitions_eq_of_elapsed_family {A : Type*} [MeasurableSpace A]
    (M : MarkovTransitionFamily A) (K : ℝ≥0 → Kernel A A)
    (hM : ∀ s t, M.kernel s t = K (t-s)) (a : ℝ≥0) :
    entranceShiftTransitions M a = M := by
  cases M with
  | mk kernel hMarkov hId hComp =>
    change ∀ s t, kernel s t = K (t-s) at hM
    unfold entranceShiftTransitions
    congr 1
    funext s t
    change kernel (a+s) (a+t) = kernel s t
    rw [hM (a+s) (a+t),hM s t,add_tsub_add_eq_tsub_left]

/-- Restrict the full chronological laws to a tail. Its new initial
measure is obtained by the actual first transition. -/
theorem hasMarkovFiniteDimensionalLaws_time_shift
    {Ω A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure A) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily A) (X : ℝ≥0 → Ω → A)
    (hX : ∀ t, StronglyMeasurable (X t)) (hFDD : HasMarkovFiniteDimensionalLaws P X ν M)
    (d : ℝ≥0) :
    HasMarkovFiniteDimensionalLaws P (fun t => X (d+t)) (M.kernel 0 d ∘ₘ ν)
      (entranceShiftTransitions M d) := by
  have hN := hasNaturalMarkovProperty_of_markovFDD P ν M X hX hFDD
  let Y (t : ℝ≥0) := X (d+t)
  have hY (t : ℝ≥0) : StronglyMeasurable (Y t) := hX _
  let F := Filtration.natural X hX
  let J := Filtration.natural Y hY
  have hJ (s : ℝ≥0) : J s ≤ F (d+s) := by
    rw [show J s = observationSpace (fun t : Iic s => Y t.val) from natural_eq_observationSpace Y hY s]
    apply observationSpace_le
    intro t
    have ht : d+t.val ≤ d+s := by
      simpa only [add_comm] using add_le_add_left (show t.val ≤ s from t.property) d
    exact ((Filtration.stronglyAdapted_natural hX (d+t.val)).mono
      (F.mono ht)).measurable
  have hInit : P.map (Y 0) = M.kernel 0 d ∘ₘ ν := by
    have h := natural_markov_future_law P M X hX hN 0 d bot_le univ MeasurableSet.univ
    simpa only [Y,add_zero,Measure.restrict_univ,hFDD.initial] using h
  apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ _ J Y
    (fun t => (Filtration.stronglyAdapted_natural hY t).measurable) hInit
  intro s t hst S hS
  have ht : d+s ≤ d+t := by simpa only [add_comm] using add_le_add_left hst d
  exact natural_markov_future_law P M X hX hN (d+s) (d+t)
    ht S (hJ s S hS)

/-- Time-homogeneous entrance consistency also includes zero elapsed
time, using the actual diagonal identity. -/
theorem IsKernelEntranceLaw.consistency_of_elapsed_family
    {A : Type*} [MeasurableSpace A] {K : ℝ≥0 → Kernel A A} {ν : ℝ≥0 → Measure A}
    (hν : IsKernelEntranceLaw K ν) (M : MarkovTransitionFamily A)
    (hM : ∀ s t, s ≤ t → M.kernel s t = K (t-s))
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) : M.kernel s t ∘ₘ ν s = ν t := by
  rcases eq_or_lt_of_le hst with rfl | ht
  · rw [M.identity,Measure.id_comp]
  · rw [hM _ _ hst,hν s (t-s) hs (tsub_pos_of_lt ht),add_tsub_cancel_of_le hst]

namespace Stochastic.PositiveTimePathLaw

/-- Restrict a positive-time path by first taking an earlier elapsed tail. -/
theorem restrict_eq_shift_restrict {E : Type*} [TopologicalSpace E]
    (s t : PositiveTime) (hst : s.val ≤ t.val)
    (p : C(PositiveTime,E)) : restrict t p = shift (t.val-s.val) (restrict s p) := by
  ext r
  simp only [restrict_apply,shift_apply]
  apply congrArg p
  apply Subtype.ext
  change t.val+r = s.val+(t.val-s.val+r)
  rw [← add_assoc,add_tsub_cancel_of_le hst]

variable {E A : Type*}
  [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

variable (obs : E → A) (hObs : Measurable obs)
  (M : MarkovTransitionFamily A) (η : ℝ≥0 → Measure A)
  (hη : ∀ t > 0, IsProbabilityMeasure (η t))
  (hCons : ∀ s t, 0 < s → s ≤ t → M.kernel s t ∘ₘ η s = η t)
  (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ n, 0 < a n)
  (μ : ℕ → Measure C(ℝ≥0,E)) [∀ n, IsProbabilityMeasure (μ n)]
  (hFDD : ∀ n, HasMarkovFiniteDimensionalLaws (μ n) (fun t p => obs (p t))
    (η (a n)) (entranceShiftTransitions M (a n)))

include hObs hη hCons hPos hFDD in
/-- Every restriction to a later positive time has the exact entrance
marginal and the absolute-time transition family at that time. -/
theorem shifted_restart_markovFDD (n : ℕ) (t : ℝ≥0) (ht : a n ≤ t) :
    HasMarkovFiniteDimensionalLaws ((μ n).map (shift (t-a n))) (fun r p => obs (p r))
      (η t) (entranceShiftTransitions M t) := by
  let : IsProbabilityMeasure (η (a n)) := hη _ (hPos n)
  have hm (r : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => obs (p r)) :=
    hObs.comp (ContinuousMap.measurable_eval r)
  have hs := hasMarkovFiniteDimensionalLaws_time_shift (μ n) (η (a n)) (entranceShiftTransitions M (a n))
    (fun r p => obs (p r)) (fun r => (hm r).stronglyMeasurable) (hFDD n) (t-a n)
  have hF : HasMarkovFiniteDimensionalLaws (μ n) (fun r p => obs (p (t-a n+r)))
      (η t) (entranceShiftTransitions M t) := by
    have hInit : (entranceShiftTransitions M (a n)).kernel 0 (t-a n) ∘ₘ η (a n) = η t := by
      simpa only [entranceShiftTransitions,add_zero,add_tsub_cancel_of_le ht] using
        hCons (a n) t (hPos n) ht
    rwa [hInit,entranceShiftTransitions_add,add_tsub_cancel_of_le ht] at hs
  exact HasMarkovFiniteDimensionalLaws.map_base (shift (t-a n)) (measurable_shift _)
    (fun r => hm _) hm (fun _ _ => rfl) hF

include hObs hη hCons hAnti hPos hFDD in
/-- The actual elapsed positive-time position laws agree on their overlaps.
The readout premise only asserts that each typed observation is the
literal physical position at its deterministic time. -/
theorem restart_measures_consistent
    (read : A → E) (hRead : Measurable read)
    (hReadout : ∀ n t, (fun p : C(ℝ≥0,E) => read (obs (p t))) =ᵐ[μ n] fun p => p t) :
    ∀ m n : ℕ, m ≤ n → (μ n).map (shift (a m-a n)) = μ m := by
  intro m n hmn
  let ν := (μ n).map (shift (a m-a n))
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shift _).aemeasurable).2 inferInstance
  have hm (t : ℝ≥0) : Measurable (fun p : C(ℝ≥0,E) => obs (p t)) :=
    hObs.comp (ContinuousMap.measurable_eval t)
  have hν (t : ℝ≥0) : (fun p : C(ℝ≥0,E) => read (obs (p t))) =ᵐ[ν] fun p => p t :=
    (ae_map_iff (measurable_shift _).aemeasurable
      (measurableSet_eq_fun (hRead.comp (hm t)) (ContinuousMap.measurable_eval t))).mpr
      (hReadout n (a m-a n+t))
  exact ContinuousPathHorizon.measure_eq_of_common_markovFDD_readout
    ν (μ m) (fun t p => obs (p t)) (fun t p => obs (p t)) hm hm read hRead hν (hReadout m)
    (η (a m)) (entranceShiftTransitions M (a m))
    (shifted_restart_markovFDD obs hObs M η hη hCons a hPos μ hFDD n (a m) (hAnti hmn)) (hFDD m)

variable [Nonempty E] [CompleteSpace E]

include hObs hη hCons hAnti hPos hFDD in
/-- Consistent actual continuous position restarts furnish one continuous
positive-time probability law, and the full latent Markov finite laws
hold from every positive time, not only the countable construction times. -/
theorem exists_continuous_positive_time_entrance (hLim : Tendsto a atTop (𝓝 0))
    (read : A → E) (hRead : Measurable read)
    (hReadout : ∀ n t, (fun p : C(ℝ≥0,E) => read (obs (p t))) =ᵐ[μ n] fun p => p t) :
    ∃ ν : Measure C(PositiveTime,E), IsProbabilityMeasure ν ∧
      (∀ n, ν.map (restrict ⟨a n,hPos n⟩) = μ n) ∧
      ∀ t : PositiveTime, HasMarkovFiniteDimensionalLaws (ν.map (restrict t))
        (fun r p => obs (p r)) (η t.val) (entranceShiftTransitions M t.val) := by
  have hCoherent := restart_measures_consistent obs hObs M η hη hCons a hAnti hPos μ hFDD read hRead hReadout
  obtain ⟨ν,hν,hTail⟩ := exists_measure_of_consistent_tails a hAnti hLim hPos μ hCoherent
  refine ⟨ν,hν,hTail,?_⟩
  intro t
  obtain ⟨n,hn⟩ := exists_restart_lt a hLim t
  rw [show restrict t = shift (t.val-a n) ∘ restrict ⟨a n,hPos n⟩ from
      funext (restrict_eq_shift_restrict ⟨a n,hPos n⟩ t hn.le),
    ← Measure.map_map (measurable_shift _) (measurable_restrict _),hTail n]
  exact shifted_restart_markovFDD obs hObs M η hη hCons a hPos μ hFDD n t.val hn.le

end Stochastic.PositiveTimePathLaw

end InterlacingDiffusions
