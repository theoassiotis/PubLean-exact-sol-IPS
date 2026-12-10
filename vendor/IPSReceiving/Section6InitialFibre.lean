import Mathlib.Probability.ConditionalProbability
import InterlacingDiffusions.Kernel.MarkovInitialMixture

/-! Conditioning on a countable initial label, on the original measurable
space. The fibres of positive mass are the normalized restrictions. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ExactSolIPS.Reuse

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (label : Ω → ℕ)

/-- Use the original probability as a fallback on null fibres. -/
def section6InitialFibre : Kernel ℕ Ω :=
  ⟨fun k => if P (label ⁻¹' {k}) = 0 then P else P[|label ← k], measurable_of_countable _⟩

instance : IsMarkovKernel (section6InitialFibre P label) := by
  constructor
  intro k
  change IsProbabilityMeasure (if P (label ⁻¹' {k}) = 0 then P else P[|label ← k])
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

/-- The counting disintegration is valid on every measurable sample
space, including a completed Brownian product. -/
theorem section6InitialFibre_mixture (hLabel : Measurable label) :
    P = section6InitialFibre P label ∘ₘ P.map label := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_countable']
  have hTerm (k : ℕ) :
      (section6InitialFibre P label k) A * (P.map label) {k} = P ((label ⁻¹' {k}) ∩ A) := by
    rw [Measure.map_apply hLabel (measurableSet_singleton _)]
    by_cases h : P (label ⁻¹' {k}) = 0
    · rw [h, mul_zero]
      exact (measure_mono_null Set.inter_subset_left h).symm
    · change (if P (label ⁻¹' {k}) = 0 then P else P[|label ← k]) A * _ = _
      rw [ite_eq_right h, cond_mul_eq_inter (hLabel (measurableSet_singleton k))]
  simp_rw [hTerm]
  have hSets (k : ℕ) : MeasurableSet ((label ⁻¹' {k}) ∩ A) := (hLabel (measurableSet_singleton _)).inter hA
  have hDisjoint : Pairwise (fun i j : ℕ => Disjoint ((label ⁻¹' {i}) ∩ A) ((label ⁻¹' {j}) ∩ A)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hω hω' => hij ?_
    exact (Set.mem_singleton_iff.mp hω.1).symm.trans (Set.mem_singleton_iff.mp hω'.1)
  rw [← measure_iUnion hDisjoint hSets]
  congr 1
  ext ω
  simp

omit [IsProbabilityMeasure P] in
/-- Almost every initial label has positive probability, and its
conditional law sees only the corresponding initial event. -/
theorem section6InitialFibre_ae (hLabel : Measurable label) :
    ∀ᵐ k ∂P.map label, P (label ⁻¹' {k}) ≠ 0 ∧
      section6InitialFibre P label k = P[|label ← k] ∧
      ∀ᵐ ω ∂section6InitialFibre P label k, label ω = k := by
  have hMass : ∀ᵐ k ∂P.map label, P (label ⁻¹' {k}) ≠ 0 := by
    rw [ae_iff]
    have hUnion : {k | ¬ P (label ⁻¹' {k}) ≠ 0} =
        ⋃ (k : {k : ℕ // P (label ⁻¹' {k}) = 0}), ({k.val} : Set ℕ) := by ext k; simp
    rw [hUnion]
    exact measure_iUnion_null fun k => by
      rw [Measure.map_apply hLabel (measurableSet_singleton _)]
      exact k.property
  filter_upwards [hMass] with k hk
  have he : section6InitialFibre P label k = P[|label ← k] := ite_eq_right hk
  refine ⟨hk, he, ?_⟩
  rw [he, ProbabilityTheory.cond]
  exact Measure.ae_smul_measure (ae_restrict_mem (hLabel (measurableSet_singleton _))) _

end ExactSolIPS.Reuse
