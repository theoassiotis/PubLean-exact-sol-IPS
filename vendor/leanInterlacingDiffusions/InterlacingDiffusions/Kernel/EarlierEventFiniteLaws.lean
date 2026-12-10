module

public import InterlacingDiffusions.Kernel.MarkovFunctionsFinite
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

private theorem markovTimePairs_snoc (s r : ℝ≥0) (ts : List ℝ≥0) :
    markovTimePairs s (ts ++ [r]) = markovTimePairs s ts ++ [(markovLastTime s ts,r)] := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,markovTimePairs,markovLastTime,ih]

private theorem markovLastTime_snoc (s r : ℝ≥0) (ts : List ℝ≥0) :
    markovLastTime s (ts ++ [r]) = r := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => exact ih t

private theorem observedChain_snoc {E ι : Type*} [MeasurableSpace E]
    (K : ι → Kernel E E) [∀ i, IsSFiniteKernel (K i)] (w : ι → E → ℝ≥0)
    (i : ι) (is : List ι) :
    observedChain K w (is ++ [i]) = observedKernel (K i) (w i) ∘ₖ observedChain K w is := by
  induction is with
  | nil => simp only [List.nil_append,observedChain,Kernel.id_comp,Kernel.comp_id]
  | cons j js ih => simp only [List.cons_append,observedChain,ih,Kernel.comp_assoc]

private theorem observedKernel_indicator_eq_withDensity {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsSFiniteKernel K] (B : Set E) :
    observedKernel K (B.indicator (fun _ => 1)) =
      K.withDensity (fun _ => B.indicator (fun _ => 1)) := by
  unfold observedKernel
  congr 1
  funext a x
  by_cases hx : x ∈ B <;> simp [hx]

private theorem observedKernel_indicator_comp_eq_restrict {E : Type*} [MeasurableSpace E]
    (K : Kernel E E) [IsSFiniteKernel K] (μ : Measure E) (B : Set E) (hB : MeasurableSet B) :
    observedKernel K (B.indicator (fun _ => 1)) ∘ₘ μ = (K ∘ₘ μ).restrict B := by
  rw [observedKernel_indicator_eq_withDensity,
    ← Measure.withDensity_comp (measurable_const.indicator hB)]
  change (K ∘ₘ μ).withDensity (B.indicator 1) = _
  exact withDensity_indicator_one hB

private theorem observedKernel_indicator_comp_right {E : Type*} [MeasurableSpace E]
    (K J : Kernel E E) [IsSFiniteKernel K] [IsSFiniteKernel J] (B : Set E) (hB : MeasurableSet B) :
    observedKernel (K ∘ₖ J) (B.indicator (fun _ => 1)) =
      observedKernel K (B.indicator (fun _ => 1)) ∘ₖ J := by
  simp only [observedKernel_indicator_eq_withDensity]
  exact Kernel.withDensity_comp_right (measurable_const.indicator hB)

private theorem markovCylinder_event_of_adapted {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → E) (hZ : ∀ t : ℝ≥0, Measurable[ℱ t] (Z t))
    (ts : List ℝ≥0) (s : ℝ≥0) (hts : ∀ r ∈ ts, r ≤ s)
    (U : ℝ≥0 → Set E) (hU : ∀ r, MeasurableSet (U r)) :
    MeasurableSet[ℱ s] (markovCylinder Z ts U) := by
  induction ts with
  | nil =>
      have h : markovCylinder Z [] U = univ := by ext ω; simp [markovCylinder]
      rw [h]
      exact MeasurableSet.univ
  | cons r rs ih =>
      have h : markovCylinder Z (r::rs) U = (Z r ⁻¹' U r) ∩ markovCylinder Z rs U := by
        ext ω
        simp only [markovCylinder,mem_ofPred_eq,mem_inter_iff,mem_preimage,List.mem_cons]
        constructor
        · intro H
          exact ⟨H r (Or.inl rfl),fun q hq => H q (Or.inr hq)⟩
        · intro H q hq
          rcases hq with rfl | hq
          · exact H.1
          · exact H.2 q hq
      rw [h]
      exact (ℱ.mono (hts r (by simp)) _ (hZ r (hU r))).inter
        (ih fun q hq => hts q (List.mem_cons_of_mem r hq))

/-- The earlier-event transition identity implies the exact joint
finite-dimensional laws used by the generic Markov-functions theorem. -/
theorem hasMarkovFiniteDimensionalLaws_of_earlier_event {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) (P : MarkovTransitionFamily E)
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E)
    (hZ : ∀ t : ℝ≥0, Measurable[ℱ t] (Z t)) (hInit : μ.map (Z 0) = ν)
    (hTransition : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (μ.restrict A).map (Z t) = P.kernel s t ∘ₘ (μ.restrict A).map (Z s)) :
    HasMarkovFiniteDimensionalLaws μ Z ν P := by
  intro ts hs
  induction ts using List.reverseRecOn with
  | nil =>
      intro t hts U hU
      have hC : markovCylinder Z [] U = univ := by ext ω; simp [markovCylinder]
      rw [hC,hTransition 0 t bot_le univ MeasurableSet.univ,Measure.restrict_univ,hInit]
      simp only [markovFiniteObservationKernel,markovLastTime,markovTimePairs,observedChain,Kernel.comp_id]
  | append_singleton ts r ih =>
      intro t hts U hU
      have hr : r ≤ t := hts r (by simp)
      have hs' : ts.Pairwise (· ≤ ·) := (List.pairwise_append.mp hs).1
      have hEarlier : ∀ u ∈ ts, u ≤ r := fun u hu => (List.pairwise_append.mp hs).2.2 u hu r (by simp)
      let C := markovCylinder Z ts U
      have hC : MeasurableSet[ℱ r] C := markovCylinder_event_of_adapted ℱ Z hZ ts r hEarlier U hU
      have hB : MeasurableSet[ℱ r] (Z r ⁻¹' U r) := hZ r (hU r)
      have hmB : MeasurableSet (Z r ⁻¹' U r) := ℱ.le r _ hB
      have he : markovCylinder Z (ts ++ [r]) U = (Z r ⁻¹' U r) ∩ C := by
        ext ω
        simp only [C,markovCylinder,mem_ofPred_eq,mem_inter_iff,mem_preimage,List.mem_append,
          List.mem_singleton]
        constructor
        · intro H
          exact ⟨H r (Or.inr rfl), fun u hu => H u (Or.inl hu)⟩
        · intro H u hu
          rcases hu with hu | rfl
          · exact H.2 _ hu
          · exact H.1
      rw [he,hTransition r t hr _ (hB.inter hC),← Measure.restrict_restrict hmB,
        ← Measure.restrict_map ((hZ r).mono (ℱ.le r) le_rfl) (hU r),ih hs' r hEarlier U hU,
        ← observedKernel_indicator_comp_eq_restrict _ _ _ (hU r)]
      simp only [markovFiniteObservationKernel,markovTimePairs_snoc,markovLastTime_snoc,observedChain_snoc]
      rw [observedKernel_indicator_comp_right _ _ _ (hU r)]
      simp only [← Measure.comp_assoc]

/-- Turn a genuine Markov semigroup into the transition family for a
path observed up to a fixed horizon. -/
def MarkovTransitionFamily.ofStoppedSemigroup {E : Type*} [MeasurableSpace E]
    (Q : ℝ≥0 → Kernel E E) (hMarkov : ∀ u, IsMarkovKernel (Q u))
    (hId : Q 0 = Kernel.id) (hAdd : ∀ s t, Q (s+t) = Q t ∘ₖ Q s) (T : ℝ≥0) :
    MarkovTransitionFamily E where
  kernel s t := Q (min t T - min s T)
  markov _ _ := hMarkov _
  identity _ := by simp only [tsub_self,hId]
  composition s t u hst htu := by
    rw [← hAdd,add_comm,tsub_add_tsub_cancel (min_le_min htu le_rfl) (min_le_min hst le_rfl)]

end InterlacingDiffusions
