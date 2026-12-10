module

public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport
public import Mathlib.Probability.IdentDistrib

/-! The full evaluation law transfers simultaneous support of continuous
sample paths, including strict chamber membership. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure Ω'}
  {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω' → E} {S : Set E}

/-- The whole evaluation law of continuous versions transfers open-state
membership simultaneously at every time. The compact-horizon test also
detects isolated boundary contacts between evaluations. -/
theorem ae_forall_mem_open_of_identDistrib [PseudoMetricSpace E] [BorelSpace E]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    (hS : IsOpen S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  have hHorizon (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (n : ℝ≥0), X t ω ∈ S := by
    let T := Iic (n : ℝ≥0)
    let : Nonempty T := ⟨⟨(0 : ℝ≥0),show (0 : ℝ≥0) ≤ (n : ℝ≥0) from bot_le⟩⟩
    have hT : Icc (0 : ℝ≥0) (n : ℝ≥0) = T := by
      ext t
      exact ⟨fun ht => ht.2,fun ht => ⟨zero_le,ht⟩⟩
    let : CompactSpace T := isCompact_iff_compactSpace.mp (hT ▸ isCompact_Icc)
    obtain ⟨d,hd⟩ := exists_dense_seq T
    let sample (f : ℝ≥0 → E) (k : ℕ) := f (d k)
    have hSample : Measurable sample := Measurable.of_eval fun k => measurable_pi_apply (d k).val
    exact ae_forall_mem_open_of_dense_evaluation_law P Q
      (fun t : T => X t) (fun t : T => Y t) (fun t => hX t) (fun t => hY t)
      (hXC.mono fun _ hc => hc.comp continuous_subtype_val)
      (hYC.mono fun _ hc => hc.comp continuous_subtype_val)
      d hd (h.comp hSample).map_eq hS (hYS.mono fun _ hs t => hs t)
  filter_upwards [ae_all_iff.mpr hHorizon] with ω hω t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n ⟨t,hn⟩

/-- Closed-state membership is recovered by continuity from countably many
dense evaluation times. -/
theorem ae_forall_mem_closed_of_identDistrib [TopologicalSpace E] [BorelSpace E]
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    (hS : IsClosed S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  obtain ⟨d,hd⟩ := exists_dense_seq ℝ≥0
  have hdX (k : ℕ) : ∀ᵐ ω ∂P, X (d k) ω ∈ S :=
    (h.comp (measurable_pi_apply (d k))).symm.ae_mem_snd hS.measurableSet
      (hYS.mono fun _ hs => hs (d k))
  filter_upwards [hXC,ae_all_iff.mpr hdX] with ω hc hω t
  have hRange : range d ⊆ (fun u => X u ω) ⁻¹' S := by
    rintro _ ⟨k,rfl⟩
    exact hω k
  exact closure_minimal hRange (hS.preimage hc) (hd t)

/-- A locally closed state condition transfers by recovering its open and
closed parts on one event. -/
theorem ae_forall_mem_locallyClosed_of_identDistrib [PseudoMetricSpace E] [BorelSpace E]
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYC : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q)
    (hS : IsLocallyClosed S) (hYS : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, X t ω ∈ S := by
  obtain ⟨U,C,hU,hC,rfl⟩ := hS
  have hOpen := ae_forall_mem_open_of_identDistrib hX hY hXC hYC h hU
    (hYS.mono fun _ hs t => (hs t).1)
  have hClosed := ae_forall_mem_closed_of_identDistrib hXC h hC
    (hYS.mono fun _ hs t => (hs t).2)
  exact (hOpen.and hClosed).mono fun _ hs t => ⟨hs.1 t,hs.2 t⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
