module

public import InterlacingDiffusions.Kernel.MultilevelReadoutComposition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBarrierClock

/-! Assemble the finite array conclusion from identified adjacent
joint dynamics and actual causal input maps. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Multilevel

open Stochastic.ScalarStartLaw

universe u
variable {Ω : Type*} [MeasurableSpace Ω]
variable {Row : ℕ → Type u} [∀ n, MeasurableSpace (Row n)]
variable [∀ n, TopologicalSpace (Row n)] [∀ n, MetrizableSpace (Row n)]
variable [∀ n, BorelSpace (Row n)]

/-- The two-level input to the array induction uses the actual latent
finite-dimensional law and the exact source intertwining. -/
structure AdjacentPairData (μ : Measure Ω) (X : ∀ n, ℝ≥0 → Ω → Row n)
    (P : ∀ n, MarkovTransitionFamily (Row n)) (n : ℕ)
    (link : Kernel (Row (n+1)) (Row n)) (J : Type*) [MeasurableSpace J] where
  obs : ℝ≥0 → Ω → J
  obs_measurable : ∀ t, Measurable (obs t)
  upper : J → Row (n+1)
  upper_measurable : Measurable upper
  upper_eq : ∀ t, upper ∘ obs t =ᵐ[μ] X (n+1) t
  lower : J → Row n
  lower_measurable : Measurable lower
  lower_eq : ∀ t, lower ∘ obs t =ᵐ[μ] X n t
  transition : MarkovTransitionFamily J
  jointLink : Kernel (Row (n+1)) J
  link_markov : IsMarkovKernel jointLink
  lower_link : jointLink.map lower = link
  support : ∀ x, ∀ᵐ z ∂jointLink x, upper z = x
  intertwining : ∀ s t, s ≤ t → jointLink ∘ₖ (P (n+1)).kernel s t =
    transition.kernel s t ∘ₖ jointLink
  law : HasMarkovFiniteDimensionalLaws μ obs (jointLink ∘ₘ μ.map (X (n+1) 0)) transition

variable [∀ n, SecondCountableTopology (Row n)]

theorem AdjacentPairData.readout
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (P : ∀ n, MarkovTransitionFamily (Row n)) (n : ℕ)
    (link : Kernel (Row (n+1)) (Row n)) {J : Type*} [MeasurableSpace J]
    (D : AdjacentPairData μ X P n link J) :
    HasNaturalMarkovProperty μ (X (n+1)) (hX (n+1)) (P (n+1)) ∧
    ∀ t, HasCondDistrib (X n t) (rowHistory X t (n+1))
      (link.comap (fun p : Iic t → Row (n+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) μ := by
  let _ : IsMarkovKernel D.jointLink := D.link_markov
  let _ : IsProbabilityMeasure (μ.map (X (n+1) 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX (n+1) 0).aemeasurable).mpr inferInstance
  obtain ⟨_,hM,hPost⟩ := linked_actual_rows_markov_and_history_posterior μ _ (P (n+1))
    D.transition D.jointLink D.upper D.upper_measurable D.lower D.lower_measurable
    D.support D.intertwining D.obs D.obs_measurable (X (n+1)) (hX (n+1)) (X n)
    (fun t => (hX n t).measurable) D.upper_eq D.lower_eq D.law
  rw [D.lower_link] at hPost
  exact ⟨hM,hPost⟩

set_option maxHeartbeats 1100000 in
/-- Equations (35)–(36) and the barrier clock, once the required
adjacent physical pair laws and causal readouts have been identified. -/
theorem gtArray_laws_of_identified_adjacent_pairs
    [∀ n, StandardBorelSpace (Row n)] [∀ n, Nonempty (Row n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, ℝ≥0 → Ω → Row n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (P : ∀ n, MarkovTransitionFamily (Row n))
    (link : ∀ n, Kernel (Row (n+1)) (Row n)) [∀ n, IsMarkovKernel (link n)]
    (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hBase : HasNaturalMarkovProperty μ (X 0) (hX 0) (P 0))
    (J : ℕ → Type*) [∀ n, MeasurableSpace (J n)]
    (pair : ∀ n < N, AdjacentPairData μ X P n (link n) (J n))
    (B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ (i : Σ j : Fin (N+1), Fin (j.val+1)) t, Measurable (B i.1.val i.2 t))
    (hDrivers : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t =>
      B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (hCausal : ∀ t, RowCausalMaps μ X (rowDriverHistory B t) t N)
    (raw : ∀ n, ℝ≥0 → Ω → Fin (n+1) → ℝ)
    (hContinuous : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, Continuous (fun t => raw n.val t ω))
    (hStrict : ∀ n : BarrierRow N, ∀ᵐ ω ∂μ, ∀ t, StrictMono (raw n.val t ω)) :
    (∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime raw N ω = ⊤) ∧
    (∀ n ≤ N, HasNaturalMarkovProperty μ (X n) (hX n) (P n)) ∧
    ∀ t, μ.map (fun ω => (X N t ω, lowerRowsAt X t N ω)) =
      ((P N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N := by
  have hAll (n : ℕ) (hn : n < N) := (pair n hn).readout μ X hX P n (link n)
  have hMarkov : ∀ n ≤ N, HasNaturalMarkovProperty μ (X n) (hX n) (P n) := by
    intro n hn
    cases n with
    | zero => exact hBase
    | succ n => exact (hAll n (Nat.lt_of_succ_le hn)).1
  have h₀ := congrArg (Measure.map (Prod.fst : Row N × LowerRows Row N → Row N)) hInit
  rw [Measure.map_map measurable_fst
      ((hX N 0).measurable.prodMk (measurable_lowerRowsAt X (fun n t => (hX n t).measurable) 0 N))] at h₀
  change μ.map (X N 0) = (ν ⊗ₘ lowerRowsLink link N).fst at h₀
  rw [Measure.fst_compProd] at h₀
  refine ⟨ae_gtFirstBarrierCollisionTime_eq_top raw N hContinuous hStrict,hMarkov,?_⟩
  intro t
  obtain ⟨hD,hDInd,hInitInd⟩ := rowDriverHistories_contract μ
    (fun ω => (X N 0 ω,lowerRowsAt X 0 N ω)) B t N (fun i j => (Measurable.of_eval fun s => hB ⟨i,j⟩ s).aemeasurable) hDrivers hInitialDrivers
  have hPost := lowerRows_hasCondDistrib_of_gibbs_and_rowCausalMaps μ X
    (fun n t => (hX n t).measurable) link t N ν hInit (rowDriverHistory B t) (hCausal t)
    hD hDInd hInitInd (fun n hn => (hAll n hn).2 t)
  exact map_array_eq_of_history_posterior_and_top_markov μ X link t N (P N) (hX N) ν
    h₀ (hMarkov N le_rfl) hPost

end InterlacingDiffusions.Multilevel
