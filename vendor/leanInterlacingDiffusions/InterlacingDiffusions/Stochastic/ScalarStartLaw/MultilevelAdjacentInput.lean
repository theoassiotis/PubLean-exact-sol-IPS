module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelReferenceInduction

/-! The exact adjacent input on the original basis, derived from the
initial Gibbs product and the completed lower row's own causal readout. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ} {n : ℕ}
  (z : GTInteriorRow I n) (hI : IsOpen I)

include hI in
theorem measurable_gtObservePath (t : ℝ≥0) :
    Measurable (fun f : GTPhysicalPath n => observationIn z id (f t)) :=
  (measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet z measurable_id).comp
    (ContinuousMap.measurable_eval t)

omit [IsProbabilityMeasure μ] in
theorem GTLiveReferenceRow.observePath_eq (L : GTLiveReferenceRow μ ℱ n) :
    ∀ᵐ ω ∂μ, ∀ t, observationIn z id (L.continuousPath ω t) = L.observe z t ω :=
  L.continuousPath_eq.mono fun _ h t => congrArg (observationIn z id) (h t)

theorem GTLiveReferenceRow.observePath_markov (L : GTLiveReferenceRow μ ℱ n)
    (K : MarkovTransitionFamily (GTInteriorRow I n))
    (hMarkov : HasNaturalMarkovProperty μ (L.observe z) (L.observe_measurable hI z) K) :
    HasNaturalMarkovProperty (μ.map L.continuousPath)
      (fun t f => observationIn z id (f t))
      (fun t => (measurable_gtObservePath z hI t).stronglyMeasurable) K := by
  let read (p : GTPhysicalPath n) (t : ℝ≥0) := observationIn z id (p t)
  have hm : Measurable read := Measurable.of_eval (measurable_gtObservePath z hI)
  have he : (read ∘ L.continuousPath) =ᵐ[μ] (fun ω t => L.observe z t ω) :=
    (L.observePath_eq z).mono fun _ h => funext h
  have hm' : Measurable (fun ω t => L.observe z t ω) :=
    Measurable.of_eval fun t => (L.observe_measurable hI z t).measurable
  refine hasNaturalMarkovProperty_of_identDistrib
    (fun t => (measurable_gtObservePath z hI t).stronglyMeasurable)
    (L.observe_measurable hI z) ⟨hm.aemeasurable,hm'.aemeasurable,?_⟩ hMarkov
  rw [Measure.map_map hm L.continuousPath_measurable]
  exact Measure.map_congr he

variable (zAll : ∀ n, GTInteriorRow I n)
  (ξ : ∀ n, Ω → GTInteriorRow I n)
  (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
  (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
  (noise : ∀ n, Ω → GTPhysicalPath n)

include hI in
/-- The Bayes reverse of the actual adjacent initial law. -/
def gtAdjacentReverse (n : ℕ) : Kernel (GTInteriorRow I n) (GTInteriorRow I (n+1)) :=
  let (n : ℕ) : Nonempty (GTInteriorRow I n) := ⟨zAll n⟩
  let (n : ℕ) : StandardBorelSpace (GTInteriorRow I n) := gtInteriorRow_standardBorel hI n
  adjacentInitialReverse μ ξ link n

instance (n : ℕ) : IsMarkovKernel (gtAdjacentReverse (μ := μ) hI zAll ξ link n) := by
  unfold gtAdjacentReverse
  infer_instance

/-- Actual time-zero link and its reverse on the entire lower path,
and the fresh drivers of the row which is about to be adjoined. -/
structure GTAdjacentInput (n : ℕ) (L : GTLiveReferenceRow μ ℱ n) : Prop where
  lower_markov : HasNaturalMarkovProperty (μ.map L.continuousPath)
    (fun t f => observationIn (zAll n) id (f t))
    (fun t => (measurable_gtObservePath (zAll n) hI t).stronglyMeasurable) (K n)
  forward : HasCondDistrib (fun ω => observationIn (zAll n) id (L.continuousPath ω 0))
    (ξ (n+1)) (link n) μ
  reverse : HasCondDistrib (ξ (n+1)) L.continuousPath
    ((gtAdjacentReverse (μ := μ) hI zAll ξ link n).comap (fun f : GTPhysicalPath n => observationIn (zAll n) id (f 0))
      (measurable_gtObservePath (zAll n) hI 0)) μ
  fresh : IndepFun (noise (n+1)) (fun ω => (ξ (n+1) ω,L.continuousPath ω)) μ

/-- Derive the one-step probabilistic inputs using only initial Gibbs
sampling, the actual lower path law, and the original driver array. -/
theorem gtAdjacentInput_of_gibbs
    (N : ℕ) (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hξ : ∀ n, Measurable (ξ n))
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hNoise : ∀ i : Fin (N+1), AEMeasurable (noise i.val) μ)
    (hNoiseInd : iIndepFun (fun (i : Fin (N+1)) => noise i.val) μ)
    (hInitInd : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun i _ => ξ i) 0 N ω))
      (fun ω (i : Fin (N+1)) => noise i.val ω) μ)
    {n : ℕ} (hn : n < N) (L : GTLiveReferenceRow μ ℱ n)
    (hRow : GTReferenceRowContract zAll hI K ξ N n L)
    (hRead : GTInitialPathFactor ξ noise L) :
    GTAdjacentInput hI zAll ξ K link noise n L := by
  let (n : ℕ) : Nonempty (GTInteriorRow I n) := ⟨zAll n⟩
  let (n : ℕ) : StandardBorelSpace (GTInteriorRow I n) := gtInteriorRow_standardBorel hI n
  obtain ⟨read,hF,hE⟩ := hRead
  have hStart : (fun ω => observationIn (zAll n) id (L.continuousPath ω 0)) =ᵐ[μ] ξ n := by
    filter_upwards [L.observePath_eq (zAll n), L.observe_initial (zAll n) (ξ n) hRow.initial] with ω he hi
    exact (he 0).trans hi
  obtain ⟨hFwd,hRev,hFresh⟩ := gibbs_adjacent_initial_path_driver μ ξ hξ link N ν hInit
    noise hNoise hNoiseInd hInitInd n hn L.continuousPath read hF hE _
    (measurable_gtObservePath (zAll n) hI 0) hStart
  exact ⟨L.observePath_markov (zAll n) hI (K n) hRow.markov,hFwd,hRev,hFresh⟩

/-- The literal support of the initial link gives the actual weak
interlacing needed by the compact SDER construction. -/
theorem GTAdjacentInput.ae_initial_interlaces
    {n : ℕ} {N : ℕ} {L : GTLiveReferenceRow μ ℱ n}
    (H : GTAdjacentInput hI zAll ξ K link noise n L)
    (hRow : GTReferenceRowContract zAll hI K ξ N n L)
    (hSupport : ∀ x, ∀ᵐ y ∂link n x, unequalInterlaces x.val y.val) :
    ∀ᵐ ω ∂μ, unequalInterlaces (ξ (n+1) ω).val (L.path 0 ω) := by
  let read (q : GTInteriorRow I (n+1) × GTInteriorRow I n) := (q.1.val,q.2.val)
  have hRead : Measurable read := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have hSet : MeasurableSet {q : GTInteriorRow I (n+1) × GTInteriorRow I n |
      unequalInterlaces q.1.val q.2.val} :=
    hRead ((isClosed_unequalInterlacing (n+1)).measurableSet)
  have h := Measure.ae_compProd_of_ae_ae hSet
    (Eventually.of_forall hSupport : ∀ᵐ x ∂μ.map (ξ (n+1)), ∀ᵐ y ∂link n x, unequalInterlaces x.val y.val)
  rw [← H.forward.map_eq] at h
  have he := (ae_map_iff H.forward.aemeasurable hSet).mp h
  have hin : ∀ᵐ ω ∂μ, (observationIn (zAll n) id (L.continuousPath ω 0)).val = L.path 0 ω := by
    filter_upwards [L.observePath_eq (zAll n),hRow.at_time 0] with ω he hm
    rw [he 0]
    exact observationIn_coe_of_mem (zAll n) id _ hm
  filter_upwards [he,hin] with ω ha hb
  exact hb ▸ ha

end InterlacingDiffusions.Stochastic.ScalarStartLaw
