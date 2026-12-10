module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelReferenceInduction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport

/-! Transfer the product law and natural-filtration row laws from the
same-basis reference to the supplied stopped array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

private theorem lowerRowsAt_congr
    {A : ℕ → Type*} (F G : ∀ n, ℝ≥0 → Ω → A n) {t : ℝ≥0} {ω : Ω} {N : ℕ}
    (h : ∀ n < N, F n t ω = G n t ω) :
    lowerRowsAt F t N ω = lowerRowsAt G t N ω := by
  induction N with
  | zero => rfl
  | succ N ih => exact Prod.ext (h N (Nat.lt_succ_self N)) (ih fun n hn => h n (hn.trans (Nat.lt_succ_self N)))

variable (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
  (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
  (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
  (ξ : ∀ n, Ω → GTInteriorRow I n) (noise : ∀ n, Ω → GTPhysicalPath n)
  (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)

namespace GTReferenceThrough

/-- The ordered Gibbs product is propagated using the adjacent conditional
laws on full upper histories and the original independent drivers. -/
theorem fixedTime_law {X : GTReferenceFamily μ ℱ}
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N N X)
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (t : ℝ≥0) :
    μ.map (fun ω => (X.observe z N t ω,lowerRowsAt (X.observe z) t N ω)) =
      ((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N := by
  let G := X.observe z
  let (n : ℕ) : Nonempty (GTInteriorRow I n) := ⟨z n⟩
  let (n : ℕ) : StandardBorelSpace (GTInteriorRow I n) := gtInteriorRow_standardBorel hI n
  have hM := X.observe_stronglyMeasurable hI z
  have hEq : (fun ω => (G N 0 ω,lowerRowsAt G 0 N ω)) =ᵐ[μ]
      fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω) := by
    have ha (n : ℕ) : ∀ᵐ ω ∂μ, ∀ hn : n ≤ N, G n 0 ω = ξ n ω := by
      by_cases hn : n ≤ N
      · exact ((X n).observe_initial (z n) (ξ n) (H.row n hn).initial).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [ae_all_iff.mpr ha] with ω he
    exact Prod.ext (he N le_rfl) (lowerRowsAt_congr G (fun n _ => ξ n) fun n hn => he n hn.le)
  have hInitG := (Measure.map_congr hEq).trans hInit
  have h₀ := congrArg (Measure.map (Prod.fst : GTInteriorRow I N × LowerRows (GTInteriorRow I) N → GTInteriorRow I N)) hInitG
  rw [Measure.map_map measurable_fst ((hM N 0).measurable.prodMk
    (measurable_lowerRowsAt G (fun n r => (hM n r).measurable) 0 N))] at h₀
  change μ.map (G N 0) = (ν ⊗ₘ lowerRowsLink link N).fst at h₀
  rw [Measure.fst_compProd] at h₀
  have hDr (i : Fin (N+1)) (j : Fin (i.val+1)) : AEMeasurable (fun ω s => B i.val j s ω) μ :=
    (Measurable.of_eval fun t => (((hBa i.val j) t).mono (ℱ.le t)).measurable).aemeasurable
  obtain ⟨hMeas,hInd,hInitInd⟩ := rowDriverHistories_contract μ
    (fun ω => (G N 0 ω,lowerRowsAt G 0 N ω)) B t N hDr hDriverInd
    (hInitialDrivers.congr hEq.symm EventuallyEq.rfl)
  have hPost := lowerRows_hasCondDistrib_of_gibbs_and_rowCausalMaps μ G
    (fun n r => (hM n r).measurable) link t N ν hInitG (rowDriverHistory B t)
    (H.rowCausalMaps z hI K link ξ noise C N t)
    hMeas hInd hInitInd (fun n hn => H.posterior n hn t)
  exact map_array_eq_of_history_posterior_and_top_markov μ G link t N (K N) (hM N) ν
    h₀ (H.row N le_rfl).markov hPost

end GTReferenceThrough

/-- Finish the supplied-array conclusion from the reference constructed
on the same initial data and drivers. The laws refer to the supplied raw
rows, through chamber observations that agree at every fixed time. -/
theorem supplied_gtArray_laws_of_same_basis_reference
    (Xref : GTReferenceFamily μ ℱ)
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N N Xref)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (hA : ∀ n, StronglyAdapted ℱ (X n))
    (hXC : ∀ n ≤ N, ∀ᵐ ω ∂μ, Continuous (fun t => X n t ω))
    (hStart : ∀ n ≤ N, ∀ᵐ ω ∂μ, X n 0 ω = (ξ n ω).val)
    (hL : ∀ n < N, ∀ a, (C n).eL = some a → ∀ x ∈ I, a < x)
    (hU : ∀ n < N, ∀ a, (C n).eU = some a → ∀ x ∈ I, x < a)
    (hDom : ∀ n < N, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
      ∀ i, X (n+1) t ω i ∈ (C n).domain)
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z)
    (hBottom : ∀ j, ∀ᵐ ω ∂μ, ∀ t ≤ gtBarrierPrefixStop X N j ω,
      X 0 t ω = (Xref 0).path t ω ∧ LP 0 t ω = (Xref 0).lowerPush t ω ∧ UP 0 t ω = (Xref 0).upperPush t ω)
    (hSupplied : ∀ n < N, ∀ r : Ω → ℝ≥0,
      IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂μ, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) →
      Nonempty (MultilevelOriginalUpperPrefix (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        C X LP UP n r))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ) :
    let obs := gtObserve z X
    let hObs := gtObserve_stronglyMeasurable hI z (fun n t => (((hA n) t).mono (ℱ.le t)).measurable)
    (∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X N ω = ⊤) ∧
    (∀ n ≤ N, ∀ t, ∀ᵐ ω ∂μ, (obs n t ω).val = X n t ω) ∧
    (∀ n ≤ N, HasNaturalMarkovProperty μ (obs n) (hObs n) (K n)) ∧
    ∀ t, μ.map (fun ω => (obs N t ω,lowerRowsAt obs t N ω)) =
      ((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N := by
  intro obs hObs
  have hInitBoth (n : ℕ) (hn : n ≤ N) : X n 0 =ᵐ[μ] Xref.raw n 0 := by
    filter_upwards [hStart n hn,(H.row n hn).initial] with ω hs hr
    exact hs.trans hr.symm
  have hRank₀ (n : BarrierRow N) : ∀ᵐ ω ∂μ, StrictMono (X n.val 0 ω) :=
    (hStart n.val n.property.2.le).mono fun ω h => h ▸ (ξ n.val ω).property.1
  have hCompare := ae_gtArray_agreement_of_original_prefixes
    (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    N C X Xref.raw LP UP Xref.lowerPush Xref.upperPush (fun n => hA n.val) hXC
    (fun n _ => (Xref n).continuous) hInitBoth hRank₀
    (fun n hn => ((H.row n hn.le).barrier hn).mono fun _ h t => (h t).1)
    (fun n hn a ha => ((H.row n hn.le).barrier hn).mono fun _ h t k => hL n hn a ha _ ((h t).2 k))
    (fun n hn a ha => ((H.row n hn.le).barrier hn).mono fun _ h t k => hU n hn a ha _ ((h t).2 k))
    hDom H.domain hNull hBottom hSupplied H.equation
  have hCompareObs : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ t, obs n t ω = Xref.observe z n t ω :=
    hCompare.mono fun ω h n hn t => congrArg (observationIn (z n) id) (h.2 t n hn).1
  refine ⟨hCompare.mono (fun _ h => h.1),?_,?_,?_⟩
  · intro n hn t
    filter_upwards [hCompare,(H.row n hn).at_time t] with ω h hc
    exact observationIn_coe_of_mem (z n) id _ ((h.2 t n hn).1.symm ▸ hc)
  · intro n hn
    have he : (fun ω t => obs n t ω) =ᵐ[μ] (fun ω t => Xref.observe z n t ω) :=
      hCompareObs.mono fun _ h => funext (h n hn)
    have hm : Measurable (fun ω t => obs n t ω) := Measurable.of_eval fun t => (hObs n t).measurable
    have hr : Measurable (fun ω t => Xref.observe z n t ω) :=
      Measurable.of_eval fun t => (Xref.observe_stronglyMeasurable hI z n t).measurable
    exact hasNaturalMarkovProperty_of_identDistrib (hObs n) (Xref.observe_stronglyMeasurable hI z n)
      ⟨hm.aemeasurable,hr.aemeasurable,Measure.map_congr he⟩ (H.row n hn).markov
  · intro t
    have he : (fun ω => (obs N t ω,lowerRowsAt obs t N ω)) =ᵐ[μ]
        fun ω => (Xref.observe z N t ω,lowerRowsAt (Xref.observe z) t N ω) := by
      filter_upwards [hCompareObs] with ω h
      exact Prod.ext (h N le_rfl t) (lowerRowsAt_congr obs (Xref.observe z) fun n hn => h n hn.le t)
    exact (Measure.map_congr he).trans
      (GTReferenceThrough.fixedTime_law z hI K link ξ noise C N H ν hInit hDriverInd hInitialDrivers t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
