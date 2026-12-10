import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelProposition31Source

                                                                 
                                                                     
                                            

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ}

variable (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
  (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
  (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
  (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)

set_option maxHeartbeats 3500000 in
                                                                           
                                                                             
theorem section6ExistsReference_of_verified_source_kernels
    {a₀ b₀ : ℝ → ℝ} {c₀ : ℝ} {E₀ : ScalarInteriorExhaustion I c₀}
    (F₀ : LifetimeScalarKernelFamily a₀ b₀ E₀ (hB 0 0) ℱ (hBa 0 0) (hind 0 0))
    (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hOne : ∀ t x, F₀.interiorTransition R₀ t x univ = 1)
    (hK₀ : ∀ s t, s ≤ t → (K 0).kernel s t = scalarBottomRowKernel (F₀.interiorTransition R₀ (t-s)))
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (hPair : ∀ n < N, GTSourceAdjacentIdentification (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ C n)
    (hBarrier : ∀ n < N, Nonempty (GTCompatibleBarrierLaw (z n) (K n) (μ.map (ξ n))))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z) :
    ∃ (noise : ∀ n, Ω → GTPhysicalPath n) (ref : GTReferenceFamily μ ℱ),
      GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N N ref ∧
      (∀ t, μ.map (fun ω => (ref.observe z N t ω, lowerRowsAt (ref.observe z) t N ω)) =
        ((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N) ∧
      ∀ T, Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) ℱ (hBa 0 0)
        (hind 0 0) a₀ b₀ (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T)) := by
  classical
  let initial : Ω → GTInteriorRow I N × LowerRows (GTInteriorRow I) N :=
    fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)
  have hMeasB (n : ℕ) (i : Fin (n+1)) (t : ℝ≥0) : Measurable (B n i t) :=
    (((hBa n i) t).mono (ℱ.le t)).measurable
  choose β hβ hβEq using fun n i => exists_measurable_continuous_path_of_eval μ (B n i)
    (hMeasB n i) (hB n i).cont
  let noise (n : ℕ) (ω : Ω) : GTPhysicalPath n := ContinuousMap.pi (fun i => β n i ω)
  obtain ⟨hNoiseM,hNoiseInd,hInitInd,hNoiseMatch,_⟩ := rowContinuousVectorDrivers_contract μ initial N B β
    (fun i j => hMeasB i.val j) (fun i j => hβEq i.val j) hDriverInd hInitialDrivers
  have hNoise (n : ℕ) (hn : n ≤ N) : ∀ᵐ ω ∂μ, ∀ t i, noise n ω t i = B n i t ω := by
    filter_upwards [hNoiseMatch ⟨n,Nat.lt_succ_of_le hn⟩] with ω h t i
    exact congrFun (h t) i
  obtain ⟨base⟩ := exists_gtReferenceBottom (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    F₀ R₀ (fun Z _ hZ => hNull Z hZ) hOne z K hK₀ ξ (hξ 0) noise (hNoise 0 (Nat.zero_le _)) N
  have hStep (n : ℕ) (hn : n < N) (L : GTLiveReferenceRow μ ℱ n)
      (hRow : GTReferenceRowContract z hI K ξ N n L) (hF : GTInitialPathFactor ξ noise L) :
      Nonempty (GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N n L) := by
    have hAdj := gtAdjacentInput_of_gibbs (μ := μ) hI z ξ K link noise N ν
      (fun n => (hξ n).mono (ℱ.le 0) le_rfl) hInit hNoiseM hNoiseInd hInitInd hn L hRow hF
    have hLower := hRow.barrier hn
    have hInitₙ := GTAdjacentInput.ae_initial_interlaces hI z ξ K link noise hAdj hRow
      (hPair n hn).link_support
    obtain ⟨U⟩ := exists_gtConstructedUpper (B := B (n+1)) (hB := hB (n+1)) (hBa := hBa (n+1))
      (hind := hind (n+1)) (C n) (R n hn) (ξ (n+1)) (hξ (n+1)) L hLower hInitₙ (fun Z _ hZ => hNull Z hZ)
    let pick (i : Fin (n+2)) : Σ j : Fin (N+1), Fin (j.val+1) := ⟨⟨n+1,Nat.succ_lt_succ hn⟩,i⟩
    have hpick : Injective pick := fun _ _ h => Sigma.mk.inj_iff.mp h |>.2.eq
    have hIndₙ : iIndepFun (fun i ω t => B (n+1) i t ω) μ :=
      iIndepFun.precomp hpick hDriverInd
    have hNoiseₙ := hNoise (n+1) (Nat.succ_le_of_lt hn)
    have hIdent := (hPair n hn).identify noise L U hLower hAdj hNoiseₙ hIndₙ
    obtain ⟨ρ,hρ,hMod⟩ := (R n hn).exists_normalized_YW_modulus
    have hReads := U.original_reflected_row_readouts (R n hn) (hξ (n+1)) hLower hρ hMod
    refine ⟨⟨U.ref,⟨U.initial,hIdent.markov,hIdent.at_time,?_⟩,U.domain,
      fun t => U.equation (fun _ => t),hIdent.posterior,?_,?_⟩⟩
    · intro hb
      obtain ⟨Q⟩ := hBarrier (n+1) hb
      exact Q.ae_interior hI (z (n+1)) (K (n+1)) (ξ (n+1)) U.ref U.initial hIdent.markov hIdent.at_time
    · exact typed_prefix_readouts_of_original hI (z n) (z (n+1)) (ξ (n+1)) (B (n+1))
        U.ref.path U.ref.lowerPush U.ref.upperPush L.path U.initial hLower hReads
    · refine continuous_path_factor_of_original_readouts (ξ (n+1)) (B (n+1)) U.ref.path U.ref.lowerPush
        U.ref.upperPush L.path U.ref.continuous hReads (noise (n+1)) L.continuousPath U.ref.continuousPath
        (hNoiseₙ.mono fun _ h t => funext (h t)) L.continuousPath_eq U.ref.continuousPath_eq
  obtain ⟨ref,hBase,hRef⟩ := exists_gtReference_of_step (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z hI K link ξ noise C N base.bottom base.row base.factor base.causal hStep
  refine ⟨noise,ref,hRef,?_,?_⟩
  · exact GTReferenceThrough.fixedTime_law z hI K link ξ noise C N hRef ν hInit hDriverInd hInitialDrivers
  · intro T
    rw [hBase]
    obtain ⟨U, hU⟩ := base.equation T
    refine ⟨⟨U, ae_of_all _ (fun ω t _ => congrFun (congrFun hU t) ω), ?_⟩⟩
    exact ae_of_all _ (fun ω t _ => by simp [base.lowerPush_zero, base.upperPush_zero])

omit [∀ n, IsMarkovKernel (link n)] in
/-- The internally constructed array already has the full physical form
of Proposition 3.1, including each row's natural-filtration law. -/
theorem section6Reference_proposition31
    (noise : ∀ n, Ω → GTPhysicalPath n) (ref : GTReferenceFamily μ ℱ)
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N N ref)
    (ν : Measure (GTInteriorRow I N))
    (hG : ∀ t, μ.map (fun ω => (ref.observe z N t ω, lowerRowsAt (ref.observe z) t N ω)) =
      ((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N) :
    GTProposition31Conclusion (μ := μ) z K link N ν ref.raw
      (fun n t => ((ref n).adapted t).mono (ℱ.le t)) := by
  have hObserve (n : ℕ) (hn : n ≤ N) (t : ℝ≥0) :
      ∀ᵐ ω ∂μ, (ref.observe z n t ω).val = ref.raw n t ω := by
    filter_upwards [(H.row n hn).at_time t] with ω hω
    exact observationIn_coe_of_mem (z n) id _ hω
  refine ⟨ae_gtFirstBarrierCollisionTime_eq_top ref.raw N (fun n => (ref n.val).continuous)
      (fun n => ((H.row n.val n.property.2.le).barrier n.property.2).mono
        (fun _ hω t => (hω t).1)), hObserve, ?_, hG, ?_⟩
  · intro n hn
    exact physical_markov_of_typed_observation μ (ref.raw n)
      (fun t => ((ref n).adapted t).mono (ℱ.le t)) (observationIn (z n) id)
      (measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet (z n) measurable_id)
      Subtype.val measurable_subtype_coe _ (hObserve n hn) (K n) (H.row n hn).markov
  · intro t
    exact map_physical_array_eq_of_row_readouts μ N t (ref.observe z)
      (fun n u => (ref.observe_stronglyMeasurable hI z n u).measurable)
      ref.raw (fun _ => Subtype.val) (fun _ => measurable_subtype_coe)
      (fun n hn => hObserve n hn t) (hG t)

section Literal
variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}

/-- The literal endpoint and adjacent source inputs construct an
array on the initialized independent Brownian basis, before edge readout. -/
theorem section6ExistsReference_of_source
    (hN : 0 < N) {a₀ b₀ : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (base : GTPhysicalBottomSource (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0) R₀ hNull (z 0) (K 0))
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N), GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
      K link C n (R n hn))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ) :
    ∃ (noise : ∀ n, Ω → GTPhysicalPath n) (ref : GTReferenceFamily μ ℱ),
      GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z R₀.isOpen K link ξ noise C N N ref ∧
      GTProposition31Conclusion (μ := μ) z K link N ν ref.raw
        (fun n t => ((ref n).adapted t).mono (ℱ.le t)) ∧
      ∀ T, Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) ℱ (hBa 0 0)
        (hind 0 0) a₀ b₀ (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T)) := by
  obtain ⟨S₀⟩ := base.exists_family
  let c₀ := (z 0).val 0
  have hc₀ : c₀ ∈ I := (z 0).property.2 0
  obtain ⟨E₀⟩ := exists_scalarInteriorExhaustion R₀.isOpen R₀.ordConnected hc₀
  obtain ⟨F₀⟩ := exists_lifetimeScalarKernelFamily_of_regular (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
    (fun A _ hA => hNull A hA) R₀ hc₀ E₀
  obtain ⟨hOne,hK₀⟩ := S₀.bottomInteriorTransition_eq_of_compatibility
    F₀ R₀ (z 0) ((rows 0 hN).fixed_bottom_lower_reference (z 0))
  have hRow (n : ℕ) (hn : n < N) :=
    (rows n hn).discharge (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z R₀.isOpen ξ (fun j => (hξ j).mono (ℱ.le 0) le_rfl) N hn ν hInit
  obtain ⟨noise, ref, hRef, hG, hBottom⟩ :=
    section6ExistsReference_of_verified_source_kernels (B := B) (hB := hB)
      (hBa := hBa) (hind := hind) z R₀.isOpen K link ξ C N F₀ R₀ hOne hK₀ R
      (fun n hn => (hRow n hn).1) (fun n hn => (hRow n hn).2)
      hξ ν hInit hDriverInd hInitialDrivers hNull
  exact ⟨noise, ref, hRef, section6Reference_proposition31 z R₀.isOpen K link ξ C N noise ref hRef ν hG,
    hBottom⟩

end Literal

end ExactSolIPS.Reuse
