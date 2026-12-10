module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelConstructedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelIdentifiedUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCompatibleBarrier
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSuppliedArrayLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSuppliedBottom
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePrefixes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTypedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceCausalReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelYWSource
public import InterlacingDiffusions.Kernel.MultilevelPhysicalProduct

/-! Source assembly of a finite GT array under the adjacent source
kernel identifications and compatibility (34). -/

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

variable (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
  (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
  (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
  (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)

/-- Interface of the endpoint-specific kernel proofs used in the
source induction. No reference row or equation is supplied here. -/
structure GTSourceAdjacentIdentification (n : ℕ) : Prop where
  link_support : ∀ x, ∀ᵐ y ∂link n x, unequalInterlaces x.val y.val
  identify : ∀ (noise : ∀ n, Ω → GTPhysicalPath n) (L : GTLiveReferenceRow μ ℱ n)
    (U : GTConstructedUpper (B := B (n+1)) (hB := hB (n+1)) (hBa := hBa (n+1))
      (hind := hind (n+1)) (C n) (ξ (n+1)) L),
    (∀ᵐ ω ∂μ, ∀ t, L.path t ω ∈ (interiorStrictChamber I (n+1) : Set _)) →
    GTAdjacentInput hI z ξ K link noise n L →
    (∀ᵐ ω ∂μ, ∀ t i, noise (n+1) ω t i = B (n+1) i t ω) →
    iIndepFun (fun i ω t => B (n+1) i t ω) μ →
    GTIdentifiedUpper z hI L U.ref (K (n+1)) (link n)

/-- Actual pathwise input to (32) on the original basis. Regular wall
support is included exactly at the physical exterior when present. -/
structure GTSuppliedArray (a₀ b₀ : ℝ → ℝ)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) : Prop where
  adapted : ∀ n, StronglyAdapted ℱ (X n)
  continuous : ∀ n ≤ N, ∀ᵐ ω ∂μ, Continuous (fun t => X n t ω)
  initial : ∀ n ≤ N, ∀ᵐ ω ∂μ, X n 0 ω = (ξ n ω).val
  domain : ∀ n < N, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω →
    ∀ i, X (n+1) t ω i ∈ (C n).domain
  bottom_equation : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂μ, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) →
    Nonempty (GTSuppliedBottomPrefix μ (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
      a₀ b₀ (X 0) (LP 0) (UP 0) r)
  upper_equation : ∀ n < N, ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂μ, (r ω : WithTop ℝ≥0) < gtFirstBarrierCollisionTime X N ω) →
    Nonempty (MultilevelOriginalUpperPrefix (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      C X LP UP n r)

/-- The conclusion uses the literal barrier clock and raw natural
filtration of each row, and the ordered product of (36). -/
def GTProposition31Conclusion
    (ν : Measure (GTInteriorRow I N)) (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (hX : ∀ n t, StronglyMeasurable (X n t)) : Prop :=
  (∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X N ω = ⊤) ∧
  (∀ n ≤ N, ∀ t, ∀ᵐ ω ∂μ, (gtObserve z X n t ω).val = X n t ω) ∧
  (∀ n ≤ N, ∀ (s t : ℝ≥0), s ≤ t → ∀ (f : GTPhysicalRow n → ℝ), Measurable f →
    ∀ d : ℝ≥0, (∀ x, ‖f x‖ ≤ (d : ℝ)) →
    μ[(fun ω => f (X n t ω)) | Filtration.natural (X n) (hX n) s] =ᵐ[μ]
      fun ω => ∫ y, f y.val ∂(K n).kernel s t (gtObserve z X n s ω)) ∧
  (∀ t, μ.map (fun ω => (gtObserve z X N t ω,lowerRowsAt (gtObserve z X) t N ω)) =
    ((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N) ∧
  ∀ t, μ.map (fun ω => (X N t ω,lowerRowsAt X t N ω)) =
    (((K N).kernel 0 t ∘ₘ ν) ⊗ₘ lowerRowsLink link N).map
      (mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) N)

set_option maxHeartbeats 3500000 in
/-- Assemble the source conclusion from the verified adjacent kernel
identifications and the actual continuous compatible lower laws. -/
theorem proposition31_of_verified_source_kernels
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
    (hNull : ∀ Z : Set Ω, μ Z = 0 → MeasurableSet[ℱ 0] Z)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X
      (fun n t => ((S.adapted n t).mono (ℱ.le t))) := by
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
  have hBottom := base.agrees_with_supplied_at_barrier_stops X LP UP
    (fun n => S.adapted n.val) (fun n => S.continuous n.val n.property.2.le)
    (fun n => (S.initial n.val n.property.2.le).mono fun ω h => h ▸ (ξ n.val ω).property.1)
    (S.initial 0 (Nat.zero_le _)) hNull S.bottom_equation
  have hc := supplied_gtArray_laws_of_same_basis_reference (B := B) (hB := hB) (hBa := hBa)
    (hind := hind) z hI K link ξ noise C N ref hRef X LP UP S.adapted S.continuous S.initial
    (fun n hn => (R n hn).left_of_interior) (fun n hn => (R n hn).right_of_interior)
    S.domain hNull (hBase.symm ▸ hBottom) S.upper_equation ν hInit hDriverInd hInitialDrivers
  obtain ⟨hClock,hPhysical,hMarkov,hLaw⟩ := hc
  refine ⟨hClock,hPhysical,?_,hLaw,?_⟩
  · intro n hn
    exact physical_markov_of_typed_observation μ (X n) (fun t => ((S.adapted n t).mono (ℱ.le t)))
      (observationIn (z n) id)
      (measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet (z n) measurable_id)
      Subtype.val measurable_subtype_coe _ (hPhysical n hn) (K n) (hMarkov n hn)
  · intro t
    exact map_physical_array_eq_of_row_readouts μ N t (gtObserve z X)
      (fun n u => (gtObserve_stronglyMeasurable hI z
        (fun j s => (((S.adapted j s).mono (ℱ.le s))).measurable) n u).measurable)
      X (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) (fun n hn => hPhysical n hn t) (hLaw t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
