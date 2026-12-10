module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayKernels

/-! The whole-line Brownian specialization of Proposition 3.1.
The reference can be constructed directly on a Brownian basis with
the Gibbs initial array, without a supplied reflected solution. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

local notation "GRow" => GTInteriorRow (univ : Set ℝ)
local notation "z" => brownianGTPoint
local notation "K" => brownianGTTransitions
local notation "link" => brownianGTLink
local notation "C" => (fun _ : ℕ => brownianGTCoefficients)
local notation "a" => fullLineBrownianA
local notation "b" => fullLineBrownianB

/-- One Brownian array with actual reflected positions and regulators.
All equations refer to the supplied independent Brownian drivers. -/
structure BrownianGTArrayOnBasis
    (hB : ∀ n i, IsBrownianReal (B n i) μ)
    (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
    (hind : ∀ n i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ)
    (ξ : ∀ n, Ω → GRow n) (N : ℕ) (ν : Measure (GRow N)) where
  ref : GTReferenceFamily μ ℱ
  initial : ∀ n ≤ N, ∀ᵐ ω ∂μ, (ref n).path 0 ω = (ξ n ω).val
  lowerPush_zero : (ref 0).lowerPush = fun _ _ => 0
  upperPush_zero : (ref 0).upperPush = fun _ _ => 0
  bottom_equation : ∀ T : ℝ≥0,
    ∃ U : UnreflectedPrefixEquation μ (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
      (fun x => Real.sqrt (2*a x)) b (fun _ => T), U.path = fun t ω => (ref 0).path t ω 0
  upper_equation : ∀ n < N, ∀ T : ℝ≥0,
    Nonempty (GTReferenceRowEquation (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      C n (ref n) (ref (n+1)) T)
  law : GTProposition31Conclusion (μ := μ) z K link N ν ref.raw
    (fun n t => (((ref n).adapted t).mono (ℱ.le t)))

variable (ξ : ∀ n, Ω → GRow n) (N : ℕ)
  (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
  (ν : Measure (GRow N)) [IsProbabilityMeasure ν]
  (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
  (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
  (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
    (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)

include hξ hInit hDriverInd hInitialDrivers hNull in
set_option maxHeartbeats 2600000 in
/-- The source result for any supplied whole-line Brownian array
with the literal Brownian Gibbs initial law. -/
theorem proposition31_brownian_of_supplied (hN : 0 < N)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a b X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X (fun n t => ((S.adapted n t).mono (ℱ.le t))) := by
  let R := fullLineBrownianR
  let hc : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨F⟩ := exists_lifetimeScalarKernelFamily_of_regular
    (hB 0 0) ℱ (hBa 0 0) (hind 0 0) (fun D _ h => hNull D h) R hc E
  have hBase : GTPhysicalBottomSource (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
      R hNull (z 0) (K 0) :=
    .nonregular F hc one_pos hc fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
      (fun s t _ => brownianGTTransitions_bottom F R rfl hNull (show (0 : ℝ) < 1 from one_pos) s t)
  exact proposition31_of_source (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z K link ξ C N hN R hNull hBase (fun _ _ => brownianGTRegularity)
    (fun n _ => brownianGTAdjacent n) hξ ν hInit hDriverInd hInitialDrivers X LP UP S

include hξ hInit hDriverInd hInitialDrivers hNull in
set_option maxHeartbeats 4500000 in
/-- Construct the whole-line Brownian array over an arbitrary strict Gibbs
initial distribution on the supplied complete Brownian basis. -/
theorem exists_brownianGTArrayOnBasis :
    Nonempty (BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν) := by
  classical
  let R := fullLineBrownianR
  let hc : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
  let hξm (n : ℕ) := (hξ n).mono (ℱ.le 0) le_rfl
  have hMeasB (n : ℕ) (i : Fin (n+1)) (t : ℝ≥0) : Measurable (B n i t) :=
    (((hBa n i) t).mono (ℱ.le t)).measurable
  choose β hβ hβEq using fun n i => exists_measurable_continuous_path_of_eval μ (B n i)
    (hMeasB n i) (hB n i).cont
  let noise (n : ℕ) (ω : Ω) : GTPhysicalPath n := ContinuousMap.pi (fun i => β n i ω)
  let init := fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)
  obtain ⟨hNoiseM,hNoiseInd,hInitInd,hNoiseMatch,_⟩ := rowContinuousVectorDrivers_contract μ init N B β
    (fun i j => hMeasB i.val j) (fun i j => hβEq i.val j) hDriverInd hInitialDrivers
  have hNoise (n : ℕ) (hn : n ≤ N) : ∀ᵐ ω ∂μ, ∀ t i, noise n ω t i = B n i t ω := by
    filter_upwards [hNoiseMatch ⟨n,Nat.lt_succ_of_le hn⟩] with ω h t i
    exact congrFun (h t) i
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨F⟩ := exists_lifetimeScalarKernelFamily_of_regular
    (hB 0 0) ℱ (hBa 0 0) (hind 0 0) (fun D _ h => hNull D h) R hc E
  let hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R hc one_pos hc
    fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
  have hK₀ (s t : ℝ≥0) (_ : s ≤ t) :
      (K 0).kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)) :=
    brownianGTTransitions_bottom F R rfl hNull (show (0 : ℝ) < 1 from one_pos) s t
  obtain ⟨base⟩ := exists_gtReferenceBottom (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    F R (fun Z _ hZ => hNull Z hZ) hOne z K hK₀ ξ (hξ 0) noise (hNoise 0 (Nat.zero_le _)) N
  have hData (n : ℕ) (hn : n < N) :=
    (brownianGTAdjacentData n).adjacentIdentification_and_compatibleBarrier_of_gibbs
      (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ ξ hξm N hn ν hInit
  have hStep (n : ℕ) (hn : n < N) (L : GTLiveReferenceRow μ ℱ n)
      (hRow : GTReferenceRowContract z isOpen_univ K ξ N n L) (hF : GTInitialPathFactor ξ noise L) :
      Nonempty (GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z isOpen_univ K link ξ noise C N n L) := by
    let hPair := (hData n hn).1
    have hAdj := gtAdjacentInput_of_gibbs (μ := μ) isOpen_univ z ξ K link noise N ν
      hξm hInit hNoiseM hNoiseInd hInitInd hn L hRow hF
    have hLower := hRow.barrier hn
    have hInitₙ := GTAdjacentInput.ae_initial_interlaces isOpen_univ z ξ K link noise hAdj hRow
      hPair.link_support
    obtain ⟨U⟩ := exists_gtConstructedUpper (B := B (n+1)) (hB := hB (n+1)) (hBa := hBa (n+1))
      (hind := hind (n+1)) brownianGTCoefficients brownianGTRegularity (ξ (n+1)) (hξ (n+1))
      L hLower hInitₙ (fun Z _ hZ => hNull Z hZ)
    let pick (i : Fin (n+2)) : Σ j : Fin (N+1), Fin (j.val+1) := ⟨⟨n+1,Nat.succ_lt_succ hn⟩,i⟩
    have hpick : Injective pick := fun _ _ h => Sigma.mk.inj_iff.mp h |>.2.eq
    have hIndₙ : iIndepFun (fun i ω t => B (n+1) i t ω) μ := iIndepFun.precomp hpick hDriverInd
    have hNoiseₙ := hNoise (n+1) (Nat.succ_le_of_lt hn)
    have hIdent := hPair.identify noise L U hLower hAdj hNoiseₙ hIndₙ
    obtain ⟨ρ,hρ,hMod⟩ := brownianGTRegularity.exists_normalized_YW_modulus
    have hReads := U.original_reflected_row_readouts brownianGTRegularity (hξ (n+1)) hLower hρ hMod
    refine ⟨⟨U.ref,⟨U.initial,hIdent.markov,hIdent.at_time,?_⟩,U.domain,
      fun t => U.equation (fun _ => t),hIdent.posterior,?_,?_⟩⟩
    · intro hb
      obtain ⟨Q⟩ := (hData (n+1) hb).2
      exact Q.ae_interior isOpen_univ (z (n+1)) (K (n+1)) (ξ (n+1)) U.ref U.initial hIdent.markov hIdent.at_time
    · exact typed_prefix_readouts_of_original isOpen_univ (z n) (z (n+1)) (ξ (n+1)) (B (n+1))
        U.ref.path U.ref.lowerPush U.ref.upperPush L.path U.initial hLower hReads
    · refine continuous_path_factor_of_original_readouts (ξ (n+1)) (B (n+1)) U.ref.path U.ref.lowerPush
        U.ref.upperPush L.path U.ref.continuous hReads (noise (n+1)) L.continuousPath U.ref.continuousPath
        (hNoiseₙ.mono fun _ h t => funext (h t)) L.continuousPath_eq U.ref.continuousPath_eq
  obtain ⟨ref,hBase,hRef⟩ := exists_gtReference_of_step (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z isOpen_univ K link ξ noise C N base.bottom base.row base.factor base.causal hStep
  have hRead (n : ℕ) (hn : n ≤ N) (t : ℝ≥0) :
      ∀ᵐ ω ∂μ, (gtObserve z ref.raw n t ω).val = ref.raw n t ω :=
    ((hRef.row n hn).at_time t).mono fun _ h => observationIn_coe_of_mem (z n) id _ h
  have hGibbs := GTReferenceThrough.fixedTime_law z isOpen_univ K link ξ noise C N hRef ν hInit hDriverInd hInitialDrivers
  refine ⟨{
    ref := ref
    initial := fun n hn => (hRef.row n hn).initial
    lowerPush_zero := hBase ▸ base.lowerPush_zero
    upperPush_zero := hBase ▸ base.upperPush_zero
    bottom_equation := hBase ▸ base.equation
    upper_equation := hRef.equation
    law := ⟨?_,hRead,?_,hGibbs,?_⟩ }⟩
  · exact ae_gtFirstBarrierCollisionTime_eq_top ref.raw N (fun n => (ref n.val).continuous)
      (fun n => ((hRef.row n.val n.property.2.le).barrier n.property.2).mono fun _ h t => (h t).1)
  · intro n hn
    exact physical_markov_of_typed_observation μ (ref.raw n) (fun t => (((ref n).adapted t).mono (ℱ.le t)))
      (observationIn (z n) id)
      (measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (n+1)).measurableSet
        (z n) measurable_id) Subtype.val measurable_subtype_coe _ (hRead n hn) (K n) (hRef.row n hn).markov
  · intro t
    exact map_physical_array_eq_of_row_readouts μ N t (gtObserve z ref.raw)
      (fun n s => (ref.observe_stronglyMeasurable isOpen_univ z n s).measurable)
      ref.raw (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) (fun n hn => hRead n hn t) (hGibbs t)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
