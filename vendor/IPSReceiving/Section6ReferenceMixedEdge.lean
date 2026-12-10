import Section6StandingPath
import Section6CanonicalCompactRows
import Section6InitialFibre
import Section6ProjectedFibre
import Section6ConditionedDriver
import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartMarkov

/-! Read the full reflected law from the original Gibbs reference even
when the initial strict top law has unbounded support. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

private theorem section6_existsEdgeInitialStage
    {Ω : Type*} [MeasurableSpace Ω]
    {anchor : ℝ} (D : ScalarInteriorExhaustion I.carrier anchor) (Z : Ω → GTPhysicalRow n)
    (hZ : Measurable Z) (hLive : ∀ ω i, Z ω i ∈ I.carrier) :
    ∃ label : Ω → ℕ, Measurable label ∧
      ∀ ω i, Z ω i ∈ Icc (D.lower (label ω)) (D.upper (label ω)) := by
  classical
  let A (k : ℕ) := {ω | ∀ i, Z ω i ∈ Icc (D.lower k) (D.upper k)}
  have hA (k : ℕ) : MeasurableSet (A k) := by
    have he : A k = ⋂ i : Fin (n+1), (fun ω => Z ω i) ⁻¹' Icc (D.lower k) (D.upper k) := by
      ext ω; simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp hZ) measurableSet_Icc
  have hCover (ω : Ω) : ∃ k, ω ∈ A k := by
    choose k hk using fun i => D.covers (Z ω i) (hLive ω i)
    refine ⟨Finset.univ.sup k, fun i => ?_⟩
    have hi : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
    exact ⟨(D.lower_antitone hi).trans (hk i).1.le, (hk i).2.le.trans (D.upper_monotone hi)⟩
  exact ⟨fun ω => Nat.find (hCover ω), measurable_find hCover hA,
    fun ω => Nat.find_spec (hCover ω)⟩

set_option maxHeartbeats 4500000 in
/-- The original reference's edge projection has the full chronological
law for an arbitrary strict top-row probability. The proof conditions on
countably many compact initial strata and rejoins the conditional laws. -/
theorem section6StandingReference_mixedEdge
    (h : Standing I C (n+1)) (d : Direction)
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν]
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (hS : Section6ReflectedRows h d S)
    (W : Section6StandingReference h ν)
    (hInterior :
      ∀ᵐ ω ∂section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n),
        ∀ t (i : Fin (n+1)), section6RowCorner d i.val (W.ref.raw i.val t ω) ∈ I.carrier) :
    let μ := section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)
    HasMarkovFiniteDimensionalLaws μ
      (fun t ω => section6EdgeProjection d n (W.ref.raw n t ω, lowerRowsAt W.ref.raw t n ω))
      (section6StandingEdgeLink h d ∘ₘ ν) S := by
  intro μ
  let m := ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n
  let F := section6CanonicalFiltration m
  let B := section6CanonicalDriver m
  let c := section6CanonicalDriver_contract m
  let X := W.ref.raw
  let Z (t : ℝ≥0) (ω : Section6CanonicalSample m) (i : Fin (n+1)) :=
    section6RowCorner d i.val (X i.val t ω)
  let D := (ipsEdgeSourceData_of_standing h).exhaustion
  have hZad (t : ℝ≥0) : Measurable[F t] (Z t) :=
    @Measurable.of_eval (Section6CanonicalSample m) _ _ (F t) _ _ fun i =>
      (measurable_section6RowCorner d i.val).comp
      ((W.ref i.val).adapted t).measurable
  have hZ (t : ℝ≥0) : Measurable (Z t) := (hZad t).mono (F.le t) le_rfl
  have hZeq : Z = fun t ω => section6EdgeProjection d n (X n t ω, lowerRowsAt X t n ω) :=
    funext fun t => funext fun ω => funext fun i =>
      (section6EdgeProjection_lowerRowsAt d X t ω n i).symm
  have hInit : μ.map (Z 0) = section6StandingEdgeLink h d ∘ₘ ν := by
    rw [hZeq]
    have hG := section6_edgeLaw_of_proposition31 W.z (section6StandingDoobRows h)
      (section6StandingLinks h) ν X (fun k t => ((W.ref k).adapted t).mono (F.le t)) W.gibbs d 0
    rw [(section6StandingDoobRows h n).identity, Measure.id_comp] at hG
    exact hG
  have hCh : MeasurableSet {w : GTPhysicalRow n | d.chamber I w} := by
    rw [← ipsEdgeWeakInterior_eq]
    exact measurableSet_edgeWeakInterior (ipsEdgeSide d) I.measurableSet_carrier
  have hWeak : ∀ᵐ ω ∂μ, d.chamber I (Z 0 ω) := by
    apply (ae_map_iff (hZ 0).aemeasurable hCh).1
    rw [hInit]
    exact section6StandingEdgeInitial_chamber h d ν
  have hCoeff := fun k (hk : k < n) => section6StandingCoeff_parameters h hk
  have hLive : ∀ᵐ ω ∂μ, ∀ t i, Z t ω i ∈ I.carrier := hInterior
  have hPrefix (T : ℝ≥0) : Section6ProjectedPrefix (hB := c.1) (hBa := c.2.1)
      (hind := c.2.2.1) X W.ref.lowerPush W.ref.upperPush C.a
      (fun i : Fin (n+1) => (C.atLevel (n+1) (i.val+1)).b) d (fun _ => T) :=
    section6_referenceProjectedPrefix W.equations (fun k hk => (hCoeff k hk).1)
      (fun k hk => (hCoeff k hk).2.2.2) _ rfl (fun i => (hCoeff i.val i.isLt).2.1.symm)
      d T (W.bottom T)
  let Za (p : Section6InitialArray I.carrier n) (i : Fin (n+1)) :=
    section6RowCorner d i.val (section6InitialRow W.z n i.val p).val
  have hZa : Measurable Za := Measurable.of_eval fun i =>
    ((measurable_section6RowCorner d i.val).comp measurable_subtype_coe).comp
      (measurable_section6InitialRow W.z n i.val)
  obtain ⟨stage, hStage, hStageSupport⟩ := section6_existsEdgeInitialStage D Za hZa (fun p i => by
    cases d <;> exact (section6InitialRow W.z n i.val p).property.2 _)
  let label (ω : Section6CanonicalSample m) := stage ω.1
  have hLa : Measurable[F 0] label := hStage.comp (initialProductCompleteFiltration_initial_measurable m
    (constructedBrownianDriverMeasure (BrownianGTDriverIndex n))
    (constructedBrownianDriverFiltration (BrownianGTDriverIndex n)))
  have hStart : ∀ᵐ ω ∂μ, ∀ i : Fin (n+1), Z 0 ω i = Za ω.1 i :=
    ae_all_iff.mpr fun i => (W.equations.row i.val (Nat.le_of_lt_succ i.isLt)).initial.mono
      fun _ hi => congrArg (section6RowCorner d i.val) hi
  have hSupport : ∀ᵐ ω ∂μ, ∀ i, Z 0 ω i ∈ Icc (D.lower (label ω)) (D.upper (label ω)) :=
    hStart.mono fun ω hw i => (hw i).symm ▸ hStageSupport ω.1 i
  have hL : Measurable label := hLa.mono (F.le 0) le_rfl
  let ρ := μ.map label
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  let J := section6InitialFibre μ label
  have hMix : μ = J ∘ₘ ρ := section6InitialFibre_mixture μ label hL
  have lift {p : Section6CanonicalSample m → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
      ∀ᵐ k ∂ρ, ∀ᵐ ω ∂J k, p ω := Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  have hFib := section6InitialFibre_ae μ label hL
  have hPrefixFib := section6ProjectedPrefix_on_initialFibre ρ J hMix hPrefix
  have hFDD : ∀ᵐ k ∂ρ, HasMarkovFiniteDimensionalLaws (J k) Z ((J k).map (Z 0)) S := by
    filter_upwards [hFib, hPrefixFib, lift hSupport, lift hLive, lift hWeak]
      with k hk hPrefixK hSupportK hLiveK hWeakK
    have hMass : μ {ω | ω.1 ∈ stage ⁻¹' {k}} ≠ 0 := hk.1
    have hCond : J k = μ[|{ω | ω.1 ∈ stage ⁻¹' {k}}] := hk.2.1
    have hRaw := section6Conditioned_canonicalDriver m W.z (stage ⁻¹' {k})
      (hStage (measurableSet_singleton k)) hMass
    have hDrivers := section6Conditioned_canonicalEdgeCompleted m W.z (stage ⁻¹' {k})
      (hStage (measurableSet_singleton k)) hMass d
    dsimp only at hRaw hDrivers
    rw [← hCond] at hRaw hDrivers
    let Q := J k
    let : IsProbabilityMeasure Q.completion := completion_probability Q
    let qB := hRaw.2.1
    let qInd := hRaw.2.2.2.1
    let Z' (t : ℝ≥0) (ω : NullMeasurableSpace (Section6CanonicalSample m) Q) := Z t ω
    have hCompact : ∀ᵐ ω ∂Q.completion, ∀ i,
        Z' 0 ω i ∈ Icc (D.lower k) (D.upper k) := by
      filter_upwards [hSupportK, hk.2.2] with ω hw hLabel
      exact hLabel ▸ hw
    have hComplete := section6CanonicalProjectedEdge_markov_of_compactStart
      (hB := fun i j => completedPrefixDriver_isBrownian (qB i j) (c.2.1 i j))
      (hBa := fun i j => completedPrefixFiltration_adapted (P := Q) (c.2.1 i j))
      (hind := fun i j => completedPrefixDriver_increment_indep (qInd i j))
      h d (fun U hU => completedPrefixFiltration_null_initial (P := Q) (ℱ := F) U hU)
      (fun i t ω => X i t ω) (fun i t ω => W.ref.lowerPush i t ω)
      (fun i t ω => W.ref.upperPush i t ω)
      (fun i t => ((W.ref i).adapted t).mono
        (le_nullAugmentedFiltration (completionFiltration F Q) Q.completion t))
      (hPrefixK qB qInd) hLiveK _ isCompact_Icc (D.inside k) hCompact hWeakK
      (fun i => hDrivers.1 i.succ i.castSucc (ne_of_gt Fin.castSucc_lt_succ)) hDrivers.2.1
      (fun i j _ => hDrivers.2.2 i j) S hS
    change HasMarkovFiniteDimensionalLaws Q.completion Z' (Q.completion.map (Z' 0)) S at hComplete
    let e (ω : NullMeasurableSpace (Section6CanonicalSample m) Q) : Section6CanonicalSample m := ω
    have he := completion_toRaw_measurePreserving Q
    have hMapped := hComplete.map_measurable_readout e he.measurable Z hZ
    have hMapped₀ : Q.completion.map (Z' 0) = Q.map (Z 0) := by
      change Q.completion.map (Z 0 ∘ e) = _
      rw [← Measure.map_map (hZ 0) he.measurable, he.map_eq]
    rw [he.map_eq, hMapped₀] at hMapped
    exact hMapped
  let Λ := J.map (Z 0)
  have hΛ : Λ ∘ₘ ρ = μ.map (Z 0) := by
    rw [show Λ = J.map (Z 0) from rfl, ← Measure.map_comp ρ J (hZ 0), ← hMix]
  have hFDD' : ∀ᵐ k ∂ρ, HasMarkovFiniteDimensionalLaws (J k) Z (Λ k) S := by
    filter_upwards [hFDD] with k hk
    simpa only [Λ, Kernel.map_apply _ (hZ 0)] using hk
  have hMixed := hasMarkovFiniteDimensionalLaws_initialMixture ρ J Λ Z hZ S hFDD'
  rwa [hΛ, ← hMix, hInit, hZeq] at hMixed

/-- The same array supplies the full reflected position law for both edges
of any strict-top initial distribution. -/
theorem Section6StandingCornerLaws.reference_edge {h : Standing I C (n+1)}
    {ν : Measure (GTInteriorRow I.carrier n)} [IsProbabilityMeasure ν]
    (L : Section6StandingCornerLaws h ν) (d : Direction) :
    (section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)).map
      (section6ReferenceEdgePath (n := n) d L.reference.ref) = L.edgeLaw d := by
  let μ := section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)
  let R := L.reference
  have hInterior : ∀ᵐ ω ∂μ, ∀ t (i : Fin (n+1)),
      section6RowCorner d i.val (R.ref.raw i.val t ω) ∈ I.carrier := by
    rcases eq_zero_or_pos n with rfl | hn
    · have hAll := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_interiorStrictChamber I.isOpen_carrier 1).isLocallyClosed
      have hp : ∀ᵐ ω ∂μ, ∀ t, (R.ref 0).continuousPath ω t ∈ interiorStrictChamber I.carrier 1 := by
        apply (ae_map_iff (R.ref 0).continuousPath_measurable.aemeasurable hAll).1
        exact L.top_reference ▸ L.top_physical
      filter_upwards [hp, (R.ref 0).continuousPath_eq] with ω hOpen hEq t i
      have he : i = 0 := by omega
      subst i
      have ht := hOpen t
      rw [hEq t] at ht
      cases d <;> exact ht.2 _
    · exact section6_referenceEdge_interior R.equations hn
        (fun k hk => (section6StandingCoeff_parameters h hk).2.2.1) d
  let E := section6ReferenceEdgePath (n := n) d R.ref
  have hE : Measurable E := measurable_section6ReferenceEdgePath d R.ref
  have hFDD : HasMarkovFiniteDimensionalLaws (μ.map E) (fun t f => f t)
      (section6StandingEdgeLink h d ∘ₘ ν) (L.reflected d) := by
    apply HasMarkovFiniteDimensionalLaws.map_measurable_readout E hE
      (fun t f => f t) (fun t => ContinuousMap.measurable_eval t)
    apply (section6StandingReference_mixedEdge h d ν (L.reflected d) (L.reflected_rows d)
      R hInterior).congr_observations
    intro t
    filter_upwards [section6ReferenceEdgePath_ae (n := n) d R.ref] with ω he
    funext i
    exact (section6EdgeProjection_lowerRowsAt d R.ref.raw t ω n i).trans (he t i).symm
  let : IsProbabilityMeasure (μ.map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (L.edgeLaw d) := L.edge_probability d
  exact measure_eq_of_common_markovFDD_readout (μ.map E) (L.edgeLaw d) _ _
    (fun t => ContinuousMap.measurable_eval t) (fun t => ContinuousMap.measurable_eval t)
    id measurable_id (fun _ => ae_of_all _ fun _ => rfl) (fun _ => ae_of_all _ fun _ => rfl)
    (section6StandingEdgeLink h d ∘ₘ ν) (L.reflected d) hFDD (L.edge_fdd d)

/-- Corollary 6.8 with both full position laws realized by projections of
one original Gibbs array, for every strict initial distribution. -/
theorem section6_corollary68_same_array_of_standing (h : Standing I C (n+1))
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] :
    ∃ L : Section6StandingCornerLaws h ν, ∀ d,
      (section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)).map
        (section6ReferenceEdgePath (n := n) d L.reference.ref) = L.edgeLaw d ∧
      L.topLaw.map (section6CornerPath d) = (L.edgeLaw d).map section6LastPath := by
  obtain ⟨L⟩ := section6_corollary68_of_standing h ν
  refine ⟨L, fun d => ⟨L.reference_edge d, ?_⟩⟩
  rw [L.top_reference, ← L.reference_edge d,
    Measure.map_map (measurable_section6CornerPath d) (L.reference.ref n).continuousPath_measurable,
    Measure.map_map measurable_section6LastPath (measurable_section6ReferenceEdgePath d L.reference.ref)]
  exact section6_referenceCorner_pathLaw (n := n) d L.reference.ref

end ExactSolIPS.Reuse
