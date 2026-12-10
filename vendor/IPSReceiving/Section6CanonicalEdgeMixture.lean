import Section6ActualSemigroups
import InterlacingDiffusions.Stochastic.ContinuousPathLawMeasurableRaw
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The reflected IPS in Corollary 6.8 has a continuous position law
for any weakly ordered initial distribution. The law is the Borel mixture
of the actual reflected diffusions with deterministic initial rows. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "Physical" => (Fin (n+1) → ℝ)
local notation "Path" => C(ℝ≥0, Fin (n+1) → ℝ)
local notation "P" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "F" => constructedBrownianDriverFiltration (Fin (n+1))

attribute [local instance] constructedBrownianDriverMeasure_probability

private theorem section6_weakChamber_locallyClosed (I : Interval) (n : ℕ)
    (dir : Direction) : IsLocallyClosed {x : Fin (n+1) → ℝ | dir.chamber I x} := by
  have hCarrier : IsOpen {x : Fin (n+1) → ℝ | ∀ i, x i ∈ I.carrier} := by
    rw [show {x : Fin (n+1) → ℝ | ∀ i, x i ∈ I.carrier} =
      ⋂ i, (fun x : Fin (n+1) → ℝ => x i) ⁻¹' I.carrier by ext x; simp]
    exact isOpen_iInter_of_finite fun i => I.isOpen_carrier.preimage (continuous_apply i)
  cases dir
  · exact hCarrier.isLocallyClosed.inter isClosed_monotone.isLocallyClosed
  · exact hCarrier.isLocallyClosed.inter isClosed_antitone.isLocallyClosed

private theorem section6_weakChamber_measurable (I : Interval) (n : ℕ)
    (dir : Direction) : MeasurableSet {x : Fin (n+1) → ℝ | dir.chamber I x} := by
  rw [← ipsEdgeWeakInterior_eq]
  exact measurableSet_edgeWeakInterior (ipsEdgeSide dir) I.measurableSet_carrier

set_option maxHeartbeats 2500000 in
/-- The actual deterministic-start reflected equation, including initial
contacts, gives a continuous law with the common family of reflected rows. -/
theorem section6_existsReflectedContinuousLaw_of_point
    (h : Standing I C (n+1)) (dir : Direction)
    (M : MarkovTransitionFamily Physical)
    (hM : ∀ (s t : ℝ≥0), s < t → ∀ w, dir.chamber I w →
      M.kernel s t w = (reflectedTransitionMeasure dir I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant dir
          (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) w y)))
    (x : Physical) (hx : dir.chamber I x) :
    ∃ Q : Measure Path, IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, dir.chamber I (f t)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => f t) (Measure.dirac x) M := by
  let D := ipsEdgeSourceData_of_standing h
  let side := ipsEdgeSide dir
  let v : I.carrier := ⟨Classical.choose h.2,D.anchor_mem⟩
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hLo,hHi⟩ := ipsEdgeFellerTests v h.1 hSigma
  have hxW : x ∈ edgeWeakInterior side I.carrier := by
    change x ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier
    rwa [ipsEdgeWeakInterior_eq]
  obtain ⟨W,M',hRows,_,_,hTrans⟩ := D.propositions41_42 v hLo hHi side x hxW
  have hWall (m : ℕ) : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), t ≤ m → ∀ i : Fin n,
      if side then W.path t ω i.succ ≤ W.path t ω i.castSucc
      else W.path t ω i.castSucc ≤ W.path t ω i.succ := by
    let R := (W.finitePrefix (fun _ => (m : ℝ≥0))).some
    filter_upwards [R.path_eq, R.successor_walls,
      ae_all_iff.mpr (fun i => (R.equation i).lower_bound),
      ae_all_iff.mpr (fun i => (R.equation i).upper_bound)] with ω hp hs hL hU t ht j
    by_cases hb : side = true
    · have hw : R.upper j.succ ω t = W.path t ω j.castSucc := by
        simpa only [hb,ite_true] using (hs t ht j).1
      simpa only [hb,ite_true,hp t ht j.succ,hw] using hU j.succ t ht
    · have hb' : side = false := Bool.eq_false_of_not_eq_true hb
      have hw : R.lower j.succ ω t = W.path t ω j.castSucc := by
        simpa only [hb',Bool.false_eq_true,ite_false] using (hs t ht j).1
      simpa only [hb',Bool.false_eq_true,ite_false,hp t ht j.succ,hw] using hL j.succ t ht
  have hWeak : ∀ᵐ ω ∂P, ∀ t, dir.chamber I (W.path t ω) := by
    filter_upwards [W.interior, ae_all_iff.mpr hWall] with ω hI hO t
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have hw : W.path t ω ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier :=
      ⟨hI t, hO m t hm⟩
    rwa [ipsEdgeWeakInterior_eq] at hw
  have hAdapt (t : ℝ≥0) : Measurable[ F t] (W.path t) := (W.adapted t).measurable
  have hPath (t : ℝ≥0) : Measurable (W.path t) := (hAdapt t).mono ((F).le t) le_rfl
  have hFDD : HasMarkovFiniteDimensionalLaws P W.path (Measure.dirac x) M := by
    apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ M F _ hAdapt
    · rw [Measure.map_congr W.initial, Measure.map_const, measure_univ, one_smul]
    · intro s t hst A hA
      rcases eq_or_lt_of_le hst with rfl | hs
      · rw [M.identity, Measure.id_comp]
      · rw [hTrans s t hs.le A hA]
        apply Measure.comp_congr
        have hCh := (section6_weakChamber_measurable I n dir)
        have hWeak_s : ∀ᵐ w ∂(((P).restrict A).map (W.path s)), dir.chamber I w :=
          (ae_map_iff (hPath s).aemeasurable hCh).mpr
            (ae_restrict_of_ae (hWeak.mono fun _ hw => hw s))
        filter_upwards [hWeak_s] with w hw
        have hwW : w ∈ edgeWeakInterior side I.carrier := by
          change w ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier
          rwa [ipsEdgeWeakInterior_eq]
        rw [hM s t hs w hw, hRows s t hs w hwW, reflectedTransitionMeasure_eq_strict]
        change (volume.restrict (edgeStrictInterior (ipsEdgeSide dir) I.carrier)).withDensity _ = _
        rw [ipsEdgeStrictInterior_eq]
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_strictReflectedTransitionChamber dir I (n+1))]
          with y hy
        congr 1
        apply ipsEdgeDeterminant_eq dir _ D.density _ w y hy.1
        intro i
        exact ipsEdgeDensity_eq_of_coordinateKernel D _ i (t-s) (tsub_pos_of_lt hs) ⟨w i,hw.1 i⟩
          (ipsEdge_constructedLevelTransitions_coordinateKernel h i (t-s) ⟨w i,hw.1 i⟩)
  obtain ⟨X,hX,hEq⟩ := exists_measurable_lowerContinuousPath P W.path hPath W.continuous
  let Q := (P).map X
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let ev (f : Path) (t : ℝ≥0) := f t
  have hev : Measurable ev := Measurable.of_eval ContinuousMap.measurable_eval
  have hID : IdentDistrib ev (fun ω t => W.path t ω) Q P :=
    ⟨hev.aemeasurable,(Measurable.of_eval hPath).aemeasurable,
      (Measure.map_map hev hX).trans (Measure.map_congr (hEq.mono fun _ h => funext h))⟩
  refine ⟨Q,hQ,?_,hasMarkovFiniteDimensionalLaws_of_identDistrib
    (fun t => ContinuousMap.measurable_eval t) hPath hID hFDD⟩
  have hGeo := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
    (section6_weakChamber_locallyClosed I n dir)
  apply (ae_map_iff hX.aemeasurable hGeo).mpr
  filter_upwards [hWeak,hEq] with ω hw he t
  rw [he t]
  exact hw t

set_option maxHeartbeats 1200000 in
/-- Integrate the checked deterministic-start reflected path laws against
any initial probability on the weak chamber, with the same transitions. -/
theorem section6_existsReflectedContinuousLaw_of_initial
    (h : Standing I C (n+1)) (dir : Direction)
    (M : MarkovTransitionFamily Physical)
    (hM : ∀ (s t : ℝ≥0), s < t → ∀ w, dir.chamber I w →
      M.kernel s t w = (reflectedTransitionMeasure dir I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant dir
          (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) w y)))
    (μ : Measure Physical) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, dir.chamber I w) :
    ∃ Q : Measure Path, IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, dir.chamber I (f t)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => f t) μ M := by
  let S := {w : Physical | dir.chamber I w}
  let A := ↥S
  let z : A := ⟨fun _ => Classical.choose h.2, fun _ => (Classical.choose_spec h.2).1,
    by cases dir <;> intro i j _ <;> exact le_rfl⟩
  let ρ := μ.map (observationIn z id)
  have hρm : Measurable (observationIn z id) :=
    measurable_observationIn (section6_weakChamber_measurable I n dir) z measurable_id
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hρm.aemeasurable).mpr inferInstance
  have hPoint (w : A) := section6_existsReflectedContinuousLaw_of_point h dir M hM w.val w.property
  choose ν hProb hGeo hFDD using hPoint
  let : ∀ w, IsProbabilityMeasure (ν w) := hProb
  let L : Kernel A Physical := Kernel.deterministic Subtype.val measurable_subtype_coe
  have hFDD' (w : A) : HasMarkovFiniteDimensionalLaws (ν w) (fun t f => f t) (L w) M := by
    simpa only [L,Kernel.deterministic_apply] using hFDD w
  have hν : Measurable ν := measurable_continuousPathLaw_of_markovFDD_observation_ae
    ν L M id measurable_id (fun _ t f => f t) (fun _ t => ContinuousMap.measurable_eval t)
    (fun _ _ => Eventually.of_forall fun _ => rfl) hFDD'
  let Q₀ : Kernel A Path := ⟨ν,hν⟩
  let : IsMarkovKernel Q₀ := ⟨hProb⟩
  let Q := Q₀ ∘ₘ ρ
  have hInit : L ∘ₘ ρ = μ := by
    change Kernel.deterministic (Subtype.val : A → Physical) measurable_subtype_coe ∘ₘ ρ = μ
    rw [Measure.deterministic_comp_eq_map, Measure.map_map measurable_subtype_coe hρm]
    exact (Measure.map_congr (hμ.mono fun w hw => observationIn_coe_of_mem z id w hw)).trans Measure.map_id
  have hMIX := hasMarkovFiniteDimensionalLaws_initialMixture ρ Q₀ L
    (fun t f => f t) (fun t => ContinuousMap.measurable_eval t) M (Eventually.of_forall hFDD')
  refine ⟨Q,inferInstance,?_,hInit ▸ hMIX⟩
  have hAll := OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
    (section6_weakChamber_locallyClosed I n dir)
  exact Measure.ae_comp_of_ae_ae hAll (Eventually.of_forall hGeo)

end ExactSolIPS.Reuse
