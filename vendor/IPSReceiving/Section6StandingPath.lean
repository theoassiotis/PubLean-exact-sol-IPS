import Section6StandingIntertwining
import Section6CanonicalEdgeMixture
import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartMarkov
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPositionKernel

/-! Corollary 6.8 of arXiv:2210.12450v2 as equality of continuous path
laws for the actual transition families and an arbitrary strict top law. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal
open CanonicalCommonEntrance

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

/-- Read the largest strict top particle for the ascending edge and the
smallest strict top particle for the descending edge. -/
def section6CornerPath (d : Direction) (f : GTPhysicalPath n) : C(ℝ≥0, ℝ) :=
  (⟨section6RowCorner d n, by cases d <;> exact continuous_apply _⟩ : C(GTPhysicalRow n, ℝ)).comp f

/-- Read the final level of the one-sided reflected system in (3) or (5). -/
def section6LastPath (f : GTPhysicalPath n) : C(ℝ≥0, ℝ) :=
  (⟨fun x : GTPhysicalRow n => x (Fin.last n), continuous_apply _⟩ : C(GTPhysicalRow n, ℝ)).comp f

theorem measurable_section6CornerPath (d : Direction) :
    Measurable (section6CornerPath (n := n) d) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_section6RowCorner d n).comp (ContinuousMap.measurable_eval t)

theorem measurable_section6LastPath : Measurable (section6LastPath (n := n)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply _).comp (ContinuousMap.measurable_eval t)

/-- The arbitrary initial Gibbs edge law is concentrated on the matching
weak chamber. No compact support of the strict top probability is required. -/
theorem section6StandingEdgeInitial_chamber (h : Standing I C (n+1)) (d : Direction)
    (ν : Measure (GTInteriorRow I.carrier n)) :
    ∀ᵐ w ∂(section6StandingEdgeLink h d ∘ₘ ν), d.chamber I w := by
  have hCh : MeasurableSet {w : GTPhysicalRow n | d.chamber I w} := by
    rw [← ipsEdgeWeakInterior_eq]
    exact measurableSet_edgeWeakInterior (ipsEdgeSide d) I.measurableSet_carrier
  exact Measure.ae_comp_of_ae_ae hCh (ae_of_all _ (section6StandingEdgeLink_chamber h d))

attribute [local instance] constructedBrownianDriverMeasure_probability

set_option maxHeartbeats 2000000 in
/-- A strict initial distribution gives a continuous Vandermonde Doob
law that stays in the open strict chamber at all times. -/
theorem section6_existsStandingTopContinuousLaw (h : Standing I C (n+1))
    (z : GTInteriorRow I.carrier n) (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] :
    ∃ P : Measure (GTPhysicalPath n), IsProbabilityMeasure P ∧
      (∀ᵐ f ∂P, ∀ t, f t ∈ interiorStrictChamber I.carrier (n+1)) ∧
      HasMarkovFiniteDimensionalLaws P (fun t f => observationIn z id (f t)) ν
        (section6StandingDoobRows h n) := by
  let J := interiorStrictChamber I.carrier (n+1)
  let D := ipsEdgeSourceData_of_standing h
  let j := section6StandingRank n n
  let H := constructedRankFamily D j
  let Ctop := C.atLevel (n+1) (j.val+1)
  let R := scalarRegularOfPositive I Ctop h.1
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  let η := fellerDoobEigenvalue (vandermondeEigenvalue Ctop (n+1))
  let K := section6StandingDoobRows h n
  let O (t : ℝ≥0) (f : GTPhysicalPath n) := observationIn z id (f t)
  have hOpen : IsOpen J := isOpen_interiorStrictChamber I.isOpen_carrier (n+1)
  have hEig (t : ℝ≥0) (x : J) :
      (∫⁻ y, section6PrimalWeight y ∂actualFellerKMKernel H R hNull D.anchor_mem one_pos t x) =
        η t * section6PrimalWeight x := by
    simp_rw [section6PrimalWeight_eq_IPS]
    exact actualVandermonde_eigenfunction h j H hNull D.anchor_mem one_pos t x
  have hPoint (x : J) : ∃ P : Measure (GTPhysicalPath n), IsProbabilityMeasure P ∧
      (∀ᵐ f ∂P, ∀ t, f t ∈ J) ∧ HasMarkovFiniteDimensionalLaws P O (Measure.dirac x) K := by
    obtain ⟨P, hP, hGeom, M, hM, hFDD⟩ := exists_actualLifetimeDoob_positionLaw H R hNull
      D.anchor_mem one_pos x section6PrimalWeight measurable_section6PrimalWeight
      section6PrimalWeight_pos_finite η (fellerDoobEigenvalue_zero _)
      (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _) hEig
    have hKernel : M.kernel = K.kernel := funext fun s => funext fun t => hM s t
    have hFamily : M = K := by
      generalize hM' : M = M' at hKernel ⊢
      generalize hK' : K = K' at hKernel ⊢
      cases M'
      cases K'
      cases hKernel
      rfl
    rw [hFamily] at hFDD
    refine ⟨P, hP, hGeom, hFDD.congr_observations (fun t => ?_)⟩
    filter_upwards [hGeom] with f hf
    apply Subtype.ext
    rw [observationIn_coe_of_mem x id _ (hf t), observationIn_coe_of_mem z id _ (hf t)]
  choose P hP hGeom hFDD using hPoint
  let : ∀ x, IsProbabilityMeasure (P x) := hP
  have hMeas := measurable_continuousPathLaw_of_markov
    hOpen.measurableSet z P id measurable_id K hGeom hFDD
  let B : Kernel J (GTPhysicalPath n) := ⟨P, hMeas⟩
  let : IsMarkovKernel B := ⟨hP⟩
  have hMix := continuousPath_mixture_markovFDD
    hOpen.measurableSet z P id measurable_id K hMeas hFDD ν
  refine ⟨B ∘ₘ ν, inferInstance, ?_, ?_⟩
  · exact Measure.ae_comp_of_ae_ae
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed)
      (ae_of_all _ hGeom)
  · rw [Measure.map_id] at hMix
    exact hMix

/-- Path laws attached to the original Doob and reflected semigroups. The
paths stay in their physical chambers almost surely for all times. -/
structure Section6StandingCornerLaws (h : Standing I C (n+1))
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] where
  reflected : Direction → MarkovTransitionFamily (GTPhysicalRow n)
  reflected_elapsed : ∀ d s t, (reflected d).kernel s t = (reflected d).kernel 0 (t-s)
  reflected_rows : ∀ d, Section6ReflectedRows h d (reflected d)
  reference : Section6StandingReference h ν
  topLaw : Measure (GTPhysicalPath n)
  top_reference : topLaw =
    (section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)).map
      (reference.ref n).continuousPath
  edgeLaw : Direction → Measure (GTPhysicalPath n)
  top_probability : IsProbabilityMeasure topLaw
  edge_probability : ∀ d, IsProbabilityMeasure (edgeLaw d)
  base : GTInteriorRow I.carrier n
  top_physical : ∀ᵐ f ∂topLaw, ∀ t, f t ∈ interiorStrictChamber I.carrier (n+1)
  edge_physical : ∀ d, ∀ᵐ f ∂edgeLaw d, ∀ t, d.chamber I (f t)
  top_fdd : HasMarkovFiniteDimensionalLaws topLaw
    (fun t f => observationIn base id (f t)) ν (section6StandingDoobRows h n)
  edge_fdd : ∀ d, HasMarkovFiniteDimensionalLaws (edgeLaw d) (fun t f => f t)
    (section6StandingEdgeLink h d ∘ₘ ν) (reflected d)
  corner : ∀ d, topLaw.map (section6CornerPath d) = (edgeLaw d).map section6LastPath

/-- In the reference array the corner paths coincide pathwise, so its
projected last coordinate also has the complete reflected corner law. -/
theorem Section6StandingCornerLaws.reference_corner {h : Standing I C (n+1)}
    {ν : Measure (GTInteriorRow I.carrier n)} [IsProbabilityMeasure ν]
    (W : Section6StandingCornerLaws h ν) (d : Direction) :
    (section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)).map
      (section6LastPath ∘ section6ReferenceEdgePath (n := n) d W.reference.ref) =
      (W.edgeLaw d).map section6LastPath := by
  rw [← W.corner d, W.top_reference, Measure.map_map (measurable_section6CornerPath d)
    (W.reference.ref n).continuousPath_measurable]
  exact (section6_referenceCorner_pathLaw (n := n) d W.reference.ref).symm

set_option maxHeartbeats 2500000 in
/-- Both continuous corner comparisons of Corollary 6.8. The two edges
start from the pushforward of the uniform Gibbs fibre under (94)–(96). -/
theorem section6_corollary68_of_standing (h : Standing I C (n+1))
    (ν : Measure (GTInteriorRow I.carrier n)) [IsProbabilityMeasure ν] :
    Nonempty (Section6StandingCornerLaws h ν) := by
  classical
  obtain ⟨S, hElapsed, hRows, hL⟩ := section6_proposition65_of_standing h
  obtain ⟨W⟩ := section6_existsStandingReference h ν
  choose Q hQ hCh hEdge using fun d => section6_existsReflectedContinuousLaw_of_initial h d (S d)
    (hRows d) (section6StandingEdgeLink h d ∘ₘ ν) (section6StandingEdgeInitial_chamber h d ν)
  let μ := section6CanonicalMeasure (ν ⊗ₘ lowerRowsLink (section6StandingLinks h) n)
  let X := (W.ref n).continuousPath
  have hX : Measurable X := (W.ref n).continuousPath_measurable
  let P := μ.map X
  let O (t : ℝ≥0) (f : GTPhysicalPath n) := observationIn (W.z n) id (f t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber I.isOpen_carrier (n+1)).measurableSet
      (W.z n) measurable_id).comp (ContinuousMap.measurable_eval t)
  have hXeq (t : ℝ≥0) : (fun ω => X ω t) =ᵐ[μ] W.ref.raw n t :=
    (W.ref n).continuousPath_eq.mono fun _ hw => hw t
  have hPphysical (t : ℝ≥0) : ∀ᵐ f ∂P, f t ∈ interiorStrictChamber I.carrier (n+1) := by
    apply (ae_map_iff hX.aemeasurable (ContinuousMap.measurable_eval t
      (isOpen_interiorStrictChamber I.isOpen_carrier (n+1)).measurableSet)).2
    filter_upwards [hXeq t, (W.equations.row n le_rfl).at_time t] with ω he hw
    change X ω t ∈ interiorStrictChamber I.carrier (n+1)
    rw [he]
    exact hw
  have hPFDD : HasMarkovFiniteDimensionalLaws P O ν (section6StandingDoobRows h n) := by
    apply HasMarkovFiniteDimensionalLaws.map_measurable_readout X hX O hO
    apply (section6_referenceTop_markov W.equations ν W.gibbs).congr_observations
    intro t
    filter_upwards [hXeq t] with ω he
    change observationIn (W.z n) id (W.ref.raw n t ω) = observationIn (W.z n) id (X ω t)
    rw [he]
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure P := hP
  obtain ⟨P', hP', hP'interior, hP'FDD⟩ := section6_existsStandingTopContinuousLaw h (W.z n) ν
  let : IsProbabilityMeasure P' := hP'
  have hRead {U : Measure (GTPhysicalPath n)} (t : ℝ≥0)
      (hU : ∀ᵐ f ∂U, f t ∈ interiorStrictChamber I.carrier (n+1)) :
      (fun f => (O t f).val) =ᵐ[U] fun f => f t :=
    hU.mono fun f hf => observationIn_coe_of_mem (W.z n) id (f t) hf
  have hLaw : P = P' := measure_eq_of_common_markovFDD_readout P P' O O hO hO
    Subtype.val measurable_subtype_coe (fun t => hRead t (hPphysical t))
    (fun t => hRead t (hP'interior.mono fun _ hf => hf t)) ν _ hPFDD hP'FDD
  have hPinterior : ∀ᵐ f ∂P, ∀ t, f t ∈ interiorStrictChamber I.carrier (n+1) := hLaw ▸ hP'interior
  refine ⟨⟨S, hElapsed, hRows, W, P, rfl, Q, hP, hQ, W.z n, hPinterior, hCh, hPFDD, hEdge, ?_⟩⟩
  intro d
  let : IsProbabilityMeasure (Q d) := hQ d
  apply section6_corollary68_corner P (Q d) ν (section6StandingDoobRows h n) (S d)
    (lowerRowsLink (section6StandingLinks h) n) d
    (fun s t _ => section6StandingIntertwining_twoTime h d (S d) (hElapsed d) (hL d) s t)
    O hO (fun t (f : GTPhysicalPath n) => f t) (fun t => ContinuousMap.measurable_eval t)
    hPFDD (hEdge d) (section6CornerPath d) section6LastPath (measurable_section6CornerPath d)
    measurable_section6LastPath (fun t => ?_) (fun _ => ae_of_all _ fun _ => rfl)
  filter_upwards [hPphysical t] with f hf
  change section6RowCorner d n (f t) = section6RowCorner d n (observationIn (W.z n) id (f t)).val
  rw [observationIn_coe_of_mem (W.z n) id _ hf]
  rfl

end ExactSolIPS.Reuse
