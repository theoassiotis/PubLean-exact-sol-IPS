import ConstructedPaperProcessesConsumer
import CanonicalCommonEntranceConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingReadout

/-! The transition kernels of Proposition 6.5, identified with the actual
strict Vandermonde Doob and one-sided reflected determinant laws. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal
open CanonicalCommonEntrance

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "driverMeasure" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "driverFiltration" => constructedBrownianDriverFiltration (Fin (n+1))

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- Both reflected semigroups in (97)–(98) use the actual densities of their
rank-dependent diffusions. The starting chamber is weak, including ties. -/
theorem section6_exists_reflectedMarkovFamily
    (h : Standing I C (n+1)) (d : Direction) :
    ∃ M : MarkovTransitionFamily (Fin (n+1) → ℝ),
      ∀ (s t : ℝ≥0), s < t → ∀ x, d.chamber I x →
        M.kernel s t x = (reflectedTransitionMeasure d I (n+1)).withDensity
          (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
            (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) x y)) := by
  let D := ipsEdgeSourceData_of_standing h
  let v : I.carrier := ⟨Classical.choose h.2, D.anchor_mem⟩
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hLo,hHi⟩ := ipsEdgeFellerTests v h.1 hSigma
  have hStart : (fun _ : Fin (n+1) => v.val) ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact ⟨fun _ => v.property, by cases d <;> intro i j _ <;> exact le_rfl⟩
  obtain ⟨_, M, hRows, _, _, _⟩ := D.propositions41_42 v hLo hHi (ipsEdgeSide d) _ hStart
  refine ⟨M, ?_⟩
  intro s t hst x hx
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  rw [hRows s t hst x hxW, ipsEdgeStrictInterior_eq, reflectedTransitionMeasure_eq_strict]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_strictReflectedTransitionChamber d I (n+1))]
    with y hy
  congr 1
  apply ipsEdgeDeterminant_eq d _ D.density _ x y hy.1
  intro i
  exact ipsEdgeDensity_eq_of_coordinateKernel D _ i (t-s) (tsub_pos_of_lt hst) ⟨x i,hx.1 i⟩
    (ipsEdge_constructedLevelTransitions_coordinateKernel h i (t-s) ⟨x i,hx.1 i⟩)

/-- Complete the exact edge laws on the ambient coordinate space without
changing a row on the weak physical chamber. This exposes elapsed-time
homogeneity needed by Corollary 6.8. -/
theorem section6_exists_elapsedReflectedMarkovFamily
    (h : Standing I C (n+1)) (d : Direction) :
    ∃ M : MarkovTransitionFamily (Fin (n+1) → ℝ),
      (∀ s t, M.kernel s t = M.kernel 0 (t-s)) ∧
      ∀ (s t : ℝ≥0), s < t → ∀ x, d.chamber I x →
        M.kernel s t x = (reflectedTransitionMeasure d I (n+1)).withDensity
          (fun y => ENNReal.ofReal (reflectedTransitionDeterminant d
            (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) x y)) := by
  obtain ⟨M,hM⟩ := section6_exists_reflectedMarkovFamily h d
  let D := {x : Fin (n+1) → ℝ | d.chamber I x}
  have hD : MeasurableSet D := by
    change MeasurableSet {x : Fin (n+1) → ℝ | d.chamber I x}
    rw [← ipsEdgeWeakInterior_eq]
    exact measurableSet_edgeWeakInterior (ipsEdgeSide d) I.measurableSet_carrier
  let G (t : ℝ≥0) := M.kernel 0 t
  have hSupp (t : ℝ≥0) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ D) :
      ∀ᵐ y ∂G t x, y ∈ D := by
    change ∀ᵐ y ∂M.kernel 0 t x, d.chamber I y
    rw [hM 0 t ht x hx, reflectedTransitionMeasure_eq_strict]
    refine ((ae_restrict_mem (measurableSet_strictReflectedTransitionChamber d I (n+1))).mono
      ?_).filter_mono ((withDensity_absolutelyContinuous _ _).ae_le)
    intro y hy
    cases d
    · exact ⟨hy.1,hy.2.monotone⟩
    · exact ⟨hy.1,hy.2.antitone⟩
  have hComp (s : ℝ≥0) (hs : 0 < s) (t : ℝ≥0) (ht : 0 < t)
      (x : Fin (n+1) → ℝ) (hx : x ∈ D) : (G t ∘ₖ G s) x = G (s+t) x := by
    have hRow : ∀ᵐ y ∂G s x, G t y = M.kernel s (s+t) y := by
      filter_upwards [hSupp s hs x hx] with y hy
      change M.kernel 0 t y = M.kernel s (s+t) y
      rw [hM 0 t ht y hy, hM s (s+t) (lt_add_of_pos_right s ht) y hy,
        tsub_zero, add_tsub_cancel_left]
    change G t ∘ₘ G s x = _
    rw [Measure.comp_congr hRow, ← Kernel.comp_apply,
      M.composition 0 s (s+t) bot_le le_self_add]
  let S := completedEdgeMarkovFamily G hD (fun _ _ _ _ => measure_univ) hSupp hComp
  refine ⟨S, fun s t => by simp [S,completedEdgeMarkovFamily], ?_⟩
  intro s t hst x hx
  change completedEdgeTimeKernel G hD (t-s) x = _
  have hxD : x ∈ D := hx
  rw [completedEdgeTimeKernel_apply (tsub_pos_of_lt hst) hxD]
  simpa only [G,tsub_zero] using hM 0 (t-s) (tsub_pos_of_lt hst) x hx

/-- The conservative strict top-row semigroup in (97)–(98) has the literal
density (24) with the rank-(N) generator. Elapsed time is explicit. -/
theorem section6_exists_strictDoobMarkovFamily
    (h : Standing I C (n+1)) :
    ∃ P : MarkovTransitionFamily (interiorStrictChamber I.carrier (n+1)),
      (∀ s t, P.kernel s t = P.kernel 0 (t-s)) ∧
      ∀ (s t : ℝ≥0), s < t → ∀ x,
        Measure.map Subtype.val (P.kernel s t x) =
          (chamberLebesgue I (n+1)).withDensity
            (fun y => ENNReal.ofReal (doobDensity C
              ((ipsEdge_constructedLevelTransitions h) (Fin.last n)).density (t-s : ℝ≥0) x.val y)) := by
  let D := ipsEdgeSourceData_of_standing h
  let i : Fin (n+1) := Fin.last n
  let H := constructedRankFamily D i
  let hNull := drivers.2.2.2.2.2
  let Ctop := C.atLevel (n+1) (i.val+1)
  let R := scalarRegularOfPositive I Ctop h.1
  let W (y : interiorStrictChamber I.carrier (n+1)) := ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
  let Q (t : ℝ≥0) := actualFellerKMDoobKernel H R hNull D.anchor_mem one_pos t
    (fellerDoobEigenvalue (vandermondeEigenvalue Ctop (n+1)) t) W
  have hQ : Q 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Q t)) ∧
      ∀ s t, Q (s+t) = Q t ∘ₖ Q s :=
    canonicalVandermondeDoob_semigroup h i H hNull D.anchor_mem one_pos
  let P := OneWallRegularTwoLevelStage.elapsedTransitionFamily Q hQ
  refine ⟨P, fun s t => by simp [P, OneWallRegularTwoLevelStage.elapsedTransitionFamily], ?_⟩
  intro s t hst x
  change Measure.map Subtype.val (Q (t-s) x) = _
  have hTop : C.atLevel (n+1) (i.val+1) = C := by
    cases C
    simp [i, Coefficients.atLevel]
  let p : ScalarDensity := ((ipsEdge_constructedLevelTransitions h) i).density
  change Measure.map Subtype.val (Q (t-s) x) =
    (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal (doobDensity C p (t-s : ℝ≥0) x.val y))
  calc
    _ = (chamberLebesgue I (n+1)).withDensity
        (fun y => ENNReal.ofReal (doobDensity Ctop p (t-s : ℝ≥0) x.val y)) :=
      actualVandermondeDoob_map_eq_ips h i H hNull D.anchor_mem one_pos (tsub_pos_of_lt hst) x
    _ = _ := congrArg (fun c => (chamberLebesgue I (n+1)).withDensity
      (fun y => ENNReal.ofReal (doobDensity c p (t-s : ℝ≥0) x.val y))) hTop

end ExactSolIPS.Reuse
