import ExactSolIPS.ReflectedTransitionTransport
import ExactSolIPS.ScalarDensityComposition
import ScalarFellerConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePropositions

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

/-- The upstream left edge is the IPS decreasing chain. -/
def ipsEdgeSide : Direction → Bool
  | .up => false
  | .down => true

theorem ipsEdgeWeakInterior_eq (d : Direction) (I : Interval) (n : ℕ) :
    edgeWeakInterior (n := n) (ipsEdgeSide d) I.carrier = {x | d.chamber I x} := by
  ext x
  cases d <;> simp [edgeWeakInterior, ipsEdgeSide, Direction.chamber,
    Fin.monotone_iff_le_succ, Fin.antitone_iff_succ_le]

theorem ipsEdgeStrictInterior_eq (d : Direction) (I : Interval) (N : ℕ) :
    edgeStrictInterior (n := N) (ipsEdgeSide d) I.carrier =
      strictReflectedTransitionChamber d I N := by
  cases d <;> rfl

theorem ipsEdgeDiffusion_eq (C : Coefficients) :
    edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂ = C.a := by
  funext z
  rw [edgeQuadraticDiffusion_eq_polynomial]
  rfl

theorem ipsEdgeDrift_eq (C : Coefficients) (n : ℕ) (i : Fin (n+1)) :
    edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ i = (C.atLevel (n+1) (i.val+1)).b := by
  funext z
  rw [edgeSourceRankDrift_eq_affine]
  simp only [edgeSourceDriftSlope, edgeSourceDriftOffset, Coefficients.atLevel, Coefficients.b]
  push_cast
  ring

                                                                 
                                                           
theorem ipsEdgeEntry_eq (d : Direction) (I : Interval) (p : ScalarDensity)
    (i j : ℕ) (t x y : ℝ) :
    edgeScalarEntryBySide (ipsEdgeSide d) I.carrier p ((i : ℤ) - j) t x y =
      reflectedDifferintegral d I j i (p t x) y := by
  rcases lt_trichotomy j i with h | h | h
  · have hm : 0 < (i : ℤ) - j := by omega
    have hPow : ((i : ℤ) - j - 1).toNat = i-j-1 := by omega
    cases d
    · simp only [ipsEdgeSide, edgeScalarEntryBySide, Bool.false_eq_true, ite_false,
        edgeLowerScalarEntry, ite_eq_left hm, hPow, reflectedDifferintegral,
        leftDifferintegral, ite_eq_left h.le]
      exact (leftIntegral_eq_closedTail I (Nat.sub_pos_of_lt h) (p t x) y).symm
    · simp only [ipsEdgeSide, edgeScalarEntryBySide, ite_true, edgeUpperScalarEntry,
        ite_eq_left hm, hPow, reflectedDifferintegral, ite_eq_left h.le]
      exact (rightIntegral_eq_closedTail I (Nat.sub_pos_of_lt h) (p t x) y).symm
  · subst j
    cases d <;> simp [ipsEdgeSide, edgeScalarEntryBySide, edgeLowerScalarEntry,
      edgeUpperScalarEntry, reflectedDifferintegral, leftDifferintegral, leftIntegral, rightIntegral]
  · have hm : ¬ 0 < (i : ℤ) - j := by omega
    have hOrder : (-((i : ℤ) - j)).toNat = j-i := by omega
    cases d
    · simp only [ipsEdgeSide, edgeScalarEntryBySide, Bool.false_eq_true, ite_false,
        edgeLowerScalarEntry, ite_eq_right hm, hOrder, reflectedDifferintegral,
        leftDifferintegral, ite_eq_right h.not_ge]
    · simp only [ipsEdgeSide, edgeScalarEntryBySide, ite_true, edgeUpperScalarEntry,
        ite_eq_right hm, hOrder, reflectedDifferintegral, ite_eq_right h.not_ge]

theorem ipsEdgeDeterminant_eq {I : Interval} {C : Coefficients} {N : ℕ}
    (d : Direction) (p : LevelTransitions I C N) (q : Fin N → ScalarDensity)
    (t : ℝ) (x y : Fin N → ℝ) (hy : ∀ j, y j ∈ I.carrier)
    (hVersion : ∀ i, EqOn ((p i).density t (x i)) (q i t (x i)) I.carrier) :
    edgeDeterminant (fun i => edgeScalarEntryBySide (ipsEdgeSide d) I.carrier (q i)) t x y =
      reflectedTransitionDeterminant d p t x y := by
  unfold edgeDeterminant rowKernelDet reflectedTransitionDeterminant
  congr 1
  ext i j
  change edgeScalarEntryBySide (ipsEdgeSide d) I.carrier (q i) ((i.val : ℤ) - j.val) t (x i) (y j) = _
  rw [ipsEdgeEntry_eq]
  exact (reflectedDifferintegral_congr_on d I j.val i.val (hVersion i) (hy j)).symm

/-- The scale normalization and the Feller anchor are the same on
the two sides of the application. -/
theorem ipsEdgeFellerTests {I : Interval} {C : Coefficients} {n : ℕ} (c : I.carrier)
    (hPos : ∀ z ∈ I.carrier, 0 < C.a z)
    (hSigma : ∀ (i : Fin (n+1)) (e : End),
      fellerSigma I (C.atLevel (n+1) (i.val+1)) c.val e = ⊤) :
    (∀ i : Fin (n+1), scalarFellerLowerSigma (edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂)
      (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ i) I.carrier c.val 1 c.val = ⊤) ∧
    (∀ i : Fin (n+1), scalarFellerUpperSigma (edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂)
      (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ i) I.carrier c.val 1 c.val = ⊤) := by
  constructor
  · intro i
    rw [ipsEdgeDiffusion_eq, ipsEdgeDrift_eq]
    exact (lowerSigma_eq_paper I (C.atLevel (n+1) (i.val+1)) hPos c.property).trans (hSigma i .lower)
  · intro i
    rw [ipsEdgeDiffusion_eq, ipsEdgeDrift_eq]
    exact (upperSigma_eq_paper I (C.atLevel (n+1) (i.val+1)) hPos c.property).trans (hSigma i .upper)

section Actual

variable {I : Interval} {C : Coefficients} {n : ℕ} {c : ℝ}

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "edgeMeasure" => constructedBrownianDriverMeasure (Fin (n+1))
local notation "edgeFiltration" => constructedBrownianDriverFiltration (Fin (n+1))

/-- Equality of the actual scalar coordinate kernels fixes the
continuous positive-time density representative needed by (40)–(41). -/
theorem ipsEdgeDensity_eq_of_coordinateKernel
    (D : ActualEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.carrier c)
    (p : LevelTransitions I C (n+1)) (i : Fin (n+1))
    (t : ℝ≥0) (ht : 0 < t) (x : I.carrier)
    (hLaw : (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t)) :
    EqOn ((p i).density t x.val) (D.density i t x.val) I.carrier := by
  let μ := (volume : Measure ℝ).restrict I.carrier
  let h₁ : (0 : ℝ) < 1 := by norm_num
  let q := actualLifetimeRegularDensity (D.families i) (D.regular i)
    drivers.2.2.2.2.2 D.anchor_mem h₁ t x.val
  have hq : D.density i t x.val = q := by
    unfold ActualEdgeSourceData.density actualEdgeRankDensity
    rw [Real.toNNReal_coe]
  rw [hq]
  have hProp := actualLifetimeRegularDensity_properties (D.families i) (D.regular i)
    drivers.2.2.2.2.2 D.anchor_mem h₁ ht
  have hEq := congrArg (fun m : Measure ℝ => m.restrict I.carrier) hLaw
  rw [(p i).coordinateKernel_density t ht x.val x.property, (hProp.1 x).2,
    restrict_withDensity I.measurableSet_carrier, restrict_withDensity I.measurableSet_carrier,
    Measure.restrict_restrict I.measurableSet_carrier, inter_self] at hEq
  have hpC : ContinuousOn ((p i).density t x.val) I.carrier :=
    ((p i).smooth t (by exact_mod_cast ht)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨x.property,hz⟩)
  have hqC : ContinuousOn q I.carrier :=
    actualLifetimeRegularDensity_continuousOn_terminal (D.families i) (D.regular i)
      drivers.2.2.2.2.2 D.anchor_mem h₁ ht x
  have hpM : AEMeasurable (fun y => ENNReal.ofReal ((p i).density t x.val y)) μ :=
    (hpC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hqM : AEMeasurable (fun y => ENNReal.ofReal (q y)) μ :=
    (hqC.aemeasurable I.measurableSet_carrier).ennreal_ofReal
  have hae := (withDensity_eq_iff_of_sigmaFinite (μ := μ) hpM hqM).mp hEq
  have hreal : (p i).density t x.val =ᵐ[μ] q := by
    filter_upwards [hae, ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y he hy
    have hqNonneg : 0 ≤ q y := hProp.2.1 x y
    simpa only [ENNReal.toReal_ofReal ((p i).nonnegative t (by exact_mod_cast ht)
      x.val x.property y hy), ENNReal.toReal_ofReal hqNonneg]
      using congrArg ENNReal.toReal he
  exact Measure.eqOn_open_of_ae_eq hreal I.isOpen_carrier hpC hqC

set_option maxHeartbeats 1200000 in
/-- Propositions 4.1 and 4.2 supply the signed fixed-time determinant law
on the actual constructed path in both IPS directions, including tied starts. -/
theorem ipsEdge_constructed_determinantLaw
    (D : ActualEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.carrier c)
    (hPos : ∀ z ∈ I.carrier, 0 < C.a z)
    (hSigma : ∀ (i : Fin (n+1)) (e : End),
      fellerSigma I (C.atLevel (n+1) (i.val+1)) c e = ⊤)
    (p : LevelTransitions I C (n+1))
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t, d.chamber I (P.path t ω)) ∧
      ∀ (t : ℝ≥0), 0 < t → HasReflectedDeterminantLaw d p x P t := by
  let v : I.carrier := ⟨c,D.anchor_mem⟩
  let drift := (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ : Fin (n+1) → ℝ → ℝ)
  let side := ipsEdgeSide d
  have hxW : x ∈ edgeWeakInterior side I.carrier := by
    change x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  obtain ⟨hl,hu⟩ := ipsEdgeFellerTests v hPos hSigma
  obtain ⟨W,M,hRows,hObs,hMark,hearlier⟩ := D.propositions41_42 v hl hu side x hxW
  let P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1) :=
    { law := edgeMeasure
      probabilityLaw := constructedBrownianDriverMeasure_probability _
      filtration := edgeFiltration
      path := W.path
      adapted := W.adapted
      continuous := W.continuous }
  refine ⟨P, ?_, ?_⟩
  · have hCap (m : ℕ) : ∀ᵐ ω ∂edgeMeasure, ∀ (t : ℝ≥0), t ≤ m → ∀ i : Fin n,
        if side then W.path t ω i.succ ≤ W.path t ω i.castSucc
        else W.path t ω i.castSucc ≤ W.path t ω i.succ := by
      let Q := (W.finitePrefix (fun _ => (m : ℝ≥0))).some
      filter_upwards [Q.path_eq, Q.successor_walls,
        ae_all_iff.mpr (fun i => (Q.equation i).lower_bound),
        ae_all_iff.mpr (fun i => (Q.equation i).upper_bound)] with ω hp hs hL hU t ht j
      by_cases hb : side = true
      · rw [ite_eq_left hb]
        have hw := (show Q.upper j.succ ω t = W.path t ω j.castSucc from
          (by simpa only [hb,ite_true] using (hs t ht j).1))
        have hh := hU j.succ t ht
        rwa [hp t ht j.succ, hw] at hh
      · rw [ite_eq_right hb]
        have hb' : side = false := Bool.eq_false_of_not_eq_true hb
        have hw := (show Q.lower j.succ ω t = W.path t ω j.castSucc from
          (by simpa only [hb', Bool.false_eq_true, ite_false] using (hs t ht j).1))
        have hh := hL j.succ t ht
        rwa [hp t ht j.succ, hw] at hh
    filter_upwards [W.initial, W.interior, ae_all_iff.mpr hCap] with ω hi hI hO
    refine ⟨hi, fun t => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have h : W.path t ω ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := ⟨hI t, hO m t hm⟩
    rw [ipsEdgeWeakInterior_eq] at h
    exact h
  intro t ht
  let S := edgeStrictInterior (n := n+1) side I.carrier
  let q := fun y => edgeDeterminant (fun i => edgeScalarEntryBySide side I.carrier (D.density i)) t x y
  have hS : S = strictReflectedTransitionChamber d I (n+1) := ipsEdgeStrictInterior_eq d I _
  have hSm : MeasurableSet S := (isOpen_edgeStrictInterior side I.isOpen_carrier).measurableSet
  have hVersion (i : Fin (n+1)) :
      EqOn ((p i).density t (x i)) (D.density i t (x i)) I.carrier :=
    ipsEdgeDensity_eq_of_coordinateKernel D p i t ht ⟨x i,hx.1 i⟩
      (hLaw i t ht ⟨x i,hx.1 i⟩)
  have hq (y : Fin (n+1) → ℝ) (hy : y ∈ S) :
      q y = reflectedTransitionDeterminant d p t x y :=
    ipsEdgeDeterminant_eq d p D.density t x y hy.1 hVersion
  have hMeasCut := measurable_actualEdgeCutDensity drift D.families D.dual D.regular
    drivers.2.2.2.2.2 D.anchor_mem (by norm_num : (0 : ℝ) < 1)
    C.a₂ C.a₁ C.a₀ (edgeSourceDriftSlope C.a₂ C.b₁) (edgeSourceDriftOffset C.a₁ C.b₀)
    (fun z _ => edgeQuadraticDiffusion_eq_polynomial C.a₀ C.a₁ C.a₂ z)
    (fun i z _ => edgeSourceRankDrift_eq_affine C.a₁ C.a₂ C.b₀ C.b₁ i z)
    (edgeSourceRankDrift_adjacent C.a₀ C.a₁ C.a₂ C.b₀ C.b₁) v
    (fun i => hl i.succ) (fun i => hu i.succ) side (show (0 : ℝ) < t by exact_mod_cast ht)
  have hMeas := hMeasCut.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hMeasIP : AEMeasurable (reflectedTransitionDeterminant d p t x) (volume.restrict S) := by
    apply hMeas.aemeasurable.congr
    filter_upwards [ae_restrict_mem hSm] with y hy
    change actualEdgeCutDensity drift D.families D.regular drivers.2.2.2.2.2 D.anchor_mem
      (by norm_num : (0 : ℝ) < 1) side t x y = _
    have hy' : y ∈ edgeStrictInterior side I.carrier := hy
    rw [actualEdgeCutDensity, ite_eq_left (And.intro hxW hy')]
    exact hq y hy
  apply hasReflectedDeterminantLaw_of_strict_withDensity d p x P t
  · rwa [← hS]
  · rw [← hS]
    intro y hy
    exact (hq y hy) ▸ (hObs t ht).1 y hy
  · rw [← hS]
    refine (hObs t ht).2.trans (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_mem hSm] with y hy using congrArg ENNReal.ofReal (hq y hy)

end Actual

#print axioms ipsEdgeEntry_eq
#print axioms ipsEdgeDeterminant_eq
#print axioms ipsEdgeFellerTests
#print axioms ipsEdgeDensity_eq_of_coordinateKernel
#print axioms ipsEdge_constructed_determinantLaw
