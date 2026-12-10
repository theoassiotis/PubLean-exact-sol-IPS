import Section6GibbsDensity
import ConstructedPaperProcessesConsumer
import Section6ActualSemigroups
import Section6DonorGibbs
import CanonicalScalarDerivativeConsumer

/-! The event-level inverse applied to the actual positive-time array law,
as in Proposition 6.7 of arXiv:2210.12450v2. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

private theorem section6_integrable_doobGibbsDensity {I : Interval} {C : Coefficients} {n : ℕ}
    (p : LevelTransitions I C (n+1)) (hBounds : ReflectedStartDerivativeBounds p)
    (t : ℝ) (ht : 0 < t) (x : GTInteriorRow I.carrier n) :
    Integrable (section6DoobGibbsDensity p t x.val) (reflectedArrayReference I (n+1)) := by
  let f (i : Fin (n+1)) := levelDensity p (n+1) t (x.val i)
  have hInt := integrable_reflectedArrayDeterminantDensity_of_moments I f (fun i => by
    simpa only [f, levelStartDerivative, iteratedDeriv_zero] using!
      (hBounds (n+1) 0 (Nat.succ_pos _) le_rfl t ht (x.val i) (x.property.2 i)).1)
  have hX : ExactSolIPS.vandermonde x.val ≠ 0 :=
    (vandermonde_pos_of_strictMono x.property.1).ne'
  have hProfile : section6DoobGibbsDensity p t x.val =
      fun A => (Real.exp (-t * vandermondeEigenvalue C (n+1)) * section6FibreNormalizer (n+1) /
        ExactSolIPS.vandermonde x.val) * reflectedArrayDeterminantDensity I f A := by
    funext A
    have h := section6DoobGibbsDensity_mul_vandermonde p t A (x := x.val) ⟨x.property.2,x.property.1⟩
    change section6DoobGibbsDensity p t x.val A * ExactSolIPS.vandermonde x.val =
      section6CancelledDoobGibbsProfile p t x.val A at h
    rw [← eq_div_iff hX] at h
    rw [h]
    unfold section6CancelledDoobGibbsProfile
    ring
  rw [hProfile]
  exact hInt.const_mul _

private theorem section6_doobGibbsDensity_nonneg {I : Interval} {C : Coefficients} {n : ℕ}
    (p : LevelTransitions I C (n+1)) (t : ℝ) (x : GTInteriorRow I.carrier n)
    (hDoob : ∀ y, strictChamber I y → 0 ≤ doobDensity C (levelDensity p (n+1)) t x.val y)
    (A : ReflectedArray (n+1)) : 0 ≤ section6DoobGibbsDensity p t x.val A := by
  classical
  unfold section6DoobGibbsDensity
  split_ifs with hA
  · have hIn (j : Fin (n+1)) : reflectedArrayTop A j ∈ I.carrier := by
      let i : ReflectedArraySite (n+1) := ⟨Fin.last n,j⟩
      have he : reflectedArrayTop A j = A i := reflectedArrayRow_site A i
      rw [he]
      exact hA.1 i
    exact mul_nonneg (hDoob _ ⟨hIn,hA.2.strictMono_top⟩)
      (div_nonneg (section6FibreNormalizer_pos (n+1)).le
        (vandermonde_pos_of_strictMono hA.2.strictMono_top).le)
  · exact le_rfl

/-- Proposition 6.7 on Borel events for the actual top transition followed
by the pinned Gibbs link. The outside-chamber value of the differentiated
function is arbitrary. The proof uses its germ at a strict row. -/
theorem section6_proposition67_of_Doob
    {I : Interval} {C : Coefficients} {n : ℕ} (p : LevelTransitions I C (n+1))
    (hBounds : ReflectedStartDerivativeBounds p) (hLocal : ScalarStartDerivativeLocalL1 (p (Fin.last n)))
    (t : ℝ≥0) (ht : 0 < t) (P : MarkovTransitionFamily (GTInteriorRow I.carrier n))
    (hP : ∀ x, Measure.map Subtype.val (P.kernel 0 t x) = (chamberLebesgue I (n+1)).withDensity
      (fun y => ENNReal.ofReal (doobDensity C (levelDensity p (n+1)) t x.val y)))
    (hPos : ∀ (x : GTInteriorRow I.carrier n) y, strictChamber I y →
      0 ≤ doobDensity C (levelDensity p (n+1)) t x.val y)
    (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (x : GTInteriorRow I.carrier (j+1)),
      Measure.map Subtype.val (link j x) = brownianMeasure x.val)
    (x : GTInteriorRow I.carrier n) (B : Set (ReflectedArray (n+1))) (hB : MeasurableSet B) :
    section6RightEdgeInverse (fun z => by
      classical
      exact if hz : strictChamber I z then
        (section6FlatJointLaw (P.kernel 0 t ⟨z,hz.2,hz.1⟩) link B).toReal
      else 0) x.val =
      ((reflectedArrayReference I (n+1)).withDensityᵥ (reflectedArrayDensity p x.val t)) B := by
  classical
  have htR : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hX : strictChamber I x.val := ⟨x.property.2,x.property.1⟩
  let g (z : Fin (n+1) → ℝ) :=
    if hz : strictChamber I z then (section6FlatJointLaw (P.kernel 0 t ⟨z,hz.2,hz.1⟩) link B).toReal
    else 0
  let f (z : Fin (n+1) → ℝ) := ∫ A in B, section6DoobGibbsDensity p t z A ∂reflectedArrayReference I (n+1)
  have hEq : EqOn g f {z | strictChamber I z} := by
    intro z hz
    have hZ : strictChamber I z := hz
    let y : GTInteriorRow I.carrier n := ⟨z,hZ.2,hZ.1⟩
    dsimp only [g, f]
    rw [dite_eq_left hZ]
    change (section6FlatJointLaw (P.kernel 0 t y) link B).toReal = _
    rw [section6_jointLaw_eq_doobGibbsDensity p htR y _ (hP y) link hLink, withDensity_apply _ hB]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (section6_doobGibbsDensity_nonneg p t y (hPos y)))
      (section6_integrable_doobGibbsDensity p hBounds t htR y).aestronglyMeasurable.restrict).symm
  have hEqMul : EqOn (fun z => g z * ExactSolIPS.vandermonde z)
      (fun z => f z * ExactSolIPS.vandermonde z) {z | strictChamber I z} :=
    fun z hz => congrArg (· * ExactSolIPS.vandermonde z) (hEq hz)
  have hInverse : section6RightEdgeInverse g x.val = section6RightEdgeInverse f x.val := by
    simp only [section6RightEdgeInverse,section6NormalizedNegativeDerivatives]
    rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders
      (isOpen_strictChamber I (n+1)) hEqMul (n+1) hX]
  change section6RightEdgeInverse g x.val = _
  rw [hInverse, section6RightEdgeInverse_integral_doobGibbsDensity p (Nat.succ_pos _) hBounds hLocal t htR x.val hX B,
    withDensityᵥ_apply (integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x.val x.property.2 t htR) hB]


attribute [local instance] constructedBrownianDriverMeasure_probability

private theorem section6_doobDensity_nonneg_of_determinant
    {I : Interval} {C : Coefficients} {n : ℕ} (p : LevelTransitions I C (n+1))
    (t : ℝ) (ht : 0 < t) (x : GTInteriorRow I.carrier n)
    (hDet : 0 ≤ᵐ[chamberLebesgue I (n+1)] scalarTransitionDeterminant (levelDensity p (n+1)) t x.val)
    (y : Fin (n+1) → ℝ) (hy : strictChamber I y) :
    0 ≤ doobDensity C (levelDensity p (n+1)) t x.val y := by
  let i : Fin (n+1) := Fin.last n
  let q := doobDensity C (levelDensity p (n+1)) t x.val
  let T := {y : Fin (n+1) → ℝ | strictChamber I y}
  have hT : IsOpen T := isOpen_strictChamber I (n+1)
  have hi : C.atLevel (n+1) (i.val+1) = C := by cases C; simp [i,Coefficients.atLevel]
  let dens : ScalarDensity := (p i).density
  have hCont := continuousOn_doobDensity_end (p i) t ht x.val x.property.2
  change ContinuousOn (doobDensity (C.atLevel (n+1) (i.val+1)) dens t x.val) T at hCont
  rw [hi] at hCont
  have hc : ContinuousOn q T := by simpa only [q,section6_levelDensity_top] using hCont
  have hae : (fun w => max 0 (q w)) =ᵐ[(volume : Measure (Fin (n+1) → ℝ)).restrict T] q := by
    rw [chamberLebesgue, ← volume_pi] at hDet
    filter_upwards [hDet,ae_restrict_mem hT.measurableSet] with w hw hW
    apply max_eq_right
    unfold q doobDensity
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (vandermonde_pos_of_strictMono hW.2).le) (vandermonde_pos_of_strictMono x.property.1).le) hw
  have he := Measure.eqOn_open_of_ae_eq hae hT (continuousOn_const.sup hc) hc hy
  exact (le_max_left 0 (q y)).trans_eq he

private theorem section6_constructedDerivativeInputs
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (i : Fin (n+1)) : ScalarStartDerivativeLocalL1 ((ipsEdge_constructedLevelTransitions h) i) := by
  let D := ipsEdgeSourceData_of_standing h
  let p := ipsEdge_constructedLevelTransitions h
  let H := constructedRankFamily D i
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  exact canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i (p i) H hNull
    D.anchor_mem one_pos
    (fun t _ z => constructedScalarTransitions_coordinateKernel h i H hNull D.anchor_mem one_pos t z)

/-- Proposition 6.7 for the canonical strict-start transition and the actual
uniform Gibbs fibre. Both positive-time kernels and the local scalar
derivative bounds are constructed from Definition 1.1. -/
theorem section6_proposition67_of_standing
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ (P : MarkovTransitionFamily (GTInteriorRow I.carrier n))
      (link : ∀ j, Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j)),
      (∀ j, IsMarkovKernel (link j)) ∧
      (∀ j (x : GTInteriorRow I.carrier (j+1)),
        Measure.map Subtype.val (link j x) = brownianMeasure x.val) ∧
      (∀ s t, P.kernel s t = P.kernel 0 (t-s)) ∧
      (∀ s t, s < t → ∀ x, Measure.map Subtype.val (P.kernel s t x) =
        (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal
          (doobDensity C (levelDensity (ipsEdge_constructedLevelTransitions h) (n+1)) (t-s : ℝ≥0) x.val y))) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ (x : GTInteriorRow I.carrier n)
        (B : Set (ReflectedArray (n+1))), MeasurableSet B →
        section6RightEdgeInverse (fun z => by
          classical
          exact if hz : strictChamber I z then
            (section6FlatJointLaw (P.kernel 0 t ⟨z,hz.2,hz.1⟩) link B).toReal
          else 0) x.val =
          ((reflectedArrayReference I (n+1)).withDensityᵥ
            (reflectedArrayDensity (ipsEdge_constructedLevelTransitions h) x.val t)) B := by
  let p := ipsEdge_constructedLevelTransitions h
  let D := ipsEdgeSourceData_of_standing h
  let R := scalarRegularOfPositive I C h.1
  let link (j : ℕ) : Kernel (GTInteriorRow I.carrier (j+1)) (GTInteriorRow I.carrier j) :=
    gtLowerLink R (Classical.choose h.2) 1 (section6VandermondeWeight C.a C.b (Classical.choose h.2) 1)
  have hMarkov (j : ℕ) : IsMarkovKernel (link j) :=
    section6VandermondeLowerLink_isMarkov R D.anchor_mem one_pos
  have hLink (j : ℕ) (x : GTInteriorRow I.carrier (j+1)) :
      Measure.map Subtype.val (link j x) = brownianMeasure x.val :=
    section6VandermondeLowerLink_apply R D.anchor_mem one_pos x
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  let H := constructedRankFamily D
  have hLaw (i : Fin (n+1)) (t : ℝ≥0) (_ht : 0 < t) (z : I.carrier) :
      (p i).coordinateKernel t z.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) :=
    constructedScalarTransitions_coordinateKernel h i (H i) hNull D.anchor_mem one_pos t z
  have hL1 (i : Fin (n+1)) : ScalarStartDerivativeLocalL1 (p i) :=
    section6_constructedDerivativeInputs h i
  obtain ⟨hBounds,_⟩ := reflectedInputs_of_scalarStartDerivativeLocalL1 p hL1
  obtain ⟨P,hTime,hRows⟩ := section6_exists_strictDoobMarkovFamily h
  have hRows' : ∀ s t, s < t → ∀ x : GTInteriorRow I.carrier n,
      Measure.map Subtype.val (P.kernel s t x) =
        (chamberLebesgue I (n+1)).withDensity (fun y => ENNReal.ofReal
          (doobDensity C (levelDensity p (n+1)) (t-s : ℝ≥0) x.val y)) := by
    simpa only [section6_levelDensity_top] using hRows
  refine ⟨P,link,hMarkov,hLink,hTime,hRows',?_⟩
  intro t ht x B hB
  have hNN (z : GTInteriorRow I.carrier n) :
      ∀ y, strictChamber I y → 0 ≤ doobDensity C (levelDensity p (n+1)) t z.val y := by
    refine section6_doobDensity_nonneg_of_determinant p t (NNReal.coe_pos.mpr ht) z ?_
    rw [section6_levelDensity_top]
    exact (canonicalScalar_newtonInputs_of_coordinateLaw (N := n+1) h (Fin.last n) (p (Fin.last n))
      (H (Fin.last n)) hNull D.anchor_mem one_pos (hLaw (Fin.last n))).1
        t (NNReal.coe_pos.mpr ht) z.val ⟨z.property.2,z.property.1⟩
  exact section6_proposition67_of_Doob p hBounds (hL1 (Fin.last n)) t ht P
    (fun z => by simpa only [tsub_zero] using hRows' 0 t ht z) hNN link hLink x B hB


/-- At an interior weak start, including coinciding particles, use the
cancelled profile immediately before Proposition 6.7. Its differentiated
Borel-event integral gives the same finite signed measure (45). -/
theorem section6_proposition67_cancelled_of_standing
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (t : ℝ) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : Direction.up.chamber I x)
    (B : Set (ReflectedArray (n+1))) (hB : MeasurableSet B) :
    let p := ipsEdge_constructedLevelTransitions h
    section6NormalizedNegativeDerivatives
      (fun z => ∫ A in B, section6CancelledDoobGibbsProfile p t z A ∂reflectedArrayReference I (n+1)) x =
        ((reflectedArrayReference I (n+1)).withDensityᵥ (reflectedArrayDensity p x t)) B := by
  intro p
  have hLoc (i : Fin (n+1)) : ScalarStartDerivativeLocalL1 (p i) :=
    section6_constructedDerivativeInputs h i
  obtain ⟨hBounds,_⟩ := reflectedInputs_of_scalarStartDerivativeLocalL1 p hLoc
  rw [section6NormalizedNegativeDerivatives_integral_cancelledDoobGibbsProfile
    p (Nat.succ_pos _) hBounds (hLoc (Fin.last n)) t ht x hx.1 B,
    withDensityᵥ_apply (integrable_reflectedArrayDensity_of_startDerivativeBounds p hBounds x hx.1 t ht) hB]

end ExactSolIPS.Reuse
