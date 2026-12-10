import Section6StandingIntertwining
import Section6CompactAction
import Section6InverseLaw

/-! Equation (104) of arXiv:2210.12450v2 for the canonical strict Doob
semigroup, its uniform Gibbs right-edge link and the actual reflected law. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Equation (104) under Definition 1.1, for every nonnegative time and
strict top start. The ascending reflected family has the exact rows (40),
including weakly ordered starting positions. -/
theorem section6_equation104_of_standing
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ S : MarkovTransitionFamily (GTPhysicalRow n),
      (∀ s t, S.kernel s t = S.kernel 0 (t-s)) ∧
      Section6ReflectedRows h .up S ∧
      ∀ (t : ℝ≥0) (f : GTPhysicalRow n → ℝ), Continuous f → HasCompactSupport f →
        ∀ x : GTInteriorRow I.carrier n,
          section6RightEdgeInverse (fun z => by
            classical
            exact if hz : strictChamber I z then
              ∫ y, f y ∂(section6StandingEdgeLink h .up ∘ₖ (section6StandingDoobRows h n).kernel 0 t)
                ⟨z,hz.2,hz.1⟩
            else 0) x.val = ∫ y, f y ∂S.kernel 0 t x.val := by
  obtain ⟨S, hElapsed, hRows, hInter⟩ := section6_proposition65_of_standing h
  refine ⟨S .up, hElapsed .up, hRows .up, ?_⟩
  intro t f hf hCompact x
  exact @section6_equation104_of_reflectedLaw I C n h (section6StandingLinks h)
    (section6StandingLinks_markov h) (section6StandingLinks_apply h)
    (section6StandingDoobRows h n) (S .up) t
    (fun ht z hz => by simpa only [tsub_zero] using hRows .up 0 t ht z hz)
    (hInter .up t) f hf hCompact x

/-- The right edge of the flat Doob–Gibbs array law is obtained by composing
the strict top law with the Gibbs edge link. -/
private theorem section6FlatJointLaw_map_rightEdge
    {I : Set ℝ} {n : ℕ} (ρ : Measure (GTInteriorRow I n)) [IsFiniteMeasure ρ]
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)] :
    (section6FlatJointLaw ρ link).map (reflectedArrayEdge .up) =
      section6EdgeLink (lowerRowsLink link n) .up ∘ₘ ρ := by
  let F := mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n
  have hF : Measurable F := measurable_mapRowArray (fun _ => Subtype.val)
    (fun _ => measurable_subtype_coe) n
  have he := (continuous_section6ArrayEdge (n+1)).measurable
  rw [section6FlatJointLaw, Measure.map_map he (section6RowsArrayEquiv n).measurable,
    Measure.map_map (he.comp (section6RowsArrayEquiv n).measurable) hF,
    section6EdgeLink_comp_apply]
  congr 1
  funext z
  exact section6PinnedRowsArray_rightEdge n (F z)

private theorem section6RightEdgeInverse_congr_on_strict
    {I : Interval} {n : ℕ} {f g : GTPhysicalRow n → ℝ}
    (hfg : EqOn f g {z | strictChamber I z}) (x : GTInteriorRow I.carrier n) :
    section6RightEdgeInverse f x.val = section6RightEdgeInverse g x.val := by
  have hMul : EqOn (fun z => f z * vandermonde z) (fun z => g z * vandermonde z)
      {z | strictChamber I z} := fun z hz => congrArg (· * vandermonde z) (hfg hz)
  unfold section6RightEdgeInverse section6NormalizedNegativeDerivatives
  rw [coordinateDerivativeProduct_congrOn rightEdgeDerivativeOrders (isOpen_strictChamber I (n+1))
    hMul (n+1) ⟨x.property.2,x.property.1⟩]

set_option maxHeartbeats 1500000 in
private theorem section6_signedRightEdgeMarginal_of_rows
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (S : MarkovTransitionFamily (GTPhysicalRow n)) (hRows : Section6ReflectedRows h .up S)
    (t : ℝ≥0) (ht : 0 < t)
    (hInter : section6StandingEdgeLink h .up ∘ₖ (section6StandingDoobRows h n).kernel 0 t =
      S.kernel 0 t ∘ₖ section6StandingEdgeLink h .up) (x : GTInteriorRow I.carrier n) :
    ((reflectedArrayReference I (n+1)).withDensityᵥ
      (reflectedArrayDensity (ipsEdge_constructedLevelTransitions h) x.val t)).map
        (reflectedArrayEdge .up) = (S.kernel 0 t x.val).toSignedMeasure := by
  classical
  obtain ⟨P, link, _, hLink, _, hTop, hInverse⟩ := section6_proposition67_of_standing h
  have hLinks : link = section6StandingLinks h := by
    funext j
    apply Kernel.ext
    intro u
    apply (MeasurableEmbedding.subtype_coe
      (isOpen_interiorStrictChamber I.isOpen_carrier (j+1)).measurableSet).map_injective
    rw [hLink j u, section6StandingLinks_apply h j u]
  rw [hLinks] at hInverse
  have hP (z : GTInteriorRow I.carrier n) :
      P.kernel 0 t z = (section6StandingDoobRows h n).kernel 0 t z := by
    apply (MeasurableEmbedding.subtype_coe
      (isOpen_interiorStrictChamber I.isOpen_carrier (n+1)).measurableSet).map_injective
    rw [hTop 0 t ht z, section6StandingDoobRows_topDensity h 0 t ht z, section6_levelDensity_top]
  let L := section6StandingEdgeLink h .up
  let e := reflectedArrayEdge .up (N := n+1)
  have he : Measurable e := (continuous_section6ArrayEdge (n+1)).measurable
  have hComp (z : GTInteriorRow I.carrier n) :
      (section6FlatJointLaw (P.kernel 0 t z) (section6StandingLinks h)).map e = (S.kernel 0 t ∘ₖ L) z := by
    have hMap := @section6FlatJointLaw_map_rightEdge I.carrier n (P.kernel 0 t z)
      inferInstance (section6StandingLinks h) (section6StandingLinks_markov h)
    rw [hMap, hP z]
    change L ∘ₘ ((section6StandingDoobRows h n).kernel 0 t z) = _
    rw [← Kernel.comp_apply, hInter]
  ext B hB
  rw [VectorMeasure.map_apply _ he hB, Measure.toSignedMeasure_apply_measurable hB]
  let f : GTPhysicalRow n → ℝ := B.indicator 1
  let a (w : GTPhysicalRow n) := ∫ y, f y ∂S.kernel 0 t w
  have hf : Measurable f := measurable_const.indicator hB
  have hBound (w : GTPhysicalRow n) : ‖f w‖ ≤ (1 : ℝ) := by
    by_cases hw : w ∈ B <;> simp [f, hw]
  have hRows0 (w : GTPhysicalRow n) (hw : Direction.up.chamber I w) :
      S.kernel 0 t w = (reflectedTransitionMeasure .up I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant .up
          (ipsEdge_constructedLevelTransitions h) t w y)) := by
    simpa only [tsub_zero] using hRows 0 t ht w hw
  have ha : ContinuousOn a {w | Direction.up.chamber I w} :=
    section6_reflectedAction_continuousOn_boundedTest h .up t ht S hRows0 f hf hBound
  let g (z : GTPhysicalRow n) := if hz : strictChamber I z then
    (section6FlatJointLaw (P.kernel 0 t ⟨z,hz.2,hz.1⟩) (section6StandingLinks h) (e ⁻¹' B)).toReal
    else 0
  let k (z : GTPhysicalRow n) := if hz : strictChamber I z then ∫ w, a w ∂L ⟨z,hz.2,hz.1⟩ else 0
  have hgk : EqOn g k {z | strictChamber I z} := by
    intro z hz
    have hZ : strictChamber I z := hz
    dsimp only [g, k]
    rw [dite_eq_left hZ, dite_eq_left hZ, ← Measure.map_apply he hB, hComp]
    change ((S.kernel 0 t ∘ₖ L) ⟨z,hZ.2,hZ.1⟩).real B = _
    rw [← integral_indicator_one hB]
    exact Kernel.integral_comp ((integrable_const (1 : ℝ)).indicator hB)
  have hK : section6RightEdgeInverse k x.val = a x.val :=
    @section6_lemma66_actualGibbs I n (section6StandingLinks h) (section6StandingLinks_markov h)
      (section6StandingLinks_apply h) a ha x
  calc
    _ = section6RightEdgeInverse g x.val := (hInverse t ht x (e ⁻¹' B) (he hB)).symm
    _ = section6RightEdgeInverse k x.val := section6RightEdgeInverse_congr_on_strict hgk x
    _ = a x.val := hK
    _ = _ := integral_indicator_one hB

/-- For every positive time and strict top start, the ascending right-edge
pushforward of the signed law (45) is the reflected transition (40). -/
theorem section6_signedRightEdgeMarginal_of_standing
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ S : MarkovTransitionFamily (GTPhysicalRow n),
      (∀ s t, S.kernel s t = S.kernel 0 (t-s)) ∧ Section6ReflectedRows h .up S ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ x : GTInteriorRow I.carrier n,
        ((reflectedArrayReference I (n+1)).withDensityᵥ
          (reflectedArrayDensity (ipsEdge_constructedLevelTransitions h) x.val t)).map
            (reflectedArrayEdge .up) = (S.kernel 0 t x.val).toSignedMeasure := by
  obtain ⟨S, hElapsed, hRows, hInter⟩ := section6_proposition65_of_standing h
  exact ⟨S .up, hElapsed .up, hRows .up,
    fun t ht => section6_signedRightEdgeMarginal_of_rows h (S .up) (hRows .up) t ht (hInter .up t)⟩

end ExactSolIPS.Reuse
