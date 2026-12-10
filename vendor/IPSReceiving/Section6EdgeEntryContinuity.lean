import Section6ActualSemigroups
import ExactSolIPS.ScalarDerivativeDomination
import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitiveSpatial

/-! Joint continuity of the exact reflected transition determinants at
positive lag, including weak initial orders. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal ContDiff

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

/-- Each entry of the canonical reflected transition determinant is
jointly continuous in the starting and terminal coordinates on the
physical interval at positive lag. -/
theorem section6_reflectedEntry_continuousOn
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (d : Direction) (t : ℝ≥0) (ht : 0 < t) (i j : Fin (n+1)) :
    ContinuousOn (fun z : ℝ × ℝ => reflectedDifferintegral d I j.val i.val
      (((ipsEdge_constructedLevelTransitions h) i).density t z.1) z.2) (I.carrier ×ˢ I.carrier) := by
  let D := ipsEdgeSourceData_of_standing h
  let p := ipsEdge_constructedLevelTransitions h
  let b₁ := edgeSourceDriftSlope (n := n) C.a₂ C.b₁
  let b₀ := edgeSourceDriftOffset (n := n) C.a₁ C.b₀
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  let side := ipsEdgeSide d
  have ha (x : ℝ) (_ : x ∈ I.carrier) :
      edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂ x = C.a₂*x^2+C.a₁*x+C.a₀ :=
    edgeQuadraticDiffusion_eq_polynomial _ _ _ x
  have hb (i : Fin (n+1)) (x : ℝ) (_ : x ∈ I.carrier) :
      edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ i x = b₁ i*x+b₀ i :=
    edgeSourceRankDrift_eq_affine _ _ _ _ i x
  by_cases hij : j ≤ i
  · have hC := continuousOn_actualEdgeScalarEntry_of_nonnegative_index
      _ D.families D.regular hNull D.anchor_mem one_pos
      C.a₂ C.a₁ C.a₀ b₁ b₀ ha hb side hij
    have hMap : MapsTo (fun z : ℝ × ℝ => (((t : ℝ),z.1),z.2)) (I.carrier ×ˢ I.carrier)
        ((Ioi (0 : ℝ) ×ˢ I.carrier) ×ˢ I.carrier) :=
      fun z hz => ⟨⟨NNReal.coe_pos.mpr ht,hz.1⟩,hz.2⟩
    have hc := hC.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn hMap
    apply hc.congr
    intro z hz
    change reflectedDifferintegral d I j.val i.val ((p i).density t z.1) z.2 =
      edgeScalarEntryBySide (ipsEdgeSide d) I.carrier (D.density i)
        ((i.val : ℤ) - j.val) t z.1 z.2
    rw [ipsEdgeEntry_eq]
    exact reflectedDifferintegral_congr_on d I j.val i.val
      (ipsEdgeDensity_eq_of_coordinateKernel D p i t ht ⟨z.1,hz.1⟩
        (ipsEdge_constructedLevelTransitions_coordinateKernel h i t ⟨z.1,hz.1⟩)) hz.2
  · have hji : ¬ j.val ≤ i.val := hij
    have hp : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (p i).density t z.2 z.1)
        (I.carrier ×ˢ I.carrier) :=
      ((p i).smooth t (NNReal.coe_pos.mpr ht)).comp
        (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2,hz.1⟩)
    have hSwap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (I.carrier ×ˢ I.carrier) (I.carrier ×ˢ I.carrier) :=
      fun _ hz => ⟨hz.2,hz.1⟩
    have hC := (continuousOn_iteratedDeriv_first I.isOpen_carrier hp (j.val-i.val)).comp
      continuous_swap.continuousOn hSwap
    cases d <;> simpa [reflectedDifferintegral,leftDifferintegral,hji,Function.comp_def] using hC

end ExactSolIPS.Reuse
