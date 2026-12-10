import Section6CanonicalEdgeDrivers
import Section6CanonicalCompactRows
import Section6DonorCanonical

/-! The projected edges of the fixed-top Gibbs reference array have the
same elapsed transition family as the original one-sided reflected IPS.
This gives the intertwining in (97)–(98) pointwise in the strict top row. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Multilevel
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

set_option maxHeartbeats 4800000 in
/-- Read both the Markov law and the top-to-edge intertwining from a
fixed-top reference array. The receiving family can be chosen once for
each direction, independently of the fixed top row. -/
theorem section6CanonicalReference_edge
    (h : Standing I C (n+1)) (hn : 0 < n) (dir : Direction)
    (x : GTInteriorRow I.carrier n)
    (K : ∀ k, MarkovTransitionFamily (GTInteriorRow I.carrier k))
    (link : ∀ k, Kernel (GTInteriorRow I.carrier (k+1)) (GTInteriorRow I.carrier k))
    [∀ k, IsMarkovKernel (link k)]
    (hLink : ∀ k (u : GTInteriorRow I.carrier (k+1)),
      Measure.map Subtype.val (link k u) = brownianMeasure u.val)
    (z : ∀ k, GTInteriorRow I.carrier k) (A : ℕ → MultilevelUpperCoefficients)
    (M : MarkovTransitionFamily (GTPhysicalRow n))
    (hM : ∀ (s t : ℝ≥0), s < t → ∀ w, dir.chamber I w →
      M.kernel s t w = (reflectedTransitionMeasure dir I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant dir
          (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) w y))) :
    let m := Measure.dirac x ⊗ₘ lowerRowsLink link n
    let c := section6CanonicalDriver_contract m
    let F := section6CanonicalFiltration m
    let B := section6CanonicalDriver m
    let ξ := section6CanonicalInitial m z
    ∀ (noise : ∀ k, Section6CanonicalSample m → GTPhysicalPath k)
      (ref : GTReferenceFamily (section6CanonicalMeasure m) F),
      GTReferenceThrough (B := B) (hB := c.1) (hBa := c.2.1) (hind := c.2.2.1)
        z I.isOpen_carrier K link ξ noise A n n ref →
      GTProposition31Conclusion (μ := section6CanonicalMeasure m) z K link n (Measure.dirac x) ref.raw
        (fun k t => ((ref k).adapted t).mono (F.le t)) →
      (∀ k < n, (A k).σ = fun w => Real.sqrt (2*C.a w)) →
      (∀ k < n, (A k).eL = none ∧ (A k).eU = none) →
      (∀ k < n, (A k).domain = I.carrier) →
      (∀ i : Fin n, (C.atLevel (n+1) (i.succ.val+1)).b = (A i.val).b) →
      (∀ T, Nonempty (GTSuppliedBottomPrefix (section6CanonicalMeasure m)
        (B 0 0) (c.1 0 0) F (c.2.1 0 0) (c.2.2.1 0 0) C.a (C.atLevel (n+1) 1).b
        (ref 0).path (ref 0).lowerPush (ref 0).upperPush (fun _ => T))) →
      HasMarkovFiniteDimensionalLaws (section6CanonicalMeasure m)
        (fun t ω => section6EdgeProjection dir n (ref.raw n t ω, lowerRowsAt ref.raw t n ω))
        (section6EdgeLink (lowerRowsLink link n) dir x) M ∧
      ∀ t, (section6EdgeLink (lowerRowsLink link n) dir ∘ₖ (K n).kernel 0 t) x =
        (M.kernel 0 t ∘ₖ section6EdgeLink (lowerRowsLink link n) dir) x := by
  intro m c F B ξ noise ref hRef hProp hSigma hEndpoints hDomain hDrift hBottom
  let μ := section6CanonicalMeasure m
  let hNull := (section6CanonicalInitial_contract m z).2.2.2.2
  obtain ⟨hInit, hWeak, hRange⟩ := section6_referenceEdge_initial x K link hLink z ref hProp dir
  have hInside : Icc (x.val 0) (x.val (Fin.last n)) ⊆ I.carrier :=
    I.convex_carrier.ordConnected.out (x.property.2 _) (x.property.2 _)
  let hDriver := section6CanonicalEdgeDriver_indep m z dir
  have hFDD := section6CanonicalProjectedEdge_markov_of_compactStart (hB := c.1)
    (hBa := c.2.1) (hind := c.2.2.1) h dir hNull ref.raw ref.lowerPush ref.upperPush
    (fun k => (ref k).adapted)
    (fun T => section6_referenceProjectedPrefix hRef hSigma hEndpoints _ rfl hDrift dir T (hBottom T))
    (section6_referenceEdge_interior hRef hn hDomain dir)
    _ isCompact_Icc hInside hRange hWeak
    (fun i => hDriver.1 i.succ i.castSucc (ne_of_gt Fin.castSucc_lt_succ))
    hDriver.2.1 (fun i j _ => hDriver.2.2 i j) M hM
  have hZ : (fun (t : ℝ≥0) (ω : Section6CanonicalSample m) (i : Fin (n+1)) =>
      section6RowCorner dir i.val (ref.raw i.val t ω)) =
      (fun t ω => section6EdgeProjection dir n (ref.raw n t ω, lowerRowsAt ref.raw t n ω)) :=
    funext fun t => funext fun ω => funext fun i =>
      (section6EdgeProjection_lowerRowsAt dir ref.raw t ω n i).symm
  dsimp only at hFDD hInit
  rw [hInit, hZ] at hFDD
  exact ⟨hFDD,
    section6_proposition65_apply_of_proposition31 μ x z K link ref.raw _ hProp dir M hFDD⟩

end ExactSolIPS.Reuse
