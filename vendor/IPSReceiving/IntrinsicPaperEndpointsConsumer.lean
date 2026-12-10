import IntrinsicScalarLawClosureConsumer
import CanonicalContourConsumer
import ConstructedPaperProcessesConsumer

/-! Intrinsic scalar law identification supplies the exact coordinate-law
premises of the paper endpoints. The density extension, ordered
positive observation times and admissible contours are retained literally. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS
attribute [local instance] Process.probabilityLaw
attribute [local instance] constructedBrownianDriverMeasure_probability
universe u

/-- A whole-trajectory law comparison identifies the actual scalar
coordinate kernels, including time zero. -/
theorem ScalarTransitions.coordinateKernel_eq_of_pathLawIdentification
    {I : Interval} {C : Coefficients} (p q : ScalarTransitions I C)
    (hLaw : ScalarPathLawIdentification.{0} I C q) (x : ℝ) (hx : x ∈ I.carrier)
    (t : ℝ≥0) : p.coordinateKernel t x = q.coordinateKernel t x := by
  have hTrajectory := hLaw hx (p.law x) (p.dynamics x hx)
  have hEval : Measurable (fun z : ℝ≥0 → Fin 1 → ℝ => z t 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply t)
  have hMarg := congrArg (Measure.map (fun z : ℝ≥0 → Fin 1 → ℝ => z t 0)) hTrajectory
  rw [Measure.map_map hEval (p.law x).measurable_trajectory,
    Measure.map_map hEval (q.law x).measurable_trajectory] at hMarg
  have hpStart : ∀ᵐ ω ∂(p.law x).law, (p.law x).path 0 ω 0 = x :=
    ((p.dynamics x hx).2).mono fun ω hω => hω.1
  have hqStart : ∀ᵐ ω ∂(q.law x).law, (q.law x).path 0 ω 0 = x :=
    ((q.dynamics x hx).2).mono fun ω hω => hω.1
  rw [p.coordinateKernel_apply t x hx, q.coordinateKernel_apply t x hx,
    ← HasTransitions.scalar_marginal p (p.markov x hx) hx hpStart t,
    ← HasTransitions.scalar_marginal q (q.markov x hx) hx hqStart t,
    Measure.map_map (measurable_pi_apply 0)
      (((p.law x).adapted t).mono ((p.law x).filtration.le t)).measurable,
    Measure.map_map (measurable_pi_apply 0)
      (((q.law x).adapted t).mono ((q.law x).filtration.le t)).measurable]
  exact hMarg

section Actual
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The completed intrinsic scalar closure removes the canonical
coordinate-law premise for an arbitrary supplied scalar transition family. -/
theorem ScalarTransitions.coordinateKernel_eq_actual_of_intrinsicLaw
    (h : Standing I C N) (i : Fin N)
    (p : ScalarTransitions I (C.atLevel N (i.val+1)))
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val+1)).a
      (C.atLevel N (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) (t : ℝ≥0) (x : I.carrier) :
    p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel N (i.val+1)) h.1) (x,t) := by
  let q := constructedScalarTransitions h i H hNull hc hk
  exact (p.coordinateKernel_eq_of_pathLawIdentification q
    (actual_scalarPathLawIdentification h i H hNull hc hk) x.val x.property t).trans
    (constructedScalarTransitions_coordinateKernel h i H hNull hc hk t x)
end Actual

/-- Exact corrected Theorem 1.9 from the intrinsic scalar law closure.
All analytic extension and contour premises are those of the target. -/
theorem theorem1_9_proposed_of_intrinsicScalarLaw : Theorem1_9_proposed.{u} := by
  intro Ξ mΞ N M hN hM I C h p Q x hx P hP times ht hpos pC γ hγ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let D := ipsEdgeSourceData_of_standing h
  let i : Fin (n+1) := Fin.last n
  let A := C.atLevel (n+1) (i.val+1)
  have hTop : A = C := by
    dsimp [A,i]
    cases C
    simp [Coefficients.atLevel]
  let H := constructedRankFamily D i
  have hStanding : Standing I A (n+1) := hTop.symm ▸ h
  have hInput : ∀ (q : ScalarTransitions I A) (R : NoncollidingSemigroup I A (n+1) q)
      (z : Fin (n+1) → ℝ), Direction.up.chamber I z →
      ∀ (S : Process Ξ (n+1)), IsNoncolliding R z S →
      ∀ (ts : Fin M → ℝ≥0), StrictMono ts → (∀ a, 0 < ts a) →
      ∀ (qC : DensityExtension q) (δ : Fin M → ℝ → Contour),
      (∀ a y, y ∈ I.carrier → AdmissibleContour z (qC.region (ts a) y) (δ a y)) →
      HasDeterminantalCorrelations I S ts (fun u v =>
        contourKernel qC z (newtonNumerator z) (δ u.1 u.2) (ts u.1) u.2 (ts v.1) v.2) := by
    intro q R z hz S hS ts hts htspos qC δ hδ
    exact theorem1_9_of_coordinateLaw (by omega) hM hStanding q R H
      (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos
      (fun t _ w => q.coordinateKernel_eq_actual_of_intrinsicLaw h i H
        (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos t w)
      z hz S hS ts hts htspos qC δ hδ
  rw [hTop] at hInput
  exact hInput p Q x hx P hP times ht hpos pC γ hγ

/-- Arbitrary supplied receiving scalar laws have the exact coordinate
kernels of the constructed rank families. -/
theorem intrinsicLevelTransitions_coordinateKernel {I : Interval} {C : Coefficients} {n : ℕ}
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1)) :
    let D := ipsEdgeSourceData_of_standing h
    ∀ i (t : ℝ≥0) (x : I.carrier),
      (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t) := by
  intro D i t x
  exact ((p i).coordinateKernel_eq_actual_of_intrinsicLaw h i (constructedRankFamily D i)
    (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2 D.anchor_mem one_pos t x).trans
    (constructedRankFamily_kernel D h i (x,t))

/-- Both reflected directions, with weak starts, for arbitrary supplied
scalar transitions. The reflected process is constructed on the actual basis; no scalar coordinate-law premise remains. -/

theorem intrinsicLevelTransitions_constructed_reflected_endpoints
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1))
    (p : LevelTransitions I C (n+1)) (d : Direction) (x : Fin (n+1) → ℝ)
    (hx : d.chamber I x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected d I C x P ∧
      (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t, d.chamber I (P.path t ω)) ∧
      (∀ (t : ℝ≥0), 0 < t → HasReflectedDeterminantLaw d p x P t) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) :=
  ipsEdge_constructed_isReflected_determinantLaw_fredholm h p
    (fun i t _ x => intrinsicLevelTransitions_coordinateKernel h p i t x) d x hx

/-- Conditional reflected endpoints from a Brownian edge-chain realization and the stated
independence hypotheses. Scalar coordinate comparisons and analytic inputs
follow from the intrinsic scalar laws. -/
theorem reflected_endpoints_of_brownianEdgeChain_of_intrinsicScalarLaw
    {Ω : Type} [mΩ : MeasurableSpace Ω] {I : Interval} {C : Coefficients} {n : ℕ}
    (P : Process Ω (n+1)) {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P.law)
    (hBa : ∀ i, StronglyAdapted P.filtration (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (P.filtration s) P.law)
    (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
      (fun sample r => B i.castSucc r sample) P.law)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P.law)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance)
        (P.filtration s) P.law)
    (hNull : ∀ U : Set Ω, P.law U = 0 → MeasurableSet[P.filtration 0] U)
    {anchor : ℝ} (E : ScalarInteriorExhaustion I.carrier anchor) (hAnchor : anchor ∈ I.carrier)
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    (S : ActualEdgeChain hB hBa hind I.carrier C.a
      (fun i => (C.atLevel (n+1) (i.val+1)).b) (ipsEdgeSide d) (fun _ => x))
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω)
    (t : ℝ≥0) (ht : 0 < t) :
    HasReflectedDeterminantLaw d p x P t ∧
      ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) := by
  let regular := fun i : Fin (n+1) =>
    scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1
  let H (i : Fin (n+1)) := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0) P.filtration (hBa 0) (hind 0) (fun U _ hU => hNull U hU) (regular i) hAnchor E)
  have hLaw : ∀ i (s : ℝ≥0), 0 < s → ∀ z : I.carrier,
      (p i).coordinateKernel s z.val = (H i).kernel (regular i) (z,s) := by
    intro i s _ z
    exact (p i).coordinateKernel_eq_actual_of_intrinsicLaw h i (H i) hNull hAnchor one_pos s z
  refine ⟨reflectedDeterminantLaw_of_brownianEdgeChain P hB hBa hind hInd hcross hjoint
    hNull E hAnchor h p H hLaw d x hx S hPath t ht,?_⟩
  intro M k z
  exact reflectedFredholm_of_brownianEdgeChain P hB hBa hind hInd hcross hjoint
    hNull E hAnchor h p H hLaw d x hx S hPath t ht k z

#print axioms ScalarTransitions.coordinateKernel_eq_of_pathLawIdentification
#print axioms ScalarTransitions.coordinateKernel_eq_actual_of_intrinsicLaw
#print axioms theorem1_9_proposed_of_intrinsicScalarLaw
#print axioms intrinsicLevelTransitions_coordinateKernel
#print axioms intrinsicLevelTransitions_constructed_reflected_endpoints
#print axioms reflected_endpoints_of_brownianEdgeChain_of_intrinsicScalarLaw
end ExactSolIPS
