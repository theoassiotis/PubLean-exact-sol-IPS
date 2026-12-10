import ActualEdgeLawConsumer
import ActualEdgeAdjacentConsumer
import ActualReflectedFredholmConsumer
import CanonicalScalarDerivativeConsumer
import ScalarIntrinsicLawConsumer

/-! Receiving paths on an arbitrary supplied Brownian basis inherit the exact
one-sided determinant law from their actual edge-prefix representation. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

private def ipsLevelRankDrift (C : Coefficients) (n : ℕ) : Fin (n+1) → ℝ → ℝ :=
  fun i => (C.atLevel (n+1) (i.val+1)).b

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {I : Interval} {C : Coefficients} {n : ℕ}
  (P : Process Ω (n+1))
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ i, IsBrownianReal (B i) P.law)
  (hBa : ∀ i, StronglyAdapted P.filtration (B i))
  (hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (P.filtration s) P.law)
  (hInd : ∀ i : Fin n, IndepFun (fun sample r => B i.succ r sample)
    (fun sample r => B i.castSucc r sample) P.law)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P.law)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance)
      (P.filtration s) P.law)
  (hNull : ∀ U : Set Ω, P.law U = 0 → MeasurableSet[P.filtration 0] U)
  {anchor : ℝ} (E : ScalarInteriorExhaustion I.carrier anchor) (hAnchor : anchor ∈ I.carrier)

local notation "drift" => ipsLevelRankDrift C n

include hInd hcross hjoint hNull hAnchor in
set_option maxHeartbeats 1600000 in
/-- Propositions 4.1 and 4.2 for a receiving path with an actual one-sided
Brownian prefix realization. Both directions include weakly ordered starts. -/
theorem reflectedDeterminantLaw_of_brownianEdgeChain
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (H : ∀ i, LifetimeScalarKernelFamily C.a (drift i) E (hB 0) P.filtration (hBa 0) (hind 0))
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    (S : ActualEdgeChain hB hBa hind I.carrier C.a drift (ipsEdgeSide d) (fun _ => x))
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω)
    (t : ℝ≥0) (ht : 0 < t) : HasReflectedDeterminantLaw d p x P t := by
  let regular := fun i : Fin (n+1) => scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1
  let dual (i : Fin n) := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0) P.filtration (hBa 0) (hind 0) (fun U _ hU => hNull U hU)
      (regular i.succ).dual hAnchor E)
  let q := actualEdgeRankDensity drift H regular hNull hAnchor one_pos
  have hAdjacent (i : Fin n) : drift i.castSucc = fun z => deriv C.a z + drift i.succ z := by
    simpa only [ipsLevelRankDrift,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc] using
      Coefficients.adjacent_drift_deriv_a C (n+1) (i.val+1)
  let split : I.carrier := ⟨Classical.choose h.2,(Classical.choose_spec h.2).1⟩
  have hFeller (i : Fin (n+1)) :
      scalarFellerLowerSigma C.a (drift i) I.carrier anchor 1 split.val = ⊤ ∧
      scalarFellerUpperSigma C.a (drift i) I.carrier anchor 1 split.val = ⊤ := by
    have hf := fellerSigma_reanchor I (C.atLevel (n+1) (i.val+1)) h.1 hAnchor split.property one_pos
    exact ⟨hf.1.trans (((Classical.choose_spec h.2).2 i .lower).elim And.left And.left),
      hf.2.trans (((Classical.choose_spec h.2).2 i .upper).elim And.left And.left)⟩
  have ha (z : ℝ) (_hz : z ∈ I.carrier) : C.a z = C.a₂*z^2+C.a₁*z+C.a₀ := rfl
  have hb (i : Fin (n+1)) (z : ℝ) (_hz : z ∈ I.carrier) :
      drift i z = (C.atLevel (n+1) (i.val+1)).b₁*z + (C.atLevel (n+1) (i.val+1)).b₀ := rfl
  obtain ⟨hSign,hDensity⟩ := S.determinant_law regular E hAnchor hx.1 hInd H dual hNull one_pos
    C.a₂ C.a₁ C.a₀ (fun i => (C.atLevel (n+1) (i.val+1)).b₁)
    (fun i => (C.atLevel (n+1) (i.val+1)).b₀) ha hb hAdjacent split
    (fun i => (hFeller i.succ).1) (fun i => (hFeller i.succ).2) hcross hjoint t ht
  let U := edgeStrictInterior (n := n+1) (ipsEdgeSide d) I.carrier
  have hU : U = strictReflectedTransitionChamber d I (n+1) := ipsEdgeStrictInterior_eq d I _
  have hUm : MeasurableSet U := (isOpen_edgeStrictInterior (ipsEdgeSide d) I.isOpen_carrier).measurableSet
  have hVersion (i : Fin (n+1)) : EqOn ((p i).density t (x i)) (q i t (x i)) I.carrier := by
    intro y hy
    have hv := scalarDensity_eq_canonical_of_coordinateLaw (p i) (H i) (regular i) hNull
      hAnchor one_pos (hLaw i) t ht (x i) y (hx.1 i) hy
    simpa only [q,actualEdgeRankDensity, Real.toNNReal_coe] using hv
  have hEq (y : Fin (n+1) → ℝ) (hy : y ∈ U) :
      edgeDeterminant (fun i => edgeScalarEntryBySide (ipsEdgeSide d) I.carrier (q i)) t x y =
        reflectedTransitionDeterminant d p t x y :=
    ipsEdgeDeterminant_eq d p q t x y hy.1 hVersion
  have hMeasCut := measurable_actualEdgeCutDensity drift H dual regular hNull hAnchor one_pos
    C.a₂ C.a₁ C.a₀ (fun i => (C.atLevel (n+1) (i.val+1)).b₁)
    (fun i => (C.atLevel (n+1) (i.val+1)).b₀) ha hb hAdjacent split
    (fun i => (hFeller i.succ).1) (fun i => (hFeller i.succ).2)
    (ipsEdgeSide d) (show (0 : ℝ) < t by exact_mod_cast ht)
  have hCut := hMeasCut.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  apply hasReflectedDeterminantLaw_of_strict_withDensity d p x P t
  · rw [← hU]
    apply hCut.aemeasurable.congr
    filter_upwards [ae_restrict_mem hUm] with y hy
    change actualEdgeCutDensity drift H regular hNull hAnchor one_pos
      (ipsEdgeSide d) t x y = _
    rw [actualEdgeCutDensity,ite_eq_left ⟨hxW,hy⟩]
    exact hEq y hy
  · rw [← hU]
    intro y hy
    exact (hEq y hy) ▸ hSign y hy
  · rw [← hU]
    have hSame : P.law.map (P.path t) = P.law.map (S.path t) :=
      Measure.map_congr (hPath.mono fun ω hω => hω t)
    refine hSame.trans (hDensity.trans (withDensity_congr_ae ?_))
    filter_upwards [ae_restrict_mem hUm] with y hy
    exact congrArg ENNReal.ofReal (hEq y hy)

include hInd hcross hjoint hNull hAnchor in
/-- The full reflected Fredholm formula for receiving Brownian edge-prefix
realizations. All scalar derivative estimates are discharged by the actual law. -/
theorem reflectedFredholm_of_brownianEdgeChain
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (H : ∀ i, LifetimeScalarKernelFamily C.a (drift i) E (hB 0) P.filtration (hBa 0) (hind 0))
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    (S : ActualEdgeChain hB hBa hind I.carrier C.a drift (ipsEdgeSide d) (fun _ => x))
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω)
    (t : ℝ≥0) (ht : 0 < t) {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ) :
    HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t)) (eventProbability d P t k z) := by
  have hDensity (i : Fin (n+1)) : PolynomialDensityAgreement I (C.atLevel (n+1) (i.val+1)) (p i) :=
    (canonicalScalar_newtonInputs_of_coordinateLaw (N := 1) h i (p i) (H i)
      hNull hAnchor one_pos (hLaw i)).2.1
  have hLocal (i : Fin (n+1)) := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i (p i)
    (H i) hNull hAnchor one_pos (hLaw i)
  have hExchange (i : Fin (n+1)) : PolynomialDensityDerivativeExchange I
      (C.atLevel (n+1) (i.val+1)) (p i) :=
    polynomialDensityDerivativeExchange_of_localDomination (p i) (hDensity i)
      (hLocal i).polynomialDensityLocalDomination
  obtain ⟨hBounds,hCutoff⟩ := reflectedInputs_of_scalarStartDerivativeLocalL1 p hLocal
  have hAdjacent := actualEdge_reflectedAdjacentKernelIdentity_of_coordinateLaw h p H
    hNull hAnchor hLaw
  have hTransition := reflectedDeterminantLaw_of_brownianEdgeChain P hB hBa hind hInd hcross hjoint
    hNull E hAnchor h p H hLaw d x hx S hPath t ht
  exact reflectedFredholm_of_transition_and_scalarInputs (Nat.succ_pos n) p (fun i _ => hDensity i)
    hExchange hAdjacent hBounds hCutoff x hx.1 P t ht d hTransition k z

section CanonicalComparison

variable {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {W : ℝ≥0 → Ξ → ℝ} {hW : IsBrownianReal W ν} {G : Filtration ℝ≥0 mΞ}
  {hWa : StronglyAdapted G W}
  {hWind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) ν}
  (hNullSource : ∀ U : Set Ξ, MeasurableSet U → ν U = 0 → MeasurableSet[G 0] U)
  {c : ℝ} {A : ScalarInteriorExhaustion I.carrier c}

include hNull hNullSource in
/-- The scalar comparison can be made with a single canonical Brownian basis.
The edge realization's probability space and exhaustion disappear by the
checked scalar killed-law uniqueness. -/
theorem coordinateLaw_across_brownianBases
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (H₀ : ∀ i, LifetimeScalarKernelFamily C.a (drift i) A hW G hWa hWind)
    (H : ∀ i, LifetimeScalarKernelFamily C.a (drift i) E (hB 0) P.filtration (hBa 0) (hind 0))
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H₀ i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t)) :
    ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t) := by
  intro i t ht x
  refine (hLaw i t ht x).trans ?_
  exact regular_lifetime_killedLaw_eq hW (hB 0) G P.filtration hWa (hBa 0) hWind (hind 0)
    hNullSource (fun U _ hU => hNull U hU)
    (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1)
    ((H₀ i).interior x) ((H i).interior x) t

include E hInd hcross hjoint hNull hAnchor hNullSource in
/-- The reflected Fredholm formula on any Brownian edge-prefix realization,
using only the receiving scalar kernel's identification with a fixed canonical
scalar family. All auxiliary scalar and dual families are constructed here. -/
theorem reflectedFredholm_of_brownianEdgeChain_of_canonicalLaw
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (H₀ : ∀ i, LifetimeScalarKernelFamily C.a (drift i) A hW G hWa hWind)
    (hLaw : ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      (p i).coordinateKernel t x.val =
        (H₀ i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x)
    (S : ActualEdgeChain hB hBa hind I.carrier C.a drift (ipsEdgeSide d) (fun _ => x))
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω)
    (t : ℝ≥0) (ht : 0 < t) {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ) :
    HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t)) (eventProbability d P t k z) := by
  let regular := fun i : Fin (n+1) => scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1
  let H (i : Fin (n+1)) := Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0) P.filtration (hBa 0) (hind 0) (fun U _ hU => hNull U hU) (regular i) hAnchor E)
  have hComparison := coordinateLaw_across_brownianBases P hB hBa hind hNull E hNullSource h p H₀ H hLaw
  exact reflectedFredholm_of_brownianEdgeChain P hB hBa hind hInd hcross hjoint hNull E hAnchor
    h p H hComparison d x hx S hPath t ht k z

end CanonicalComparison

#print axioms reflectedDeterminantLaw_of_brownianEdgeChain
#print axioms reflectedFredholm_of_brownianEdgeChain
#print axioms coordinateLaw_across_brownianBases
#print axioms reflectedFredholm_of_brownianEdgeChain_of_canonicalLaw

end ExactSolIPS
