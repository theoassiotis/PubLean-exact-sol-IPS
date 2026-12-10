import ActualEdgeDynamicsConsumer
import ReflectedIntrinsicLawConsumer

/-! The original constructed Brownian edge solution satisfies both the literal
intrinsic reflected SDE and the exact Fredholm formula. The scalar coordinate
kernel comparison is retained explicitly; no intrinsic dynamics assumption
on the receiving process is used. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] constructedBrownianDriverMeasure_probability

namespace ExactSolIPS

private def transport_lifetimeFamily
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {s : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion s c}
    {a a' b b' : ℝ → ℝ} (ha : a = a') (hb : b = b')
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind) :
    LifetimeScalarKernelFamily a' b' E hB F hBa hind := ha ▸ hb ▸ H

private theorem transport_lifetimeKernel_apply
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {s : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion s c}
    {a a' b b' : ℝ → ℝ} (ha : a = a') (hb : b = b')
    (H : LifetimeScalarKernelFamily a b E hB F hBa hind)
    (R : ScalarDiffusionRegularOn a b s) (R' : ScalarDiffusionRegularOn a' b' s)
    (z : s × ℝ≥0) :
    (transport_lifetimeFamily ha hb H).kernel R' z = H.kernel R z := by
  subst a' b'
  rfl

/-- The scalar family transported to the literal IPS level generator. -/
def constructedRankFamily
    {I : Interval} {C : Coefficients} {n : ℕ} {c : ℝ}
    (D : ActualEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.carrier c)
    (i : Fin (n+1)) :
    LifetimeScalarKernelFamily C.a (C.atLevel (n+1) (i.val+1)).b D.exhaustion
      ((constructedBrownianDrivers_contract (Fin (n+1))).1 0)
      (constructedBrownianDriverFiltration (Fin (n+1)))
      ((constructedBrownianDrivers_contract (Fin (n+1))).2.1 0)
      ((constructedBrownianDrivers_contract (Fin (n+1))).2.2.1 0) :=
  transport_lifetimeFamily (ipsEdgeDiffusion_eq C) (ipsEdgeDrift_eq C n i) (D.families i)

/-- Transport preserves the actual killed coordinate kernel for the same family. -/
theorem constructedRankFamily_kernel
    {I : Interval} {C : Coefficients} {n : ℕ} {c : ℝ}
    (D : ActualEdgeSourceData n C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ I.carrier c)
    (h : Standing I C (n+1)) (i : Fin (n+1)) (z : I.carrier × ℝ≥0) :
    (constructedRankFamily D i).kernel
      (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) z =
      (D.families i).kernel (D.regular i) z := by
  exact transport_lifetimeKernel_apply (ipsEdgeDiffusion_eq C) (ipsEdgeDrift_eq C n i)
    (D.families i) (D.regular i) _ z

section Actual

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))
local notation "edgeFiltration" => constructedBrownianDriverFiltration (Fin (n+1))
local notation "edgeMeasure" => constructedBrownianDriverMeasure (Fin (n+1))

set_option maxHeartbeats 1400000 in
/-- Definition 1.1 alone constructs a solution of the literal intrinsic
one-sided reflected SDE. No receiving scalar-kernel identification is needed
for this existence result. Both weak chamber orders include coinciding starts. -/
theorem ipsEdge_constructed_isReflected
    (h : Standing I C (n+1)) (d : Direction) (x : Fin (n+1) → ℝ)
    (hx : d.chamber I x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected d I C x P := by
  let D := ipsEdgeSourceData_of_standing h
  let v : I.carrier := ⟨Classical.choose h.2,D.anchor_mem⟩
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hl,hu⟩ := ipsEdgeFellerTests v h.1 hSigma
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  obtain ⟨W⟩ := D.exists_constructedChain v hl hu (ipsEdgeSide d) x hxW.1 hxW.2
  have hDrift : (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ : Fin (n+1) → ℝ → ℝ) =
      fun i => (C.atLevel (n+1) (i.val+1)).b := funext (ipsEdgeDrift_eq C n)
  let S : ActualEdgeChain drivers.1 drivers.2.1 drivers.2.2.1 I.carrier C.a
      (fun i => (C.atLevel (n+1) (i.val+1)).b) (ipsEdgeSide d) (fun _ => x) := by
    rw [← ipsEdgeDiffusion_eq C, ← hDrift]
    exact W
  exact ⟨edgeChainProcess S,isReflected_of_actualEdgeChain S drivers.2.2.2.1
    drivers.2.2.2.2.1 drivers.2.2.2.2.2 (fun z hz => (h.1 z hz).le)⟩

set_option maxHeartbeats 1800000 in
/-- The actual reflected solution realizes the intrinsic SDE (3)–(6), the
transition determinants (40)–(41), and Theorems 1.3 and 1.5 on one and the same
constructed Brownian basis. Weakly ordered initial data may contain ties. -/
theorem ipsEdge_constructed_isReflected_determinantLaw_fredholm
    (h : Standing I C (n+1)) (p : LevelTransitions I C (n+1))
    (hLaw : let D := ipsEdgeSourceData_of_standing h
      ∀ i (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
        (p i).coordinateKernel t x.val = (D.families i).kernel (D.regular i) (x,t))
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber I x) :
    ∃ P : Process (ConstructedBrownianDriverSpace (Fin (n+1))) (n+1),
      IsReflected d I C x P ∧
      (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t, d.chamber I (P.path t ω)) ∧
      (∀ (t : ℝ≥0), 0 < t → HasReflectedDeterminantLaw d p x P t) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ {M : ℕ} (k : Fin M ↪o Fin (n+1)) (z : Fin M → ℝ),
        HasFredholmValue I (cutoffKernel d k z (reflectedKernel p x t))
          (eventProbability d P t k z) := by
  let D := ipsEdgeSourceData_of_standing h
  let v : I.carrier := ⟨Classical.choose h.2,D.anchor_mem⟩
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hl,hu⟩ := ipsEdgeFellerTests v h.1 hSigma
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide d) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  obtain ⟨W,M,hRows,hObs,hMark,hearlier⟩ := D.propositions41_42 v hl hu (ipsEdgeSide d) x hxW
  have hDrift : (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ : Fin (n+1) → ℝ → ℝ) =
      fun i => (C.atLevel (n+1) (i.val+1)).b := funext (ipsEdgeDrift_eq C n)
  let S : ActualEdgeChain drivers.1 drivers.2.1 drivers.2.2.1 I.carrier C.a
      (fun i => (C.atLevel (n+1) (i.val+1)).b) (ipsEdgeSide d) (fun _ => x) := by
    rw [← ipsEdgeDiffusion_eq C, ← hDrift]
    exact W
  let P := edgeChainProcess S
  let H := constructedRankFamily D
  have hComparison (i : Fin (n+1)) (t : ℝ≥0) (ht : 0 < t) (z : I.carrier) :
      (p i).coordinateKernel t z.val =
        (H i).kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) :=
    (hLaw i t ht z).trans (constructedRankFamily_kernel D h i (z,t)).symm
  have hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω = S.path t ω := Eventually.of_forall fun _ _ => rfl
  refine ⟨P,isReflected_of_actualEdgeChain S drivers.2.2.2.1 drivers.2.2.2.2.1
    drivers.2.2.2.2.2 (fun z hz => (h.1 z hz).le),edgeChain_initial_chamber S,?_,?_⟩
  · intro t ht
    exact reflectedDeterminantLaw_of_brownianEdgeChain P drivers.1 drivers.2.1 drivers.2.2.1
      (constructedEdgeDrivers_adjacent_indep n) drivers.2.2.2.1 drivers.2.2.2.2.1
      drivers.2.2.2.2.2 D.exhaustion D.anchor_mem h p H hComparison d x hx S hPath t ht
  · intro t ht K k z
    exact reflectedFredholm_of_brownianEdgeChain P drivers.1 drivers.2.1 drivers.2.2.1
      (constructedEdgeDrivers_adjacent_indep n) drivers.2.2.2.1 drivers.2.2.2.2.1
      drivers.2.2.2.2.2 D.exhaustion D.anchor_mem h p H hComparison d x hx S hPath t ht k z

end Actual

#print axioms ipsEdge_constructed_isReflected
#print axioms ipsEdge_constructed_isReflected_determinantLaw_fredholm

end ExactSolIPS
