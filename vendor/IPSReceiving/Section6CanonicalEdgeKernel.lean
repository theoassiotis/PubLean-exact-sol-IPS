import Section6DonorScalarBasis
import Section6ActualSemigroups

/-! The signed reflected determinant at (97)–(98) is independent of the
analytic Brownian basis. Its sign follows from the checked deterministic
start reflected law, including weakly ordered starts. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal ProbabilityTheory

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}

local notation "D" h => ipsEdgeSourceData_of_standing h
local notation "a" => edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂
local notation "b" => (edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁ : Fin (n+1) → ℝ → ℝ)
local notation "drivers" => constructedBrownianDrivers_contract (Fin (n+1))

attribute [local instance] constructedBrownianDriverMeasure_probability

set_option maxHeartbeats 1200000 in
/-- Transfer the positive-time density representative of each scalar rank
to another Brownian basis. The identity holds pointwise on the physical
interior, as required for the differentiations and integrations in (40)–(41). -/
theorem section6ReflectedScalarDensity_on_basis
    (h : Standing I C (n+1))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} {hW : IsBrownianReal W μ} {F : Filtration ℝ≥0 mΩ}
    {hWa : StronglyAdapted F W}
    {hWind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) μ}
    (families : ∀ i, LifetimeScalarKernelFamily a (b i) (D h).exhaustion hW F hWa hWind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) (x : I.carrier) :
    EqOn (((ipsEdge_constructedLevelTransitions h) i).density t x.val)
      (actualEdgeRankDensity b families (D h).regular hNull (D h).anchor_mem one_pos i t x.val)
      I.carrier := by
  intro y hy
  have hnt : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hPaper := ipsEdgeDensity_eq_of_coordinateKernel (D h) _
    i t.toNNReal hnt x (ipsEdge_constructedLevelTransitions_coordinateKernel h i t.toNNReal x)
  have hAcross := section6ScalarDensity_eq_across_bases ((D h).families i) ((D h).regular i)
    drivers.2.2.2.2.2 hNull (D h).anchor_mem (families i) (D h).anchor_mem
    one_pos one_pos hnt x ⟨y,hy⟩
  have hp : ((ipsEdge_constructedLevelTransitions h) i).density t x.val y =
      (D h).density i t x.val y := by
    simpa only [Real.coe_toNNReal _ ht.le] using hPaper hy
  exact hp.trans hAcross

set_option maxHeartbeats 1200000 in
/-- The paper determinant is nonnegative on the strict terminal chamber,
for every positive lag and every weak initial configuration. -/
theorem section6ReflectedDeterminant_nonnegative
    (h : Standing I C (n+1)) (dir : Direction)
    {t : ℝ} (ht : 0 < t) (x y : Fin (n+1) → ℝ) (hx : dir.chamber I x)
    (hy : y ∈ strictReflectedTransitionChamber dir I (n+1)) :
    0 ≤ reflectedTransitionDeterminant dir (ipsEdge_constructedLevelTransitions h) t x y := by
  let v : I.carrier := ⟨Classical.choose h.2, (D h).anchor_mem⟩
  have hSigma (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hLo,hHi⟩ := ipsEdgeFellerTests v h.1 hSigma
  have hxW : x ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier := by
    rw [ipsEdgeWeakInterior_eq]
    exact hx
  obtain ⟨_,_,_,hDet,_,_⟩ := (D h).propositions41_42 v hLo hHi (ipsEdgeSide dir) x hxW
  have hnt : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hyS : y ∈ edgeStrictInterior (ipsEdgeSide dir) I.carrier := by
    rwa [ipsEdgeStrictInterior_eq]
  have hVersion (i : Fin (n+1)) :
      EqOn (((ipsEdge_constructedLevelTransitions h) i).density t (x i))
        ((D h).density i t (x i)) I.carrier := by
    have hPaper := ipsEdgeDensity_eq_of_coordinateKernel (D h) _
      i t.toNNReal hnt ⟨x i,hx.1 i⟩
      (ipsEdge_constructedLevelTransitions_coordinateKernel h i t.toNNReal ⟨x i,hx.1 i⟩)
    simpa only [Real.coe_toNNReal _ ht.le] using hPaper
  rw [← ipsEdgeDeterminant_eq dir _ (D h).density t x y hy.1 hVersion]
  simpa only [Real.coe_toNNReal _ ht.le] using (hDet t.toNNReal hnt).1 y hyS

end ExactSolIPS.Reuse
