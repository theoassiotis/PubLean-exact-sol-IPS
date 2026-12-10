import Section6CanonicalEdgeKernel
import Section6CompactEdgeLaw

/-! The compact-initial transition proof on an arbitrary Brownian basis,
with its receiving kernel identified by the literal IPS determinant. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open scoped NNReal ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Interval} {C : Coefficients} {n : ℕ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : ∀ k, Fin (k+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ k i, IsBrownianReal (B k i) μ} {hBa : ∀ k i, StronglyAdapted F (B k i)}
  {hind : ∀ k i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k i t ω - B k i s ω) inferInstance) (F s) μ}

set_option maxHeartbeats 3600000 in
/-- The actual compactly initialized one-sided SDER gives the exact
chronological determinant law on the same basis as its given equations. -/
theorem section6CanonicalProjectedEdge_markov_of_compactStart
    (h : Standing I C (n+1)) (dir : Direction)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (X LP UP : ∀ k, ℝ≥0 → Ω → GTPhysicalRow k) (hX : ∀ k, StronglyAdapted F (X k))
    (hPrefix : ∀ T : ℝ≥0, Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind)
      X LP UP C.a (fun i : Fin (n+1) => (C.atLevel (n+1) (i.val+1)).b) dir (fun _ => T))
    (hLive : ∀ᵐ ω ∂μ, ∀ t (i : Fin (n+1)), section6RowCorner dir i.val (X i.val t ω) ∈ I.carrier)
    (s₀ : Set ℝ) (hCompact : IsCompact s₀) (hInside : s₀ ⊆ I.carrier)
    (hStart : ∀ᵐ ω ∂μ, ∀ i : Fin (n+1), section6RowCorner dir i.val (X i.val 0 ω) ∈ s₀)
    (hWeak : ∀ᵐ ω ∂μ, dir.chamber I (fun i : Fin (n+1) => section6RowCorner dir i.val (X i.val 0 ω)))
    (hInd : ∀ i : Fin n,
      IndepFun (fun ω r => B i.succ.val (section6CornerSlot dir i.succ.val) r ω)
        (fun ω r => B i.val (section6CornerSlot dir i.val) r ω) μ)
    (hCross : ∀ i j : Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i.val (section6CornerSlot dir i.val) t ω - B i.val (section6CornerSlot dir i.val) s ω)
        (fun ω => B j.val (section6CornerSlot dir j.val) t ω - B j.val (section6CornerSlot dir j.val) s ω) μ)
    (hJoint : ∀ i j : Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (B i.val (section6CornerSlot dir i.val) t ω - B i.val (section6CornerSlot dir i.val) s ω,
         B j.val (section6CornerSlot dir j.val) t ω - B j.val (section6CornerSlot dir j.val) s ω))
        inferInstance) (F s) μ)
    (M : MarkovTransitionFamily (GTPhysicalRow n))
    (hM : ∀ (s t : ℝ≥0), s < t → ∀ w, dir.chamber I w →
      M.kernel s t w = (reflectedTransitionMeasure dir I (n+1)).withDensity
        (fun y => ENNReal.ofReal (reflectedTransitionDeterminant dir
          (ipsEdge_constructedLevelTransitions h) (t-s : ℝ≥0) w y))) :
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := section6RowCorner dir i.val (X i.val t ω)
    HasMarkovFiniteDimensionalLaws μ Z (μ.map (Z 0)) M := by
  let D := ipsEdgeSourceData_of_standing h
  let a := edgeQuadraticDiffusion C.a₀ C.a₁ C.a₂
  let b : Fin (n+1) → ℝ → ℝ := edgeSourceRankDrift C.a₁ C.a₂ C.b₀ C.b₁
  let b₁ : Fin (n+1) → ℝ := edgeSourceDriftSlope C.a₂ C.b₁
  let b₀ : Fin (n+1) → ℝ := edgeSourceDriftOffset C.a₁ C.b₀
  let families (i : Fin (n+1)) :
      LifetimeScalarKernelFamily a (b i) D.exhaustion (hB 0 0) F (hBa 0 0) (hind 0 0) :=
    Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
      (hB 0 0) F (hBa 0 0) (hind 0 0) (fun U _ hU => hNull U hU)
      (D.regular i) D.anchor_mem D.exhaustion)
  let dual (i : Fin n) :
      LifetimeScalarKernelFamily a (fun z => deriv a z - b i.succ z) D.exhaustion
        (hB 0 0) F (hBa 0 0) (hind 0 0) :=
    Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
      (hB 0 0) F (hBa 0 0) (hind 0 0) (fun U _ hU => hNull U hU)
      (D.regular i.succ).dual D.anchor_mem D.exhaustion)
  have ha (w : ℝ) (_ : w ∈ I.carrier) : a w = C.a₂*w^2+C.a₁*w+C.a₀ :=
    edgeQuadraticDiffusion_eq_polynomial C.a₀ C.a₁ C.a₂ w
  have hb (i : Fin (n+1)) (w : ℝ) (_ : w ∈ I.carrier) : b i w = b₁ i*w+b₀ i :=
    edgeSourceRankDrift_eq_affine C.a₁ C.a₂ C.b₀ C.b₁ i w
  have hAdj (i : Fin n) : b i.castSucc = fun z => deriv a z + b i.succ z :=
    edgeSourceRankDrift_adjacent C.a₀ C.a₁ C.a₂ C.b₀ C.b₁ i
  let v : I.carrier := ⟨Classical.choose h.2,D.anchor_mem⟩
  have hFeller (i : Fin (n+1)) (e : End) :
      fellerSigma I (C.atLevel (n+1) (i.val+1)) v.val e = ⊤ :=
    ((Classical.choose_spec h.2).2 i e).elim And.left And.left
  obtain ⟨hLo,hHi⟩ := ipsEdgeFellerTests v h.1 hFeller
  have hAQ : a = C.a := ipsEdgeDiffusion_eq C
  have hBQ (i : Fin (n+1)) : b i = (C.atLevel (n+1) (i.val+1)).b := ipsEdgeDrift_eq C n i
  let side := ipsEdgeSide dir
  let p := actualEdgeRankDensity b families D.regular hNull D.anchor_mem one_pos
  have hDet (t : ℝ) (ht : 0 < t) (w y : GTPhysicalRow n)
      (hw : w ∈ edgeWeakInterior side I.carrier) (hy : ∀ j, y j ∈ I.carrier) :
      edgeDeterminant (fun i => edgeScalarEntryBySide side I.carrier (p i)) t w y =
        reflectedTransitionDeterminant dir (ipsEdge_constructedLevelTransitions h) t w y :=
    ipsEdgeDeterminant_eq dir _ p t w y hy (fun i =>
      section6ReflectedScalarDensity_on_basis h families hNull i ht ⟨w i,hw.1 i⟩)
  have hRow (s t : ℝ≥0) (hst : s < t) (w : GTPhysicalRow n)
      (hw : w ∈ edgeWeakInterior side I.carrier) :
      M.kernel s t w = actualEdgeTransitionKernel b families D.regular hNull D.anchor_mem one_pos side
        ((t : ℝ)-s) w := by
    have hLag : (0:ℝ) < (t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
    have hw' : dir.chamber I w := by
      change w ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier at hw
      rwa [ipsEdgeWeakInterior_eq] at hw
    rw [hM s t hst w hw', actualEdgeTransitionKernel_apply b families dual
      D.regular hNull D.anchor_mem one_pos C.a₂ C.a₁ C.a₀ b₁ b₀ ha hb hAdj v
      (fun i => hLo i.succ) (fun i => hHi i.succ) side hLag w hw,
      reflectedTransitionMeasure_eq_strict]
    change _ = (volume.restrict (edgeStrictInterior (ipsEdgeSide dir) I.carrier)).withDensity _
    rw [ipsEdgeStrictInterior_eq]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_strictReflectedTransitionChamber dir I (n+1))]
      with y hy
    rw [hDet _ hLag w y hw hy.1, NNReal.coe_sub hst.le]
  have hNonneg (t : ℝ) (ht : 0 < t) (w : GTPhysicalRow n)
      (hw : w ∈ edgeWeakInterior side I.carrier) (y : GTPhysicalRow n)
      (hy : y ∈ edgeStrictInterior side I.carrier) :
      0 ≤ edgeDeterminant (fun i => edgeScalarEntryBySide side I.carrier (p i)) t w y := by
    rw [hDet t ht w y hw hy.1]
    apply section6ReflectedDeterminant_nonnegative h dir ht w y
    · change w ∈ edgeWeakInterior (ipsEdgeSide dir) I.carrier at hw
      rwa [ipsEdgeWeakInterior_eq] at hw
    · change y ∈ edgeStrictInterior (ipsEdgeSide dir) I.carrier at hy
      rwa [ipsEdgeStrictInterior_eq] at hy
  have hPrefix' (T : ℝ≥0) : Section6ProjectedPrefix (hB := hB) (hBa := hBa) (hind := hind)
      X LP UP a b dir (fun _ => T) := by
    rw [hAQ, funext hBQ]
    exact hPrefix T
  have hWeak' : ∀ᵐ ω ∂μ, (fun i : Fin (n+1) => section6RowCorner dir i.val (X i.val 0 ω)) ∈
      edgeWeakInterior (ipsEdgeSide dir) I.carrier := by
    rwa [ipsEdgeWeakInterior_eq]
  exact section6_projectedEdge_markov_of_compactStart (hB := hB) (hBa := hBa) (hind := hind)
    b dir families dual D.regular hNull D.anchor_mem
    one_pos C.a₂ C.a₁ C.a₀ b₁ b₀ ha hb hAdj v (fun i => hLo i.succ) (fun i => hHi i.succ)
    X LP UP hX hPrefix' hLive s₀ hCompact hInside hStart hWeak' hInd hCross hJoint M hRow hNonneg

end ExactSolIPS.Reuse
