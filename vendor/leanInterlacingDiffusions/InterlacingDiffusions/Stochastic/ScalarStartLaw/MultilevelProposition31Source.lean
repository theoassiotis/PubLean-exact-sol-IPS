module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.Proposition31
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalNonregular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalOneRegularFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalTwoRegular

/-! The bottom kernel in the source compatibility (34) of
Proposition 3.1, with its physical scalar laws derived in each endpoint case. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel
  ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : ℝ → ℝ} {I : Set ℝ}

/-- The actual original bottom scalar kernel in (34), with the
chronological compatibility on the one-particle interior chamber. -/
inductive GTPhysicalBottomSource
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (z : GTInteriorRow I 0) (K : MarkovTransitionFamily (GTInteriorRow I 0)) : Prop where
  | nonregular {c k v : ℝ} {E : ScalarInteriorExhaustion I c}
      (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
      (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
      (hL : scalarFellerLowerSigma a b I c k v = ⊤)
      (hU : scalarFellerUpperSigma a b I c k v = ⊤)
      (hK : ∀ s t, s ≤ t → K.kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)))
  | oneRegular {side : Bool} {wall c k v : ℝ} {E : ScalarOneWallExhaustion I side wall}
      (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
      (D : ScalarRegularEndpointLimits a b I wall)
      (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
      (hSigma : if side then scalarFellerUpperSigma a b I c k v = ⊤
        else scalarFellerLowerSigma a b I c k v = ⊤)
      (hK : ∀ s t, s ≤ t → K.kernel s t =
        (F.physicalBottomTransitions R D hNull hc hk hv hSigma ((scalarBottomRowEquiv I).symm z)).kernel s t)
  | twoRegular (l u : ℝ) (hI : I = Ioo l u) (hlu : l < u)
      {E : ScalarTwoRegularExtension a b l u}
      (F : ScalarTwoRegularSiegmundFamily μ B hB ℱ hBa hind E)
      (hK : ∀ s t, s ≤ t → (hI ▸ K).kernel s t =
        (F.physicalBottomTransitions hlu hNull (hI ▸ (scalarBottomRowEquiv I).symm z)).kernel s t)

variable {W : ℝ≥0 → Ω → ℝ} {hW : IsBrownianReal W μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hWa : StronglyAdapted ℱ W}
  {hWind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => W t ω-W s ω) inferInstance) (ℱ s) μ}

/-- The actual scalar realizations give the fixed-start trajectories
and original equation on the supplied bottom Brownian basis. -/
theorem GTPhysicalBottomSource.exists_family
    {R : ScalarDiffusionRegularOn a b I}
    {hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A}
    {z : GTInteriorRow I 0} {K : MarkovTransitionFamily (GTInteriorRow I 0)}
    (D : GTPhysicalBottomSource W hW ℱ hWa hWind R hNull z K) :
    Nonempty (GTPhysicalScalarFamily μ W hW ℱ hWa hWind a b I K) := by
  cases D with
  | nonregular F hc hk hv hL hU hK =>
      obtain ⟨Q⟩ := exists_gtPhysicalScalarFamily_nonregular F R hc hk hv hL hU (fun A _ => hNull A)
      refine ⟨Q.congrTransitions ?_⟩
      intro s t hst
      rw [nonregularPhysicalBottomTransitions_kernel]
      exact hK s t hst
  | oneRegular F D hc hk hv hSigma hK =>
      obtain ⟨Q⟩ := F.exists_gtPhysicalScalarFamily_oneRegular R D hNull hc hk hv hSigma
        ((scalarBottomRowEquiv I).symm z)
      exact ⟨Q.congrTransitions hK⟩
  | twoRegular l u hI hlu F hK =>
      subst I
      obtain ⟨Q⟩ := F.exists_gtPhysicalScalarFamily_twoRegular hlu hNull
        ((scalarBottomRowEquiv (Ioo l u)).symm z)
      exact ⟨Q.congrTransitions hK⟩

universe u₀

variable {Ω₀ : Type u₀} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}

variable {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω-B n i s ω) inferInstance) (ℱ s) μ}

/-- Proposition 3.1 with two or more rows from the original scalar
kernel and the literal adjacent kernel compatibilities (33)–(34). -/
theorem proposition31_of_source
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)) [∀ n, IsMarkovKernel (link n)]
    (ξ : ∀ n, Ω → GTInteriorRow I n) (C : ℕ → MultilevelUpperCoefficients) (N : ℕ) (hN : 0 < N)
    {a₀ b₀ : ℝ → ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (base : GTPhysicalBottomSource (B 0 0) (hB 0 0) ℱ (hBa 0 0) (hind 0 0) R₀ hNull (z 0) (K 0))
    (R : ∀ n < N, GTSourceRowRegularity I (C n))
    (rows : ∀ n (hn : n < N), GTLiteralSourceAdjacent (hB₀ := hB₀) (hBa₀ := hBa₀) (hind₀ := hind₀)
      K link C n (R n hn))
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow I N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω)) = ν ⊗ₘ lowerRowsLink link N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (X LP UP : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP) :
    GTProposition31Conclusion (μ := μ) z K link N ν X
      (fun n t => ((S.adapted n t).mono (ℱ.le t))) := by
  obtain ⟨S₀⟩ := base.exists_family
  exact proposition31 (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z K link ξ C N hN R₀ (K 0) S₀ (fun _ _ _ => rfl) R rows hξ ν hInit hDriverInd
    hInitialDrivers hNull X LP UP S

end InterlacingDiffusions.Stochastic.ScalarStartLaw
