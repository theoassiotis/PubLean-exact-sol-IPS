module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalBasis

/-! Specialize the actual reflected basis to the independent initial
product and the split vector Brownian filtration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)
  (x : interiorStrictChamber I (n+2)) (μ : Measure (StrictUnequalInitialFibre x))
  [IsProbabilityMeasure μ]

set_option quotPrecheck false
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (Measure.prod μ P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hD hDi in
/-- The independent-product construction also retains the actual compact
prefix equations in the same joint filtration used for the Doob tilt. -/
theorem exists_unequalProductCouplingBasis_nonregular_BC_withPrefixes
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    let B (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
    ∃ (C : UnequalCouplingBasis Pj ℱj ℱl (fun i => B (.inl i))
          a b x (fun ω => ω.1.val) pKilled)
      (hB : ∀ i, IsBrownianReal (B i) Pj)
      (hBa : ∀ i, StronglyAdapted ℱj (B i))
      (hInd : ∀ i s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱj s) Pj),
      Nonempty (TwoLevelInteriorPrefixData Pj ℱj
        (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hInd (.inl i))
        (fun i => B (.inr i)) (fun i => hB (.inr i)) (fun i => hBa (.inr i)) (fun i => hInd (.inr i))
        a b I c (InterlacingWallIndices.unequal (n+1)) C.observation C.lowerPush C.upperPush C.lifetime) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  let B (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
  let DL := D ∘ Sum.inr
  let hDLm : ∀ i t, Measurable (DL i t) := fun i => hDm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P D hDm Sum.inr
  obtain ⟨hB,hBa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P D hD hDm hDi
  obtain ⟨_,hLBa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P DL
    (fun i => hD (.inr i)) hDLm (hDi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hPathInd (i : Fin (n+2)) (j : Fin (n+1)) :
      IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => D (.inl i) t ω) (fun ω t => D (.inr j) t ω)
      (Measurable.of_eval (hDm (.inl i))) (Measurable.of_eval (hDm (.inr j)))
      (hDi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  obtain ⟨C,hC⟩ := exists_unequalCouplingBasis_nonregular_BC_withPrefixes F₀ G₀ R hNull hc hk B hB ℱj hBa hInd
    ℱl hLe hLBa hLInd x (fun ω => ω.1) hNullJ hNullL hPathInd hCross hJoint
    (initialProductCompleteFiltration_initial_measurable μ P _) hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  exact ⟨C,hB,hBa,hInd,hC⟩

include hD hDi in
/-- The generic normalized-fibre initial construction uses the same joint
and lower filtrations as the independent-input Doob driver theorem. -/
theorem exists_unequalProductCouplingBasis_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    Nonempty (UnequalCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => D (.inl i) t ω.2) a b x (fun ω => ω.1.val) pKilled) := by
  obtain ⟨C,_,_,_,_⟩ := exists_unequalProductCouplingBasis_nonregular_BC_withPrefixes
    F₀ G₀ R hNull hc hk P D hD hDm hDi x μ hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  exact ⟨C⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
