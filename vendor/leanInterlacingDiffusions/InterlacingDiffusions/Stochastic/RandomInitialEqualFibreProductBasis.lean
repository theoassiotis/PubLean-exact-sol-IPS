module

public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreHorizon
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.TwoLevelSourceSemigroup

/-! The actual equal-size reflected system on the independent product
with a split vector Brownian filtration and a pointwise strict initial
fibre. The product parameter measure can assign mass across all charts. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

/-- The genuine path construction on the common Brownian basis. Its
lower row and its identical death clock also live in the lower filtration. -/
structure EqualCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {I : Set ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (x : interiorStrictChamber I (n+1)) (y : Ω → Fin (n+1) → ℝ)
    (z₀ : EqualInitialLive I (n+1))
    (K : ℝ≥0 → Kernel (EqualInitialLive I (n+1)) (EqualInitialLive I (n+1))) where
  observation : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lowerLifetime : Ω → WithTop ℝ≥0
  initial : ∀ ω, observation 0 ω = (x.val,y ω)
  adapted : StronglyAdapted ℱ observation
  lower_adapted : StronglyAdapted ℱY (fun t ω => (observation t ω).2)
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  lowerLifetime_isStoppingTime : IsStoppingTime ℱY lowerLifetime
  lifetime_eq_lower : lifetime =ᵐ[P] lowerLifetime
  lifetime_pos : ∀ᵐ ω ∂P, 0 < lifetime ω
  continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousAt (fun u => observation u ω) t
  regulator_continuous_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    ContinuousOn (fun u => lowerPush u ω) (Iic t) ∧ ContinuousOn (fun u => upperPush u ω) (Iic t)
  live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    observation t ω ∈ interlacingLiveSet (equalInitialWeak (n+1)) I I
  upper_strict : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < lifetime ω →
    (observation t ω).1 ∈ interiorStrictChamber I (n+1)
  killed : ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  kernel_add : ∀ s t, K (s+t) = K t ∘ₖ K s
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedCouplingHorizon Q hB ℱ hBa hind a b (InterlacingWallIndices.equal (n+1)) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

namespace ScalarStartLaw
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
  (D : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)
  (x : interiorStrictChamber I (n+1)) (μ : Measure (StrictEqualInitialFibre x))
  [IsProbabilityMeasure μ]

set_option quotPrecheck false
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (Measure.prod μ P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
local notation "pKilled" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hD hDi in
/-- The generic normalized-fibre initial construction uses the same joint
and lower filtrations as the independent-input Doob driver theorem. -/
theorem exists_equalProductCouplingBasis_nonregular_BC
    (fallback : StrictEqualInitialFibre x)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    Nonempty (EqualCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => D (.inl i) t ω.2) a b x (fun ω => ω.1.lowerState) fallback.pair pKilled) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  let B (i : Fin (n+1) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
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
  have hPathInd (i : Fin (n+1)) (j : Fin (n+1)) :
      IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => D (.inl i) t ω) (fun ω t => D (.inr j) t ω)
      (Measurable.of_eval (hDm (.inl i))) (Measurable.of_eval (hDm (.inr j)))
      (hDi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  obtain ⟨C⟩ := exists_equalInitialReflectedSolution_of_nonregular_BC F₀ G₀ R hNull hc hk B hB
    ℱj hBa hInd ℱl hLe hLBa hLInd (fun N _ => hNullJ N) (fun N _ => hNullL N)
    hPathInd hCross hJoint hv hLower hUpper Lb Ly K hb hyb hρ hnoise x (fun ω => ω.1)
    (initialProductCompleteFiltration_initial_measurable μ P _) fallback
  have hKadd (s t : ℝ≥0) := TwoLevelCompactStage.actualEqualFellerBlockKernel_add_of_nonregular_BC
    F₀ G₀ R hNull hc hk B hB ℱj hBa hInd hv hLower hUpper hNullJ hPathInd hCross hJoint Lb K hb hρ hnoise s t
  refine ⟨{
    observation := C.observation
    lowerPush := C.lowerPush
    upperPush := C.upperPush
    lifetime := C.lifetime
    lowerLifetime := C.lowerLifetime
    initial := C.initial
    adapted := C.observation_adapted
    lower_adapted := C.lower_adapted
    lowerPush_adapted := C.lowerPush_adapted
    upperPush_adapted := C.upperPush_adapted
    lifetime_isStoppingTime := C.lifetime_isStoppingTime
    lowerLifetime_isStoppingTime := C.lowerLifetime_isStoppingTime
    lifetime_eq_lower := C.lifetime_eq_lower
    lifetime_pos := Eventually.of_forall C.lifetime_pos
    continuous_live := C.continuous_live
    regulator_continuous_live := ?_
    live := C.live
    upper_strict := C.upper_mem_strictChamber
    killed := C.killed
    kernel_add := hKadd
    reflected := ?_ }⟩
  · have hCont (j : ℕ) (i : Fin (n+1)) :=
      (C.reflectedPrefix j i).continuous_lower.and (C.reflectedPrefix j i).continuous_upper
    filter_upwards [C.patch, ae_all_iff.mpr (fun j => ae_all_iff.mpr (hCont j))]
      with ω hp hc t ht
    obtain ⟨j,hj⟩ := (C.lt_lifetime_iff ω t).mp ht
    refine ⟨continuousOn_pi.mpr (fun i => ?_), continuousOn_pi.mpr (fun i => ?_)⟩
    · exact (hc j i).1.continuousOn.congr fun s hs => (hp j s (hs.trans hj.le) i).2.2.1.symm
    · exact (hc j i).2.continuousOn.congr fun s hs => (hp j s (hs.trans hj.le) i).2.2.2.symm
  · intro Q _ hBQ hBaQ hindQ hac T hSurv
    exact ⟨C.reflectedCouplingHorizon hBQ hindQ hac T hSurv,rfl,rfl⟩

end ScalarStartLaw
end InterlacingDiffusions.Stochastic
