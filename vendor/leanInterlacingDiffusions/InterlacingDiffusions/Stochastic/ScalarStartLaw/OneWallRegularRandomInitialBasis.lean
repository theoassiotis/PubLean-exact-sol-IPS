module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomSourceLaw
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalProductBasis

/-! The actual strict-fibre random-start regular-wall system on the
same independent initial product used for the lower-input tilt. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- Original random-start regular-wall solution and its cofinal reflected
equations, with the autonomous lower row on the lower-only filtration. -/
structure RegularUnequalCouplingBasis {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {I : Set ℝ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ ℱY : Filtration ℝ≥0 mΩ) (XB : Fin (n+2) → ℝ≥0 → Ω → ℝ)
    (a b : ℝ → ℝ) (isLower : Bool) (wall : ℝ)
    (x : interiorStrictChamber I (n+2)) (y : Ω → Fin (n+1) → ℝ)
    (K : ℝ≥0 → Kernel (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)
      (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)) where
  observation : ℝ≥0 → Ω → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
  lowerPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
  upperPush : ℝ≥0 → Ω → Fin (n+2) → ℝ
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
    observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
  killed : ∀ z₀ : interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I, ∀ s t : ℝ≥0, s < t →
    ∀ A, MeasurableSet[ℱ s] A →
      nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ observation lifetime s).bind (K (t-s))
  reflected : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hB : ∀ i, IsBrownianReal (XB i) Q) (hBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q),
    Q ≪ P → ∀ T : ℝ≥0, (∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < lifetime ω) →
    ∃ A : ReflectedContactHorizon Q hB ℱ hBa hind a b
      (oneWallLowerContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall)
      (oneWallUpperContactGap (InterlacingWallIndices.unequal (n+1)) isLower wall) observation T,
      A.lowerPush = lowerPush ∧ A.upperPush = upperPush

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

section FromStages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pj : Measure Ω} [IsProbabilityMeasure Pj]
  (C : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hC : ∀ i, IsBrownianReal (C i) Pj)
  (ℱj ℱl : Filtration ℝ≥0 mΩ)
  (hCa : ∀ i, StronglyAdapted ℱj (C i))
  (hInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (ℱj s) Pj)
  (hLCa : ∀ i, StronglyAdapted ℱl (C (.inr i)))
  (hLInd : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => C (.inr i) t ω - C (.inr i) s ω) inferInstance) (ℱl s) Pj)
  (hLe : ℱl ≤ ℱj)
  (hNullJ : ∀ N : Set Ω, Pj N = 0 → MeasurableSet[ℱj 0] N)
  (hPathInd : ∀ i j, IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => C i t ω-C i s ω) (fun ω => C j t ω-C j s ω) Pj)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (C i t ω-C i s ω,C j t ω-C j s ω)) inferInstance)
      (ℱj s) Pj)
  (x : interiorStrictChamber I (n+2)) (initialFibre : Ω → StrictUnequalInitialFibre x)
  {E : ScalarInteriorExhaustion I c}
  (FL : ∀ i : Fin (n+1), RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl
    (hLCa i) (hLInd i) a (fun r => deriv a r-b r) E (fun ω => (initialFibre ω).val i))

local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Yinit" => (fun ω => (initialFibre ω).val)

include hCa hInd hLe hNullJ hPathInd hCross hJoint FL q₀ huv hSigma in
/-- The source-law witness and its compact interior charts use the same
original autonomous lower equations and the same regular-wall construction. -/
private theorem exists_regularUnequalCouplingBasis_of_lower_withInteriorCharts :
    ∃ A : RegularUnequalCouplingBasis Pj ℱj ℱl (fun i => C (.inl i)) a b isLower wall x Yinit K,
      ∃ κ : ℕ → Ω → ℝ≥0, ∀ {l u : ℝ}, Icc l u ⊆ I → (∀ i, x.val i ∈ Ioo l u) →
        ∀ {T : ℝ≥0}, 0 < T → Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj C hC hCa hInd
          a b w A.observation A.lowerPush A.upperPush κ A.lifetime l u T) := by
  have hy : ∀ ω, StrictMono (Yinit ω) := fun ω => (initialFibre ω).strictMono
  let G (i : Fin (n+1)) : RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱj
      (hCa (.inr i)) (hInd (.inr i)) a (fun r => deriv a r-b r) E (fun ω => (initialFibre ω).val i) :=
    (FL i).enlargeFiltration hLe
  let A := (exists_randomInitialStageConstruction G w R D (fun N _ => hNullJ N)
    (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    (fun r hr => W.strict_side_of_mem R.ordConnected D.endpoint_outside hr)
    hc hk q₀.property hSigma L hb hρ hNoise hy
    (fun i => mem_insert_of_mem wall (x.property.2 i))
    (fun ω => (initialFibre ω).weak_incidence.1) (fun ω => (initialFibre ω).weak_incidence.2)).some
  let S := A.toPredeathSystem hy R (fun N _ => hNullJ N)
  let F := RandomInitialDualClock.prefixes G
  let Z := S.observation
  let τ := S.lifetime
  let Lp := randomLowerPush F w A.charts A.prefixes
  let Up := randomUpperPush F w A.charts A.prefixes
  have hAStages (j : ℕ) : ∀ᵐ ω ∂Pj,
      (RandomInitialDualClock.stageClock F j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ RandomInitialDualClock.stageClock F j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω := by
    filter_upwards [A.lifetime_eq,RandomInitialDualClock.stageClock_strict_lt_lifetime G hy,
      RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hτ hκ hY
    exact ⟨(hκ j).trans_eq hτ.symm,fun t ht => hY j t
      (ht.trans (RandomInitialDualClock.stageClock_le_physical F j ω))⟩
  let SA : SuppliedRandomStageConstruction S G :=
    ⟨fun j => (S.upper_prefix _ (RandomInitialDualClock.stageClock_isStoppingTime F j)
        ⟨scalarInteriorHorizon j,RandomInitialDualClock.stageClock_le_horizon F j⟩
        ((hAStages j).mono fun _ h => h.1)).some,hAStages,A.lifetime_eq⟩
  have hPCont := randomPathPush_continuousAt_before_lifetime F w A.charts A.prefixes A.patch
  refine ⟨{
    observation := Z
    lowerPush := Lp
    upperPush := Up
    lifetime := τ
    lowerLifetime := RandomInitialDualClock.lifetime FL
    initial := fun ω => Prod.ext (randomPath_initial F w A.charts A.prefixes ω)
      (RandomInitialDualClock.path_initial G ω)
    adapted := fun t => (randomPath_adapted F w A.charts A.prefixes t).prodMk (S.lower_adapted t)
    lower_adapted := RandomInitialDualClock.path_adapted FL
    lowerPush_adapted := randomLowerPush_adapted F w A.charts A.prefixes
    upperPush_adapted := randomUpperPush_adapted F w A.charts A.prefixes
    lifetime_isStoppingTime := S.lifetime_isStoppingTime
    lowerLifetime_isStoppingTime := RandomInitialDualClock.lifetime_isStoppingTime FL
    lifetime_eq_lower := A.lifetime_eq
    lifetime_pos := S.ae_lifetime_pos
    continuous_live := ?_
    regulator_continuous_live := ?_
    live := ?_
    killed := fun z₀ s t hst ev he =>
      suppliedRandomUnequalRegular_killedLaw_eq_bind_of_stages X₀ Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hSigma C hC ℱj hCa hInd z₀ S hPathInd hCross hJoint SA A.charts
        hy (fun ω => (initialFibre ω).interlaces) hst.le ev he
    reflected := ?_
  },randomClock F w A.charts A.prefixes,?_⟩
  · filter_upwards [hPCont,S.lower_live] with ω hP hY t ht
    exact (hP t ht).1.prodMk (hY t ht).2.2
  · filter_upwards [hPCont] with ω hP t ht
    exact ⟨fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.1.continuousWithinAt,
      fun s hs => (hP s ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans_lt ht)).2.2.continuousWithinAt⟩
  · filter_upwards [S.lower_live,S.upper_live,S.ranked_incidence] with ω hY hX hRank t ht
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence (S.upper t ω) (S.lower t ω)
      (hRank t ht).1 (hRank t ht).2,(hY t ht).2.1,hX t ht,(hY t ht).1⟩
  · intro Q _ hBQ hBaQ hindQ hAC T hSurv
    exact ⟨A.reflectedContactHorizon hy Q hBQ hindQ hAC T hSurv,rfl,rfl⟩
  · intro l r hI hX T hT
    exact A.exists_interiorChartPrefixData D hy (fun N _ => hNullJ N) hI hX
      (fun ω j => ⟨(hX 0).1.trans_le ((initialFibre ω).hull j).1,
        ((initialFibre ω).hull j).2.trans_lt (hX (Fin.last (n+1))).2⟩) hT

end FromStages

section Product

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber I (n+2)) (μ : Measure (StrictUnequalInitialFibre x))
  [IsProbabilityMeasure μ]

local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (μ.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (B ∘ Sum.inr) (fun i => hBm (.inr i)))
local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include hB hBi q₀ huv hSigma in
/-- Construct the killed regular-wall source and its interior compact
equations on the original product with the same observation and regulators. -/
theorem exists_regularUnequalProductCouplingBasis_withInteriorCharts
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    let C (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
    ∃ A : RegularUnequalCouplingBasis Pj ℱj ℱl
        (fun i => C (.inl i)) a b isLower wall x (fun ω => ω.1.val) K,
      ∃ (hC : ∀ i, IsBrownianReal (C i) Pj) (hCa : ∀ i, StronglyAdapted ℱj (C i))
        (hInd : ∀ i s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun ω => C i t ω-C i s ω) inferInstance) (ℱj s) Pj)
        (κ : ℕ → Ξ → ℝ≥0), ∀ {l u : ℝ}, Icc l u ⊆ I → (∀ i, x.val i ∈ Ioo l u) →
          ∀ {T : ℝ≥0}, 0 < T → Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj C hC hCa hInd
            a b (InterlacingWallIndices.unequal (n+1)) A.observation A.lowerPush A.upperPush
            κ A.lifetime l u T) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let C (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
  let BL := B ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hBm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P B hBm Sum.inr
  obtain ⟨hC,hCa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P B hB hBm hBi
  obtain ⟨_,hLCa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P BL
    (fun i => hB (.inr i)) hBLm (hBi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hPathInd (i : Fin (n+2)) (j : Fin (n+1)) :
      IndepFun (fun ω t => C (.inl i) t ω) (fun ω t => C (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω)
      (Measurable.of_eval (hBm (.inl i))) (Measurable.of_eval (hBm (.inr j)))
      (hBi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  let y (ω : Ξ) : Fin (n+1) → ℝ := ω.1.val
  have hyA : StronglyMeasurable[ℱl 0] y :=
    (measurable_subtype_coe.comp (initialProductCompleteFiltration_initial_measurable μ P _)).stronglyMeasurable
  let E := (exists_unequalInitialCharts R.ordConnected E₀ x).some
  have hLower (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily Pj (C (.inr i)) (hC (.inr i)) ℱl (hLCa i) (hLInd i)
        a (fun r => deriv a r-b r) E.dual (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hC (.inr i)) ℱl (hLCa i) (hLInd i)
      (fun N _ => hNullL N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) E.dual _
      ((continuous_apply i).comp_stronglyMeasurable hyA) (fun ω => E.lower_mem_dual 0 ω.1 i)
  let FL := fun i => (hLower i).some
  obtain ⟨A,κ,hCharts⟩ := exists_regularUnequalCouplingBasis_of_lower_withInteriorCharts X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma C hC ℱj ℱl hCa hInd hLCa hLInd hLe hNullJ
    hPathInd hCross hJoint x (fun ω => ω.1) FL
  exact ⟨A,hC,hCa,hInd,κ,hCharts⟩

include hB hBi q₀ huv hSigma in
/-- Construct the killed regular-wall source on the original product of
a strict lower fibre and an independent finite Brownian family. -/
theorem exists_regularUnequalProductCouplingBasis
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I) :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    Nonempty (RegularUnequalCouplingBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => B (.inl i) t ω.2) a b isLower wall x (fun ω => ω.1.val) K) := by
  obtain ⟨A,_⟩ := exists_regularUnequalProductCouplingBasis_withInteriorCharts X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma P B hB hBm hBi x μ Ly hyb
  exact ⟨A⟩

end Product

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
