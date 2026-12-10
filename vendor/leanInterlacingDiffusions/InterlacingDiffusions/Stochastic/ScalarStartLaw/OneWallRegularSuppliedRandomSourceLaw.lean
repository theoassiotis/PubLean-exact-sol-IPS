module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomConditional
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedFixedSourceLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibreCharts

/-! Identification of the original supplied regular-wall unequal killed
SDER on its own basis, with an initially random lower row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

variable {x : Fin (n+2) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (z₀ : interlacingLiveSet
    {p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces p.1 p.2} (insert wall I) I)
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I
    (InterlacingWallIndices.unequal (n+1)) isLower wall x y)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)

local notation "r" => unequalFlowRankEquiv (n+1)
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)
local notation "ι" => Fin (n+2) ⊕ Fin (n+1)
local notation "τ" => S.lifetime

include q₀ huv hSigma hInd hcross hjoint in
set_option maxHeartbeats 2700000 in
/-- On every earlier filtration event, the original supplied unequal
regular solution has the literal killed block transition. The initial
lower row may depend measurably on the sample. -/
theorem suppliedRandomUnequalRegular_killedLaw_eq_bind_of_stages
    {E : ScalarInteriorExhaustion I c}
    {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
      ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
    (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)
    (hy : ∀ ω, StrictMono (y ω)) (hStart : ∀ ω, unequalInterlaces x (y ω))
    {s t : ℝ≥0} (hst₀ : s ≤ t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ S.observation τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ S.observation τ s).bind (Q (t-s)) := by
  rcases hst₀.eq_or_lt with rfl | hst
  · have hzero : Q (s-s) = Kernel.id := by
      rw [tsub_self s,actualOneWallUnequalSemigroupKernel_zero]
    rw [hzero,Measure.id_comp]
  let T : ScalarPositiveTime := ⟨t-s,tsub_pos_of_lt hst⟩
  let K := X₀.actualOneWallBlockKernel Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v weak (isClosed_unequalInterlacing (n+1)) rank T
  rw [actualOneWallUnequalSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v (t-s) (tsub_pos_of_lt hst)]
  let Z := A.observation
  have hObsEq (u : ℝ≥0) : nnrealKilledCarrierMeasure (P.restrict A₀) z₀ S.observation τ u =
      nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z₀ (EventuallyEq.rfl)
      ((A.observation_eq_supplied_predeath C hy).mono fun _ he t ht => (he t ht).symm) A₀ u
      (by simpa only [Real.toNNReal_coe] using
        (measurableSet_lt measurable_const S.lifetime_isStoppingTime.measurable' :
          MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω}))
  rw [hObsEq t,hObsEq s]
  change nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ t =
    (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ s).bind K
  let hw := isClosed_unequalInterlacing (n+1)
  have hS := OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier
    (wall := wall) weak R.isOpen hw
  have hObs (u : ℝ≥0) : Measurable (Z u) := A.observation_measurable u
  have hτ (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const S.lifetime_isStoppingTime.measurable'
  have hRank (u : Fin (n+2) → ℝ) (v : Fin (n+1) → ℝ) (_ : StrictMono v)
      (hL : ∀ i j, (w).lower i = some j → v j < u i)
      (hU : ∀ i j, (w).upper i = some j → u i < v j) : StrictMono (Sum.elim u v ∘ r) :=
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence u v hL hU
  have hHealthy (u : ℝ≥0) (hu : 0 < u) := A.fixedTime_live_state_healthy_of_bcPlus C hy R D hInd hu
  have hLiveAt (u : ℝ≥0) : ∀ᵐ ω ∂P, (u : WithTop ℝ≥0) < τ ω → Z u ω ∈ Live := by
    filter_upwards [A.observation_eq_supplied_predeath C hy,S.lower_live,S.upper_live,S.ranked_incidence]
      with ω hEq hY hX hInc hu
    rw [show Z u ω = S.observation u ω from hEq u hu]
    have ⟨hLower,hMono,_⟩ := hY u hu
    have ⟨hL,hU⟩ := hInc u hu
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence
      (S.upper u ω) (S.lower u ω) hL hU,hMono,hX u hu,hLower⟩
  have hLive : ∀ᵐ ω ∂P, ((t:ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      Z (t:ℝ).toNNReal ω ∈ Live ∧
      Sum.elim (Z (t:ℝ).toNNReal ω).1 (Z (t:ℝ).toNNReal ω).2 ∘ r ∈
        scalarInteriorProduct I (2*(n+1)+1) := by
    simp only [Real.toNNReal_coe]
    filter_upwards [hLiveAt t,hHealthy t ((zero_le : 0 ≤ s).trans_lt hst),
      A.observation_eq_supplied_predeath C hy] with ω hLive hStrict hEq h
    refine ⟨hLive h,?_⟩
    rw [show Z t ω = S.observation t ω from hEq t h]
    intro i
    change Sum.elim (S.upper t ω) (S.lower t ω) (r i) ∈ I
    cases hr : r i with
    | inl i' => exact (hStrict h).1 i'
    | inr j => exact (hStrict h).2.1 j
  have hElapsed : ((t:ℝ)-s).toNNReal = T.val := by
    change ((t:ℝ)-s).toNNReal = t-s
    rw [← NNReal.coe_sub hst.le,Real.toNNReal_coe]
  let p := X₀.averagedDensity Y₀ hNull₀ R D L hb hρ hNoise hc hk T.val u v
  let cdf := X₀.absorbedRealCDF T.val
  let pY := actualLifetimeRegularDensity Y₀ R.dual hNull₀ hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) T.val
  let mY := scalarScaleDensity a b c k
  let d (a : Live) (z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) :=
    diffusionBlockDensity rank p cdf pY mY a.val.1 z.1 a.val.2 z.2
  let μ := terminalInterlacingVolume weak I
  have hMass (a : Live) : (μ.withDensity (fun z => ENNReal.ofReal (d a z))) univ ≤ 1 := by
    simpa only [μ,d,p,cdf,pY,mY,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
      X₀.actualOneWallUnequalDensity_terminal_mass_le_one Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hSigma T.property a.val.1 a.val.2 a.property.2.2.1 a.property.2.2.2 a.property.1
  let _ : IsFiniteKernel K :=
    X₀.actualOneWallBlockKernel_isFinite_of_terminal_mass_le_one Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv (Or.inl hSigma) weak hw rank T hMass
  have hSupp (a : Live) : ∀ᵐ z ∂K a, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I (2*(n+1)+1) :=
    X₀.actualOneWallBlockKernel_ae_terminalInterior Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv (Or.inl hSigma) weak hw rank T a r
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests_supported_interior
    P r R.isOpen hS z₀ Z τ hτ hObs K s t A₀ hLive hSupp
  intro f hf
  let E := tsupport f
  let g := rankedLiveCompactFunction (S := Live) r f
  let Qtest (z : ι → ℝ) := X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v r (K := E) f ((t:ℝ)-s) z
  have hE : IsCompact E := f.hasCompactSupport
  have hAct (a : Live) : (∫ z, g z ∂K a) = Qtest (Sum.elim a.val.1 a.val.2) := by
    obtain ⟨_,hI,hN,_,_⟩ := X₀.actualOneWallUnequalDensity_terminal_marginal
      Y₀ R D hNull₀ hc hk L hb hρ hNoise u v q₀ huv hSigma T.property a.val.1 a.val.2
      a.property.2.2.1 a.property.2.2.2 a.property.1
    have hI' : Integrable (d a) μ := by
      simpa only [d,μ,p,cdf,pY,mY,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hI
    have hN' : ∀ᵐ z ∂μ, 0 ≤ d a z := by
      simpa only [d,μ,p,cdf,pY,mY,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using hN
    have hRow := X₀.integral_rankedLiveCompactFunction_actualOneWallBlockKernel Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv (Or.inl hSigma) weak hw rank T a r f hI' hN'
    have hQ := X₀.actualRankedRegularBlockTest_eq_pair_integral Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v r hE hf weak mem_weakChamber_iff_rankedTerminalUnequal
      (fun _ hz => monotone_unequalInterlaces_Y hz) f Subset.rfl ((t:ℝ)-s) (Sum.elim a.val.1 a.val.2)
    simp only [hElapsed,unequalFlowRankEquiv_symm_val,unequalFlowRankShift_upperRight,
      Sum.elim_inl,Sum.elim_inr] at hQ
    exact hRow.trans hQ.symm
  obtain ⟨hBound,hInit⟩ := actualUnequalRankedRegularBlockTest_bound_and_initial X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma hE hf f Subset.rfl
  have hh := A.actualRankedRegularKilledBlock_conditional_terminal_eq X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma C r hE hf f f.continuous hy hcross hjoint hInd hRank
    (fun ω => monotone_unequalFlowRankEquiv (hStart ω))
    ‖f.toBoundedContinuousFunction‖ (norm_nonneg _) hBound hInit s t hst A₀ hA₀
  have hZ (u : ℝ≥0) (ω : Ω) : Sum.elim (Z u ω).1 (Z u ω).2 = A.state u ω := rfl
  have hLater : nnrealKilledCarrierTest z₀ Z τ g t =ᵐ[P]
      fun ω => if (t : WithTop ℝ≥0) < τ ω then f (A.state t ω ∘ r) else 0 := by
    filter_upwards [hLiveAt t] with ω h
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (t:ℝ) ω (by simpa only [Real.toNNReal_coe] using h ht)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left ht,g,
        rankedLiveCompactFunction_apply,hz,hZ]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right ht]
  have hEarlier : nnrealKilledCarrierTest z₀ Z τ (fun a => ∫ z, g z ∂K a) s =ᵐ[P]
      A.killedTest (fun _ z => Qtest z) s := by
    filter_upwards [hLiveAt s] with ω h
    by_cases hs : (s : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (s:ℝ) ω (by simpa only [Real.toNNReal_coe] using h hs)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left hs,hAct,hz,hZ,SuppliedRandomStageConstruction.killedTest]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right hs,SuppliedRandomStageConstruction.killedTest]
  change (∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P) =
    ∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ (fun a => ∫ z, g z ∂K a) s ω ∂P
  rw [integral_congr_ae (ae_restrict_of_ae hLater),integral_congr_ae (ae_restrict_of_ae hEarlier)]
  exact hh.2.2

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
