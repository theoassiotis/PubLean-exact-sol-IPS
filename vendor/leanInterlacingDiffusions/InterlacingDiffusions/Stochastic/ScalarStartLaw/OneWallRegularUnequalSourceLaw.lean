module

public import InterlacingDiffusions.Kernel.RankedHalfClosedConditionalTransition
public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUnequalConditional
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularStageHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBoundOfSign
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Conditional transition identification for the constructed unequal-size
SDER with one regular reflecting primal endpoint (Proposition 5.6). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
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
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω - YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+2) → ℝ)
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω - XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F (InterlacingWallIndices.unequal (n+1)) isLower wall x)

local notation "ι" => Fin (n+2) ⊕ Fin (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "Stages" => A.prefixes
local notation "τ" => lifetime F w δ C Stages

local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "r" => unequalFlowRankEquiv (n+1)
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)
local notation "Z" => (fun (t : ℝ≥0) (ω : Ω) =>
  (path F w δ C Stages t ω,DualInterlacingClock.path F t ω))

/-- The exact physical initial state of the unequal regular-wall process. -/
def unequalRegularInitialState (hStart : unequalInterlaces x y) (hy : StrictMono y) : Live :=
  ⟨(x,y),hStart,hy,fun i => A.charts.inner.chart_subset_state 0 (A.charts.x_mem_inner 0 i),
    fun j => (E j).inside 0 ⟨((E j).lower_initial 0).le,((E j).upper_initial 0).le⟩⟩

include q₀ huv hSigma in
/-- The actual killed unequal SDER has the source block transition on
every earlier filtration event, with the same regular wall and exact
strict lower killing time. -/
theorem unequalRegular_killedLaw_eq_bind
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hInd : ∀ i j, IndepFun (fun ω u => XB i u ω) (fun ω u => YB j u ω) P)
    (hStart : unequalInterlaces x y) (hy : StrictMono y)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {s t : ℝ≥0} (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let z₀ := unequalRegularInitialState F x A hStart hy
    let T : ScalarPositiveTime := ⟨t-s,tsub_pos_of_lt hst⟩
    let K := X₀.actualOneWallBlockKernel Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v weak (isClosed_unequalInterlacing (n+1)) rank T
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ s).bind K := by
  intro z₀ T K
  let hw := isClosed_unequalInterlacing (n+1)
  have hS := OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier
    (wall := wall) weak R.isOpen hw
  have hObs (a : ℝ≥0) : Measurable (Z a) :=
    (((path_adapted F w δ C Stages a).mono (ℱ.le a)).prodMk
      ((DualInterlacingClock.path_adapted F a).mono (ℱ.le a))).measurable
  have hτ (a : ℝ≥0) : MeasurableSet {ω | (a : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const (lifetime_isStoppingTime F w δ C Stages).measurable'
  have hRank (u : Fin (n+2) → ℝ) (v : Fin (n+1) → ℝ) (_ : StrictMono v)
      (hL : ∀ i j, (w).lower i = some j → v j < u i)
      (hU : ∀ i j, (w).upper i = some j → u i < v j) : StrictMono (Sum.elim u v ∘ r) :=
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence u v hL hU
  have hStrict (a : ℝ≥0) (ha : 0 < a) : ∀ᵐ ω ∂P, (a : WithTop ℝ≥0) < τ ω →
      Sum.elim (Z a ω).1 (Z a ω).2 ∘ r ∈ interiorStrictChamber I (2*(n+1)+1) :=
    fixedTime_live_rank_interior_of_bcPlus C F w δ Stages A.delta_pos A.gap A.patch R D hInd r hRank ha
  have hLiveAt (a : ℝ≥0) : ∀ᵐ ω ∂P, (a : WithTop ℝ≥0) < τ ω → Z a ω ∈ Live := by
    by_cases ha : a = 0
    · subst a
      apply Eventually.of_forall
      intro ω _
      have h := state_initial C F w δ Stages ω
      have hX (i : Fin (n+2)) : (Z 0 ω).1 i = x i := congrFun h (.inl i)
      have hY (j : Fin (n+1)) : (Z 0 ω).2 j = y j := congrFun h (.inr j)
      have hz : Z 0 ω = (x,y) := Prod.ext (funext hX) (funext hY)
      rw [hz]
      exact z₀.property
    · have hA := fixedTime_live_state_healthy_of_bcPlus C F w δ Stages A.delta_pos A.gap A.patch
        R D hInd (t := a) (pos_iff_ne_zero.mpr ha)
      filter_upwards [hA] with ω h ha
      obtain ⟨hI,hy,hL,hU⟩ := h ha
      exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence (Z a ω).1 (Z a ω).2
        (fun i j h => (hL i j h).le) (fun i j h => (hU i j h).le),hy,
        fun i => Or.inr (hI (.inl i)),fun j => hI (.inr j)⟩
  have hLive : ∀ᵐ ω ∂P, ((t:ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      Z (t:ℝ).toNNReal ω ∈ Live ∧
      Sum.elim (Z (t:ℝ).toNNReal ω).1 (Z (t:ℝ).toNNReal ω).2 ∘ r ∈
        scalarInteriorProduct I (2*(n+1)+1) := by
    simp only [Real.toNNReal_coe]
    filter_upwards [hLiveAt t,hStrict t ((zero_le : 0 ≤ s).trans_lt hst)] with ω h₁ h₂ h
    exact ⟨h₁ h,(h₂ h).2⟩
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
  let Q (z : ι → ℝ) := X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v r (K := E) f ((t:ℝ)-s) z
  have hE : IsCompact E := f.hasCompactSupport
  have hAct (a : Live) : (∫ z, g z ∂K a) = Q (Sum.elim a.val.1 a.val.2) := by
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
  have hh := actualUnequalRegularKilledBlock_conditional_terminal_eq
    X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma F x A
    hcross hjoint hInd hStart hNull hE hf f Subset.rfl s t hst A₀ hA₀
  have hZ (a : ℝ≥0) (ω : Ω) :
      Sum.elim (Z a ω).1 (Z a ω).2 = state C F w δ Stages a ω := by
    funext i
    cases i <;> rfl
  have hLater : nnrealKilledCarrierTest z₀ Z τ g t =ᵐ[P]
      fun ω => if (t : WithTop ℝ≥0) < τ ω then f (state C F w δ Stages t ω ∘ r) else 0 := by
    filter_upwards [hLiveAt t] with ω h
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (t:ℝ) ω (by simpa only [Real.toNNReal_coe] using h ht)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left ht,g,
        rankedLiveCompactFunction_apply,hz,hZ]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right ht]
  have hEarlier : nnrealKilledCarrierTest z₀ Z τ (fun a => ∫ z, g z ∂K a) s =ᵐ[P]
      killedTest C F w δ Stages (fun _ z => Q z) s := by
    filter_upwards [hLiveAt s] with ω h
    by_cases hs : (s : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (s:ℝ) ω (by simpa only [Real.toNNReal_coe] using h hs)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left hs,hAct,hz,hZ,killedTest]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right hs,killedTest]
  change (∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P) =
    ∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ (fun a => ∫ z, g z ∂K a) s ω ∂P
  rw [integral_congr_ae (ae_restrict_of_ae hLater),integral_congr_ae (ae_restrict_of_ae hEarlier)]
  exact hh.2.2

include q₀ huv hSigma in
/-- Positive-time ambient transition density for the actual unequal SDER
of Proposition 5.6 with exactly one regular reflecting primal wall. -/
theorem unequalRegular_killedLaw_eq_block
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hInd : ∀ i j, IndepFun (fun ω u => XB i u ω) (fun ω u => YB j u ω) P)
    (hStart : unequalInterlaces x y) (hy : StrictMono y)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {t : ℝ≥0} (ht : 0 < t) :
    let z₀ := unequalRegularInitialState F x A hStart hy
    let p := X₀.averagedDensity Y₀ hNull₀ R D L hb hρ hNoise hc hk t u v
    let pY := actualLifetimeRegularDensity Y₀ R.dual hNull₀ hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t
    Measure.map (Subtype.val : Live → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
      (nnrealKilledCarrierMeasure P z₀ Z τ t) =
      (terminalInterlacingVolume weak I).withDensity
        (fun z => ENNReal.ofReal (BlockFormula.unequalDensity p (X₀.absorbedRealCDF t)
          pY (scalarScaleDensity a b c k) x z.1 y z.2)) := by
  intro z₀ p pY
  have hZ₀ : ∀ᵐ ω ∂P, Z 0 ω = z₀.val := by
    apply Eventually.of_forall
    intro ω
    have h := state_initial C F w δ Stages ω
    exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))
  have hLife := lifetime_pos_of_dual C F w δ Stages (A.delta_pos 0) (A.gap 0) A.lifetime_eq
  have h₀ := nnrealKilledCarrierMeasure_zero_eq_dirac P z₀ Z τ hZ₀ hLife
  have hBind := unequalRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F x A hcross hjoint hInd hStart hy hNull (s := 0) ht univ MeasurableSet.univ
  simp only [Measure.restrict_univ,tsub_zero,NNReal.coe_zero] at hBind
  change nnrealKilledCarrierMeasure P z₀ Z τ t =
    (nnrealKilledCarrierMeasure P z₀ Z τ 0).bind
      (X₀.actualOneWallBlockKernel Y₀ R D hNull₀ hc hk L hb hρ hNoise u v weak
        (isClosed_unequalInterlacing (n+1)) rank ⟨t,ht⟩) at hBind
  rw [hBind,h₀,Measure.dirac_bind (Kernel.measurable _) z₀]
  simpa only [z₀,unequalRegularInitialState,p,pY,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    X₀.map_actualOneWallBlockKernel_apply Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv
      (Or.inl hSigma) weak (isClosed_unequalInterlacing (n+1)) rank ⟨t,ht⟩ z₀

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
