module

public import InterlacingDiffusions.Kernel.RankedHalfClosedConditionalTransition
public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRankedKernelTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointConditionalLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointPositiveDelay
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Conditional transition identification for unequal sizes with two
regular reflecting primal endpoints (Proposition 5.6). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet dualInteriorRegular)

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E)
  (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {ER : ∀ j, ScalarInteriorExhaustion (Ioo l u) (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun v => deriv a v-b v) (ER j))
  (x : Fin (n+2) → ℝ)
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    F (InterlacingWallIndices.unequal (n+1)) x)

local notation "I" => Ioo l u
local notation "m" => (2*(n+1)+1)
local notation "Idx" => Fin (n+2) ⊕ Fin (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "r" => unequalFlowRankEquiv (n+1)
local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "dt" => A.delta
local notation "Stages" => A.prefixes
local notation "τ" => DualInterlacingClock.lifetime F dt
local notation "Z" => (fun (t : ℝ≥0) (ω : Ω) => (path F w dt x Stages t ω,DualInterlacingClock.path F t ω))
local notation "stateAt" => state F w dt x Stages
local notation "kill" => killedTest F w dt x Stages
local notation "κ" => F₀.actualTwoRegularUnequalBlockKernel (n := n+1) hlu hNull₀ Lb hb R G hc

/-- A physical initial state can lie on either reflecting endpoint or on
a moving contact face. The starting lower level is alive. -/
def unequalTwoRegularInitialState {x : Fin (n+2) → ℝ}
    (hStart : unequalInterlaces x y) (hx : ∀ i, x i ∈ Icc l u) (hy : StrictMono y)
    (hyI : ∀ j, y j ∈ I) : Live := ⟨(x,y),hStart,hy,hx,hyI⟩

include ER in
theorem dual_starts_mem : ∀ j, y j ∈ I := fun j =>
  (ER j).inside 0 ⟨((ER j).lower_initial 0).le,((ER j).upper_initial 0).le⟩

variable
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
      (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
  (hjoint : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
       (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)

include hNull hcross hjoint Dₗ Dᵤ in
/-- The genuine reflected process on either regular wall has the block
transition on every earlier event, killed strictly at the lower clock. -/
theorem unequalTwoRegular_killedLaw_eq_bind
    (hInd : ∀ i j, IndepFun (fun ω v => XB i v ω) (fun ω v => YB j v ω) P)
    (hStart : unequalInterlaces x y) (hx : ∀ i, x i ∈ Icc l u) (hy : StrictMono y)
    {s t : ℝ≥0} (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let z₀ := unequalTwoRegularInitialState hStart hx hy (dual_starts_mem (ER := ER))
    let T : ScalarPositiveTime := ⟨t-s,tsub_pos_of_lt hst⟩
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ s).bind (κ T) := by
  intro z₀ T
  let K := κ T
  have hS : MeasurableSet Live :=
    ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularBlockLiveCarrier
      weak (isClosed_unequalInterlacing (n+1))
  have hObs (v : ℝ≥0) : Measurable (Z v) :=
    (((path_adapted F w dt x Stages v).mono (ℱ.le v)).prodMk
      ((DualInterlacingClock.path_adapted F v).mono (ℱ.le v))).measurable
  have hτ (v : ℝ≥0) : MeasurableSet {ω | (v : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const (DualInterlacingClock.lifetime_isStoppingTime F dt).measurable'
  have hRank (v : Fin (n+2) → ℝ) (z : Fin (n+1) → ℝ) (_ : StrictMono z)
      (hL : ∀ i j, (w).lower i = some j → z j < v i)
      (hU : ∀ i j, (w).upper i = some j → v i < z j) : StrictMono (Sum.elim v z ∘ r) :=
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence v z hL hU
  have hZ (v : ℝ≥0) (ω : Ω) : Sum.elim (Z v ω).1 (Z v ω).2 = stateAt v ω := rfl
  have hHealthy (v : ℝ≥0) (hv : 0 < v) : ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω →
      Z v ω ∈ Live ∧ stateAt v ω ∘ r ∈ interiorStrictChamber I m := by
    filter_upwards [fixedTime_live_state_healthy_of_bcPlus F w dt x Stages
      A.delta_pos A.gap A.patch R hlu Dₗ Dᵤ hInd hv] with ω hw hl
    obtain ⟨hI,hY,hL,hU⟩ := hw hl
    exact ⟨⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _
      (fun i j h => (hL i j h).le) (fun i j h => (hU i j h).le),hY,
        fun i => Ioo_subset_Icc_self (hI (.inl i)),fun j => hI (.inr j)⟩,
      ⟨hRank _ _ hY hL hU,fun i => hI (r i)⟩⟩
  have hLiveAt (v : ℝ≥0) : ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω → Z v ω ∈ Live := by
    rcases eq_zero_or_pos v with rfl | hv
    · exact ae_of_all _ fun ω _ => by
        have h := state_initial F w dt x Stages ω
        have hz : Z 0 ω = (x,y) :=
          Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun j => congrFun h (.inr j))
        rw [hz]
        exact z₀.property
    · exact (hHealthy v hv).mono fun _ hw hl => (hw hl).1
  have hLive : ∀ᵐ ω ∂P, ((t:ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      Z (t:ℝ).toNNReal ω ∈ Live ∧
      Sum.elim (Z (t:ℝ).toNNReal ω).1 (Z (t:ℝ).toNNReal ω).2 ∘ r ∈ scalarInteriorProduct I m := by
    simp only [Real.toNNReal_coe]
    exact (hHealthy t ((zero_le : 0 ≤ s).trans_lt hst)).mono
      (fun _ hw hl => ⟨(hw hl).1,(hw hl).2.2⟩)
  have hElapsed : ((t:ℝ)-s).toNNReal = T.val := by
    change ((t:ℝ)-s).toNNReal = t-s
    rw [← NNReal.coe_sub hst.le,Real.toNNReal_coe]
  have hElapsedPos : 0 < (t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  let _ : IsFiniteKernel K := F₀.actualTwoRegularUnequalBlockKernel_isFinite hlu hNull₀ Lb hb R G hc T
  have hSupp (v : Live) :
      ∀ᵐ z ∂K v, Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m :=
    F₀.actualTwoRegularBlockKernel_ae_terminalInterior hlu hNull₀ Lb hb R G hc weak
      (isClosed_unequalInterlacing (n+1)) (fun i j => if i.val ≤ j.val then 1 else 0) T v r
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests_supported_interior
    P r R.isOpen hS z₀ Z τ hτ hObs K s t A₀ hLive hSupp
  intro f hf
  let J := tsupport f
  let g := rankedLiveCompactFunction (S := Live) r f
  let Q := F₀.actualTwoRegularRankedBlockTest hlu hNull₀ Lb hb R G hc r (K := J) f
  have hJ : IsCompact J := f.hasCompactSupport
  have hAct (v : Live) : (∫ z, g z ∂K v) = Q ((t:ℝ)-s) (Sum.elim v.val.1 v.val.2) := by
    have h := F₀.actualTwoRegularRankedBlockTest_eq_unequalKernel_integral
      hlu hNull₀ Lb hb R G hc hJ hf f Subset.rfl hElapsedPos v
    simpa only [Q,g,K,hElapsed] using h.symm
  have hStart' : Sum.elim x y ∈ rankedStateCarrier l u r :=
    ⟨monotone_unequalFlowRankEquiv hStart,hy,hx,dual_starts_mem (ER := ER)⟩
  have hBound (ε : ℝ) (hε : 0 < ε) (z : Idx → ℝ) (hz : z ∈ rankedStateCarrier l u r) :
      ‖Q ε z‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
    let e := rankedTerminalPairEquiv r
    have hWeak := (mem_weakChamber_iff_rankedTerminalUnequal (z ∘ r)).mp hz.1
    have hEq : e (z ∘ r) = (fun i => z (.inl i),fun j => z (.inr j)) := by
      apply Prod.ext
      · funext i
        rw [rankedTerminalPairEquiv_fst_apply]
        simp [Function.comp_def]
      · funext j
        rw [rankedTerminalPairEquiv_snd_apply]
        simp [Function.comp_def]
    change unequalInterlaces (e (z ∘ r)).1 (e (z ∘ r)).2 at hWeak
    rw [hEq] at hWeak
    let v : Live := ⟨(fun i => z (.inl i),fun j => z (.inr j)),hWeak,hz.2.1,hz.2.2.1,hz.2.2.2⟩
    have hv : Sum.elim v.val.1 v.val.2 = z := by
      funext i
      cases i <;> rfl
    have h := F₀.norm_actualTwoRegularRankedBlockTest_le hlu hNull₀ Lb hb R G hc
      hJ hf f Subset.rfl hε v
    simpa only [Q,hv] using h
  let U : LifetimeScalarKernelFamily a b D hB₀ ℱ₀ hB₀a hind₀ :=
    (exists_lifetimeScalarKernelFamily_of_regular hB₀ ℱ₀ hB₀a hind₀
      (fun N _ hN => hNull₀ N hN) R hc D).some
  have hInit (z : Idx → ℝ) (hz : z ∘ r ∈ interiorStrictChamber I m) :
      Tendsto (fun ε : ℝ => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (f (z ∘ r))) :=
    F₀.tendsto_actualTwoRegularRankedBlockTest_initial_of_tendsto hlu hNull₀ Lb hb R G hc r U
      ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin
      hJ hf f f.continuous f.hasCompactSupport Subset.rfl
      (fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 ((r).symm i))
      hz.1 tendsto_const_nhds
  have hDelay := actualRankedBlockKilled_setIntegral_increment_zero F₀ hlu hNull₀ Lb hb R G hc
    F w x A (fun N _ => hNull N) hcross hjoint r hJ hf f f.continuous
  have hRight (ε : ℝ) (hε : 0 < ε) (z : Idx → ℝ) (hz : z ∈ rankedStateCarrier l u r) :
      ContinuousAt (fun v : ℝ => Q v z) ε := by
    exact F₀.actualTwoRegularRankedBlockTest_continuousAt_time hlu hNull₀ Lb hb R G hc
      r hJ hf f f.continuous hε z hz.2.2.1 hz.2.2.2
  have hh := conditional_terminal_eq_of_positiveDelay F w x A r R hlu Dₗ Dᵤ
    hInd hRank hStart' Q f hDelay ‖f.toBoundedContinuousFunction‖
    (norm_nonneg _) hBound hInit hRight hst A₀ hA₀
  have hLater : nnrealKilledCarrierTest z₀ Z τ g t =ᵐ[P]
      fun ω => if (t : WithTop ℝ≥0) < τ ω then f (stateAt t ω ∘ r) else 0 := by
    filter_upwards [hLiveAt t] with ω h
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (t:ℝ) ω (by simpa only [Real.toNNReal_coe] using h ht)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left ht,g,
        rankedLiveCompactFunction_apply,hz,hZ]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right ht]
  have hEarlier : nnrealKilledCarrierTest z₀ Z τ (fun v => ∫ z, g z ∂K v) s =ᵐ[P]
      kill (fun _ z => Q ((t:ℝ)-s) z) s := by
    filter_upwards [hLiveAt s] with ω h
    by_cases hs : (s : WithTop ℝ≥0) < τ ω
    · have hz := liveCarrierPath_coe_of_mem z₀ Z (s:ℝ) ω (by simpa only [Real.toNNReal_coe] using h hs)
      simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left hs,hAct,hz,hZ,killedTest]
    · simp only [nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right hs,killedTest]
  change (∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ g t ω ∂P) =
    ∫ ω in A₀, nnrealKilledCarrierTest z₀ Z τ (fun v => ∫ z, g z ∂K v) s ω ∂P
  rw [integral_congr_ae (ae_restrict_of_ae hLater),integral_congr_ae (ae_restrict_of_ae hEarlier)]
  exact hh.2.2

include hNull hcross hjoint Dₗ Dᵤ in
/-- The constructed unequal-size SDER has the literal two-regular-wall
density at each positive time on the original ambient pair. -/
theorem unequalTwoRegular_killedLaw_eq_block
    (hInd : ∀ i j, IndepFun (fun ω v => XB i v ω) (fun ω v => YB j v ω) P)
    (hStart : unequalInterlaces x y) (hx : ∀ i, x i ∈ Icc l u) (hy : StrictMono y)
    {t : ℝ≥0} (ht : 0 < t) :
    let z₀ := unequalTwoRegularInitialState hStart hx hy (dual_starts_mem (ER := ER))
    let p := F₀.reflectedLebesgueDensity hlu hNull₀ Lb hb R t
    let pY := actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull₀ hc
      (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)) t
    Measure.map (Subtype.val : Live → (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
      (nnrealKilledCarrierMeasure P z₀ Z τ t) =
      (terminalInterlacingVolume weak I).withDensity
        (fun z => ENNReal.ofReal (BlockFormula.unequalDensity p (F₀.reflectedClosedRealCDF hlu t)
          pY (scalarScaleDensity a b c 1) x z.1 y z.2)) := by
  intro z₀ p pY
  have hZ₀ : ∀ᵐ ω ∂P, Z 0 ω = z₀.val := by
    exact ae_of_all _ fun ω =>
      Prod.ext (funext fun i => congrFun (state_initial F w dt x Stages ω) (.inl i))
        (funext fun j => congrFun (state_initial F w dt x Stages ω) (.inr j))
  have hLife : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω :=
    ae_of_all _ fun ω => DualInterlacingClock.lifetime_pos F dt (A.delta_pos 0) (A.gap 0) ω
  have h₀ := nnrealKilledCarrierMeasure_zero_eq_dirac P z₀ Z τ hZ₀ hLife
  have hBind := unequalTwoRegular_killedLaw_eq_bind F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    F x A hNull hcross hjoint hInd hStart hx hy (s := 0) ht univ MeasurableSet.univ
  simp only [Measure.restrict_univ,tsub_zero] at hBind
  change nnrealKilledCarrierMeasure P z₀ Z τ t =
    (nnrealKilledCarrierMeasure P z₀ Z τ 0).bind (κ ⟨t,ht⟩) at hBind
  rw [hBind,h₀,Measure.dirac_bind (Kernel.measurable _) z₀]
  exact F₀.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull₀ Lb hb R G hc ⟨t,ht⟩ z₀

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
