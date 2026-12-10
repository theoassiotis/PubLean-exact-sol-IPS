module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomKilledBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularConditionalLimit

/-! Remove the positive delay in the conditional determinant for the
initially random supplied regular solution. Fixed-time boundary nullity
and boundedness control the approximation at zero remaining time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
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
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))
  {nx n : ℕ} [Nonempty (Fin nx)]
  {B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {w : InterlacingWallIndices (Fin nx) (Fin (n+1))}
  {x : Fin nx → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)

local notation "ι" => Fin nx ⊕ Fin (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "κ" => A.clock C

variable {m : ℕ} (r : Fin m ≃ (Fin nx ⊕ Fin (n+1))) {K : Set (Fin m → ℝ)}
  (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
  (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)

include C hK hKI hf q₀ huv hEnd in
set_option maxHeartbeats 2400000 in
/-- Remove the remaining delay on the supplied regular system from
its qualified actual death faces and the strict-start initial trace. -/
theorem actualRankedRegularKilledBlock_conditional_terminal_eq_of_endpoint
    (hDeath : A.cutoffDeathAdmissible C c k q₀)
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (hInd : ∀ i k, IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
    (hRank : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ), StrictMono v →
      (∀ i k, w.lower i=some k → v k<u i) → (∀ i k, w.upper i=some k → u i<v k) →
      StrictMono (Sum.elim u v ∘ r))
    (hStart : ∀ ω, Sum.elim x (y ω) ∘ r ∈ weakChamber m)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hBound : ∀ ε>0, ∀ z∈regularRankedStateCarrier I wall r,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z‖ ≤ C₀)
    (hInit : ∀ z : ι → ℝ, z ∘ r ∈ interiorStrictChamber I m →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v r (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ r))))
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Target := fun ω => if (t : WithTop ℝ≥0) < S.lifetime ω then f (A.state t ω ∘ r) else 0
    let Back := A.killedTest (fun _ z =>
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ((t:ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ ω in A₀, Target ω ∂P) = (∫ ω in A₀, Back ω ∂P) := by
  classical
  let Z := A.state
  let τR := fun ω => nnrealClockToReal (S.lifetime ω)
  let ZR := fun u : ℝ => Z u.toNNReal
  let g (z : ι → ℝ) := f (z ∘ r)
  let Q₀ (ε : ℝ) (z : ι → ℝ) :=
    X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z
  let Carrier := regularRankedStateCarrier I wall r
  let Qg (ε : ℝ) (z : ι → ℝ) := if z∈Carrier then Q₀ ε z else 0

  have hLife := S.ae_lifetime_pos
  let Zi (ω : Ω) : ι → ℝ := Sum.elim x (y ω)
  have hZ0 : Z 0 =ᵐ[P] Zi := by
    filter_upwards [A.observation_eq_supplied_predeath C hy,hLife,S.upper_initial,S.lower_initial]
      with ω hObs hLive hX hY
    change Sum.elim (A.observation 0 ω).1 (A.observation 0 ω).2 = Zi ω
    rw [hObs 0 (by simpa only [WithTop.coe_zero] using hLive)]
    exact congrArg₂ (@Sum.elim _ _ ℝ) (funext hX) hY
  have hStartCarrier (ω : Ω) : Zi ω ∈ Carrier := by
    refine ⟨hStart ω,?_,?_⟩
    · intro i
      exact C.inner.chart_subset_state 0 (C.x_mem_inner 0 i)
    · intro k
      exact E.inside 0 (Ioo_subset_Icc_self ((G k).initial_mem 0 ω))
  have hHealthy (u : ℝ≥0) (hu : 0 < u) : ∀ᵐ ω ∂P,
      (u : WithTop ℝ≥0) < S.lifetime ω → Z u ω ∘ r ∈ interiorStrictChamber I m := by
    filter_upwards [A.fixedTime_live_state_healthy_of_bcPlus C hy R D hInd hu,
      A.observation_eq_supplied_predeath C hy] with ω hStrict hObs hLive
    obtain ⟨hX,hY,hOrder,hLo,hHi⟩ := hStrict hLive
    change Sum.elim (A.observation u ω).1 (A.observation u ω).2 ∘ r ∈ interiorStrictChamber I m
    rw [hObs u hLive]
    refine ⟨hRank _ _ hOrder hLo hHi,?_⟩
    intro i
    rcases hr : r i with i' | k
    · change Sum.elim (S.upper u ω) (S.lower u ω) (r i) ∈ I
      rw [hr]
      exact hX i'
    · change Sum.elim (S.upper u ω) (S.lower u ω) (r i) ∈ I
      rw [hr]
      exact hY k
  have hCarrier (u : ℝ≥0) : ∀ᵐω ∂P,(u:WithTop ℝ≥0)<S.lifetime ω → Z u ω∈Carrier := by
    by_cases hu : u=0
    · subst u
      filter_upwards [hZ0] with ω he _
      simpa only [he] using hStartCarrier ω
    · filter_upwards [hHealthy u (pos_iff_ne_zero.mpr hu)] with ω hh hLive
      have h := hh hLive
      refine ⟨h.1.monotone,?_,?_⟩
      · intro i
        exact mem_insert_of_mem wall (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2 (r.symm (.inl i)))
      · intro j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2 (r.symm (.inr j))
  have hGate (ε : ℝ) (u : ℝ≥0) :
      killedTerminalTest τR ZR (Qg ε) (u:ℝ) =ᵐ[P]
        A.killedTest (fun _ z => Q₀ ε z) u := by
    filter_upwards [hCarrier u] with ω hh
    have he := lt_nnrealClockToReal_iff u.coe_nonneg (S.lifetime ω)
    dsimp only [killedTerminalTest,killedTest,τR,ZR]
    simp only [he,Real.toNNReal_coe]
    by_cases hLive : (u:WithTop ℝ≥0)<S.lifetime ω
    · simp only [ite_eq_left hLive,Qg,ite_eq_left (hh hLive)]
      rfl
    · simp only [ite_eq_right hLive]

  have hZiMeas : Measurable Zi := by
    have hm : Measurable y := (RandomInitialDualClock.initial_measurable F).mono (ℱ.le 0) le_rfl
    exact Measurable.of_eval fun l => by
      cases l with
      | inl i => exact measurable_const
      | inr k => exact (measurable_pi_apply k).comp hm
  have hZiInt (θ : ℝ) (hθ : 0 < θ) : Integrable (fun ω => Q₀ θ (Zi ω)) P := by
    obtain ⟨n',hChart,_⟩ := exists_regular_test_chart W C.inner 0
    let Chart : Set (ℝ × (ι → ℝ)) :=
      Ioi (0 : ℝ) ×ˢ univ.pi (Sum.elim (fun _ : Fin nx => Icc (W.lower n') (W.upper n'))
        (fun _ : Fin (n+1) => I))
    have hCont := X₀.continuousOn_actualRankedRegularBlockTest_of_chart Y₀ R D hNull₀ hc hk
      L hb hρ hNoise u v huv q₀ hEnd r hKI hK f hf n'
    have hMap (ω : Ω) : (θ,Zi ω) ∈ Chart := by
      refine ⟨hθ,mem_univ_pi.mpr ?_⟩
      intro l
      cases l with
      | inl i => exact hChart (C.x_mem_inner 0 i)
      | inr k => exact (hStartCarrier ω).2.2 k
    let Zc (ω : Ω) : Chart := ⟨(θ,Zi ω),hMap ω⟩
    have hMeas : Measurable Zc := (measurable_const.prodMk hZiMeas).subtype_mk
    have hfun : Measurable (fun z : Chart => Q₀ z.val.1 z.val.2) :=
      (continuousOn_iff_continuous_domRestrict.mp hCont).measurable
    exact Integrable.of_bound (hfun.comp hMeas).aestronglyMeasurable C₀
      (Eventually.of_forall fun ω => hBound θ hθ (Zi ω) (hStartCarrier ω))
  have hInt (θ : ℝ) (obs : ℝ≥0) (huθ : (obs:ℝ)<θ) :
      Integrable (A.killedTest (fun v z => Q₀ (θ-v) z) obs) P := by
    have hd := A.actualRankedRegularKilledBlock_conditional_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hEnd C hDeath hy hcross hjoint r hK hKI f hf θ 0 obs
      (show (0:ℝ≥0)≤obs from bot_le) huθ univ MeasurableSet.univ
    have hz : A.killedTest (fun v z => Q₀ (θ-v) z) 0 =ᵐ[P] fun ω => Q₀ θ (Zi ω) := by
      filter_upwards [hLife,hZ0] with ω hω h0
      change (if (0:WithTop ℝ≥0)<S.lifetime ω then Q₀ (θ-(0:ℝ)) (Z 0 ω) else 0)=Q₀ θ (Zi ω)
      rw [sub_zero,ite_eq_left hω,h0]
    have hi := hd.1.add (hZiInt θ (obs.coe_nonneg.trans_lt huθ))
    apply hi.congr
    filter_upwards [hz] with ω hω
    change A.killedTest (fun v z => Q₀ (θ-v) z) obs ω -
      A.killedTest (fun v z => Q₀ (θ-v) z) 0 ω + Q₀ θ (Zi ω) =
      A.killedTest (fun v z => Q₀ (θ-v) z) obs ω
    rw [hω]
    ring
  have hPlainInt (ε : ℝ) (hε : 0<ε) (obs : ℝ≥0) :
      Integrable (A.killedTest (fun _ z => Q₀ ε z) obs) P := by
    have h := hInt ((obs:ℝ)+ε) obs (by linarith)
    apply h.congr
    exact Eventually.of_forall fun ω => by
      simp only [killedTest,add_sub_cancel_left]
  have hrem : 0<(t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hBack : ∀ε>0,
      (∫ω in A₀,killedTerminalTest τR ZR (Qg ε) (t:ℝ) ω ∂P) =
        ∫ω in A₀,killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ) ω ∂P := by
    intro ε hε
    have hiT := hPlainInt ε hε t
    have hiS := hPlainInt ((t:ℝ)-s+ε) (add_pos hrem hε) s
    have hd := A.actualRankedRegularKilledBlock_conditional_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hEnd C hDeath hy hcross hjoint r hK hKI f hf ((t:ℝ)+ε) s t hst.le (by linarith) A₀ hA₀
    have hzt : (t:ℝ)+ε-t=ε := by ring
    have hzs : (t:ℝ)+ε-s=(t:ℝ)-s+ε := by ring
    have hz := hd.2
    simp only [killedTest,hzt,hzs] at hz
    change (∫ω in A₀,A.killedTest (fun _ z => Q₀ ε z) t ω-
      A.killedTest (fun _ z => Q₀ ((t:ℝ)-s+ε) z) s ω ∂P)=0 at hz
    rw [integral_sub hiT.integrableOn hiS.integrableOn,sub_eq_zero] at hz
    exact (integral_congr_ae (ae_restrict_of_ae (hGate ε t))).trans
      (hz.trans (integral_congr_ae (ae_restrict_of_ae (hGate ((t:ℝ)-s+ε) s))).symm)
  have hRight : ∀z, Tendsto (fun ε => Qg ε z) (𝓝[>] ((t:ℝ)-s)) (𝓝 (Qg ((t:ℝ)-s) z)) := by
    intro z
    by_cases hz : z∈Carrier
    · have hh := X₀.tendsto_actualRankedRegularBlockTest_right_pos Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v huv q₀ hEnd r hKI hK f hf z hz.2.1 hz.2.2 hrem
      simpa only [Qg,ite_eq_left hz] using hh
    · simpa only [Qg,ite_eq_right hz] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) _ (𝓝 0))
  let good := {z : ι → ℝ | z ∘ r∈interiorStrictChamber I m}
  have hInitG : ∀z∈good,Tendsto (fun ε => Qg ε z) (𝓝[>] (0:ℝ)) (𝓝 (g z)) := by
    intro z hz
    have hzc : z∈Carrier := by
      refine ⟨hz.1.monotone,?_,?_⟩
      · intro i
        exact mem_insert_of_mem wall (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 (r.symm (.inl i)))
      · intro j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 (r.symm (.inr j))
    simpa only [Qg,ite_eq_left hzc] using hInit z hz
  have hGood : ∀ᵐω ∂P,(t:ℝ) < τR ω → ZR (t:ℝ) ω∈good := by
    filter_upwards [hHealthy t ((show (0:ℝ≥0)≤s from bot_le).trans_lt hst)] with ω hh hLive
    have hτ : (t:WithTop ℝ≥0)<S.lifetime ω := by
      simpa only [Real.toNNReal_coe] using ((lt_nnrealClockToReal_iff t.coe_nonneg (S.lifetime ω)).mp hLive)
    change Z (t:ℝ).toNNReal ω ∘ r∈interiorStrictChamber I m
    simpa only [Real.toNNReal_coe] using hh hτ
  have hMeas : ∀ε>0,AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ε) (t:ℝ)) P ∧
      AEStronglyMeasurable (killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ)) P := by
    intro ε hε
    exact ⟨(hPlainInt ε hε t).aestronglyMeasurable.congr (hGate ε t).symm,
      (hPlainInt ((t:ℝ)-s+ε) (add_pos hrem hε) s).aestronglyMeasurable.congr (hGate ((t:ℝ)-s+ε) s).symm⟩
  have hQgBound (ε : ℝ) (hε : 0<ε) (z : ι → ℝ) : ‖Qg ε z‖≤C₀ := by
    by_cases hz : z∈Carrier
    · simpa only [Qg,ite_eq_left hz] using hBound ε hε z hz
    · simpa only [Qg,ite_eq_right hz,norm_zero] using hC₀
  have hDom : ∀ᶠε in 𝓝[>] (0:ℝ),∀ᵐω ∂P,
      ‖killedTerminalTest τR ZR (Qg ε) (t:ℝ) ω‖≤C₀ ∧
      ‖killedTerminalTest τR ZR (Qg ((t:ℝ)-s+ε)) (s:ℝ) ω‖≤C₀ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall fun ω => by
      constructor
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ε hε _ | simpa only [norm_zero] using hC₀
      · dsimp only [killedTerminalTest]
        split_ifs <;> first | exact hQgBound ((t:ℝ)-s+ε) (add_pos hrem hε) _ | simpa only [norm_zero] using hC₀
  have hlim := killedTerminal_setIntegral_eq_of_conditional_backward_at_good_time
    A₀ τR ZR g Qg good hRight hBack hInitG hGood hMeas (fun _ => C₀) (integrable_const _) hDom
  have hTarget : killedTerminalTest τR ZR g (t:ℝ) =
      (fun ω => if (t:WithTop ℝ≥0)<S.lifetime ω then f (Z t ω ∘ r) else 0) := by
    funext ω
    simp only [killedTerminalTest,τR,ZR,g,lt_nnrealClockToReal_iff t.coe_nonneg,Real.toNNReal_coe]
  refine ⟨hlim.1.congr (Eventually.of_forall (congrFun hTarget)),hlim.2.1.congr (hGate ((t:ℝ)-s) s),?_⟩
  rw [← integral_congr_ae (ae_restrict_of_ae (Eventually.of_forall (congrFun hTarget))),
    ← integral_congr_ae (ae_restrict_of_ae (hGate ((t:ℝ)-s) s))]
  exact hlim.2.2

include C hK hKI hf q₀ huv hSigma in
set_option maxHeartbeats 2400000 in
/-- Conditional zero-delay identity for the supplied regular killed
solution on each event of its earlier filtration. -/
theorem actualRankedRegularKilledBlock_conditional_terminal_eq
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (hInd : ∀ i k, IndepFun (fun ω s => B (.inl i) s ω) (fun ω s => B (.inr k) s ω) P)
    (hRank : ∀ (u : Fin nx → ℝ) (v : Fin (n+1) → ℝ), StrictMono v →
      (∀ i k, w.lower i=some k → v k<u i) → (∀ i k, w.upper i=some k → u i<v k) →
      StrictMono (Sum.elim u v ∘ r))
    (hStart : ∀ ω, Sum.elim x (y ω) ∘ r ∈ weakChamber m)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hBound : ∀ ε>0, ∀ z∈regularRankedStateCarrier I wall r,
      ‖X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ε z‖ ≤ C₀)
    (hInit : ∀ z : ι → ℝ, z ∘ r ∈ interiorStrictChamber I m →
      Tendsto (fun ε : ℝ => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v r (K:=K) f ε z) (𝓝[>] (0:ℝ)) (𝓝 (f (z ∘ r))))
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let Target := fun ω => if (t : WithTop ℝ≥0) < S.lifetime ω then f (A.state t ω ∘ r) else 0
    let Back := A.killedTest (fun _ z =>
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K:=K) f ((t:ℝ)-s) z) s
    Integrable Target P ∧ Integrable Back P ∧
      (∫ ω in A₀, Target ω ∂P) = (∫ ω in A₀, Back ω ∂P) :=
  A.actualRankedRegularKilledBlock_conditional_terminal_eq_of_endpoint X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv (Or.inl hSigma) C r hK hKI f hf
    (A.cutoffDeathAdmissible_of_opposite_sigma R q₀ hSigma C hy) hy hcross hjoint
    hInd hRank hStart C₀ hC₀ hBound hInit s t hst A₀ hA₀

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
