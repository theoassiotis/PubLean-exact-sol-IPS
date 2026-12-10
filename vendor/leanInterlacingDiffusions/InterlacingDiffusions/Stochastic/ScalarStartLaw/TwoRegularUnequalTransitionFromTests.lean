module

public import InterlacingDiffusions.Kernel.RankedHalfClosedConditionalTransition
public import InterlacingDiffusions.Kernel.ConditionalKilledBackwardLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRankedKernelTests

/-! Upgrade the actual positive-delay compact block identity to the full
conditional transition on the live carrier, for any initial distribution. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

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
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "Idx" => Fin (n+1) ⊕ Fin n
local notation "m" => 2*n+1
local notation "Live" => twoRegularUnequalBlockLiveSet l u n
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "rk" => unequalFlowRankEquiv n

/-- The actual block gives the conditional killed transition once the
SDER-specific positive-delay identity and the fixed-time health of
surviving observations have been proved. The inputs allow a random start. -/
theorem actualTwoRegularUnequal_killedLaw_eq_bind_of_positiveDelay
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → Pair) (τ : Ω → WithTop ℝ≥0) (z₀ : Live)
    (hτ : ∀ v : ℝ≥0, MeasurableSet {ω | (v : WithTop ℝ≥0) < τ ω})
    (hZ : ∀ v, Measurable (Z v))
    (hLiveAt : ∀ v : ℝ≥0, ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω → Z v ω ∈ Live)
    (hStrict : ∀ v : ℝ≥0, 0 < v → ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω →
      Sum.elim (Z v ω).1 (Z v ω).2 ∘ rk ∈ interiorStrictChamber I m)
    (hDelay : ∀ (f : C_c((Fin (2*n+1) → ℝ), ℝ)), tsupport f ⊆ scalarInteriorProduct I m →
      ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A₀ : Set Ω, MeasurableSet[ℱ s] A₀ →
      let Q (v : ℝ≥0) (ω : Ω) : ℝ := if (v : WithTop ℝ≥0) < τ ω then
        F₀.actualTwoRegularRankedBlockTest hlu hNull₀ Lb hb R G hc rk (K := tsupport f)
          f (θ-(v : ℝ)) (Sum.elim (Z v ω).1 (Z v ω).2) else 0
      Integrable (fun ω => Q t ω-Q s ω) P ∧ (∫ ω in A₀, Q t ω-Q s ω ∂P) = 0)
    {s t : ℝ≥0} (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let T : ScalarPositiveTime := ⟨t-s,tsub_pos_of_lt hst⟩
    let K := F₀.actualTwoRegularUnequalBlockKernel hlu hNull₀ Lb hb R G hc T
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ s).bind K := by
  intro T K
  classical
  have hw := isClosed_unequalInterlacing n
  have hS : MeasurableSet Live := measurableSet_twoRegularBlockLiveCarrier weak hw
  let _ : IsFiniteKernel K := F₀.actualTwoRegularUnequalBlockKernel_isFinite hlu hNull₀ Lb hb R G hc T
  have hSupp (v : Live) :
      ∀ᵐ z ∂K v, Sum.elim z.val.1 z.val.2 ∘ rk ∈ scalarInteriorProduct I m :=
    F₀.actualTwoRegularBlockKernel_ae_terminalInterior hlu hNull₀ Lb hb R G hc weak
      hw (fun i j => if i.val ≤ j.val then 1 else 0) T v rk
  have ht : 0 < t := zero_le.trans_lt hst
  have hLive : ∀ᵐ ω ∂P, ((t:ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      Z (t:ℝ).toNNReal ω ∈ Live ∧
      Sum.elim (Z (t:ℝ).toNNReal ω).1 (Z (t:ℝ).toNNReal ω).2 ∘ rk ∈ scalarInteriorProduct I m := by
    simp only [Real.toNNReal_coe]
    filter_upwards [hLiveAt t,hStrict t ht] with ω hw hInside hl
    exact ⟨hw hl,(hInside hl).2⟩
  apply nnrealKilledCarrierMeasure_eq_bind_of_ranked_conditional_tests_supported_interior
    P rk R.isOpen hS z₀ Z τ hτ hZ K s t A₀ hLive hSupp
  intro f hf
  let J := tsupport f
  let g := rankedLiveCompactFunction (S := Live) rk f
  let Q₀ := F₀.actualTwoRegularRankedBlockTest hlu hNull₀ Lb hb R G hc rk (K := J) f
  let Q (ε : ℝ) (z : Live) := Q₀ ε (Sum.elim z.val.1 z.val.2)
  let Gt (ε : ℝ) (v : ℝ≥0) := nnrealKilledCarrierTest z₀ Z τ (Q ε) (v : ℝ)
  let Raw (ε : ℝ) (v : ℝ≥0) (ω : Ω) := if (v : WithTop ℝ≥0) < τ ω then
    Q₀ ε (Sum.elim (Z v ω).1 (Z v ω).2) else 0
  have hJ : IsCompact J := f.hasCompactSupport
  have hRow (ε : ℝ) (hε : 0 < ε) (z : Live) :
      Q ε z = ∫ y, g y ∂F₀.actualTwoRegularUnequalBlockKernel hlu hNull₀ Lb hb R G hc
        ⟨ε.toNNReal,Real.toNNReal_pos.mpr hε⟩ z :=
    F₀.actualTwoRegularRankedBlockTest_eq_unequalKernel_integral
      hlu hNull₀ Lb hb R G hc hJ hf f Subset.rfl hε z
  have hCap (ε : ℝ) (hε : 0 < ε) (z : Live) : ‖Q ε z‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
    F₀.norm_actualTwoRegularRankedBlockTest_le hlu hNull₀ Lb hb R G hc hJ hf f Subset.rfl hε z
  have hRaw (ε : ℝ) (v : ℝ≥0) : Gt ε v =ᵐ[P] Raw ε v := by
    filter_upwards [hLiveAt v] with ω hw
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · have he := liveCarrierPath_coe_of_mem z₀ Z (v : ℝ) ω
        (by simpa only [Real.toNNReal_coe] using hw h)
      simp only [Gt,Raw,nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_left h,Q,he]
    · simp only [Gt,Raw,nnrealKilledCarrierTest,Real.toNNReal_coe,ite_eq_right h]
  have hGtCap (ε : ℝ) (hε : 0 < ε) (v : ℝ≥0) (ω : Ω) :
      ‖Gt ε v ω‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
    unfold Gt nnrealKilledCarrierTest
    split_ifs
    · exact hCap ε hε _
    · exact norm_zero.trans_le (norm_nonneg _)
  have hGMeas (ε : ℝ) (hε : 0 < ε) (v : ℝ≥0) : Measurable (Gt ε v) := by
    have hQ : Measurable (Q ε) := by
      let Kε := F₀.actualTwoRegularUnequalBlockKernel (n := n) hlu hNull₀ Lb hb R G hc
        ⟨ε.toNNReal,Real.toNNReal_pos.mpr hε⟩
      have hh : Q ε = fun z => ∫ y, g y ∂Kε z := funext (hRow ε hε)
      rw [hh]
      exact g.continuous.stronglyMeasurable.integral_kernel.measurable
    let D := {ω | (v : WithTop ℝ≥0) < τ ω}
    change Measurable (fun ω => if ((v : ℝ).toNNReal : WithTop ℝ≥0) < τ ω then
      Q ε (liveCarrierPath z₀ Z (v : ℝ) ω) else 0)
    simp only [Real.toNNReal_coe]
    exact (hQ.comp (liveCarrierPath_measurable hS z₀ Z hZ _)).piecewise (hτ v) measurable_const
  have hIG (ε : ℝ) (hε : 0 < ε) (v : ℝ≥0) : Integrable (Gt ε v) P :=
    Integrable.of_bound (hGMeas ε hε v).aestronglyMeasurable _ (ae_of_all _ (hGtCap ε hε v))
  have hgap : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hBack : ∀ ε > 0, (∫ ω in A₀, Gt ε t ω ∂P) = ∫ ω in A₀, Gt ((t : ℝ)-s+ε) s ω ∂P := by
    intro ε hε
    have he₁ : (t : ℝ)+ε-t=ε := by ring
    have he₂ : (t : ℝ)+ε-s=(t : ℝ)-s+ε := by ring
    have hmean := (hDelay f hf ((t : ℝ)+ε) s t hst.le (by linarith) A₀ hA₀).2
    have hZero : (∫ ω in A₀, Raw ε t ω - Raw ((t : ℝ)-s+ε) s ω ∂P) = 0 := by
      simpa only [he₁,he₂] using hmean
    have hX := (hRaw ε t).symm
    have hY := (hRaw ((t : ℝ)-s+ε) s).symm
    have h := (integral_congr_ae
      (ae_restrict_of_ae (hX.sub hY)) : (∫ ω in A₀, Raw ε t ω - Raw ((t : ℝ)-s+ε) s ω ∂P) = _)
    rw [h] at hZero
    change (∫ ω in A₀, Gt ε t ω-Gt ((t : ℝ)-s+ε) s ω ∂P) = 0 at hZero
    rw [integral_sub (hIG ε hε t).integrableOn (hIG _ (add_pos hgap hε) s).integrableOn,
      sub_eq_zero] at hZero
    exact hZero
  have hRight (z : Live) : Tendsto (fun ε => Q ε z) (𝓝[>] ((t : ℝ)-s))
      (𝓝 (Q ((t : ℝ)-s) z)) :=
    (F₀.actualTwoRegularRankedBlockTest_continuousAt_time hlu hNull₀ Lb hb R G hc rk hJ hf
      f f.continuous hgap (Sum.elim z.val.1 z.val.2) z.property.2.2.1 z.property.2.2.2
      ).tendsto.mono_left nhdsWithin_le_nhds
  let good : Set Live := {z | Sum.elim z.val.1 z.val.2 ∘ rk ∈ interiorStrictChamber I m}
  let U : LifetimeScalarKernelFamily a b D hB₀ ℱ₀ hB₀a hind₀ :=
    (exists_lifetimeScalarKernelFamily_of_regular hB₀ ℱ₀ hB₀a hind₀
      (fun N _ hN => hNull₀ N hN) R hc D).some
  have hInit (z : Live) (hz : z ∈ good) : Tendsto (fun ε => Q ε z) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) := by
    change Sum.elim z.val.1 z.val.2 ∘ rk ∈ interiorStrictChamber I m at hz
    have hzI (i : Idx) : Sum.elim z.val.1 z.val.2 i ∈ I := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz.2 ((rk).symm i)
    exact F₀.tendsto_actualTwoRegularRankedBlockTest_initial_of_tendsto hlu hNull₀ Lb hb R G hc rk U
      ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin hJ hf f f.continuous f.hasCompactSupport Subset.rfl
      hzI hz.1 tendsto_const_nhds
  have hGood : ∀ᵐ ω ∂P, ((t : ℝ).toNNReal : WithTop ℝ≥0) < τ ω →
      liveCarrierPath z₀ Z (t : ℝ) ω ∈ good := by
    filter_upwards [hLiveAt t,hStrict t ht] with ω hw hh h
    have h' : (t : WithTop ℝ≥0) < τ ω := by simpa only [Real.toNNReal_coe] using h
    change Sum.elim (liveCarrierPath z₀ Z (t : ℝ) ω).val.1 (liveCarrierPath z₀ Z (t : ℝ) ω).val.2
      ∘ rk ∈ interiorStrictChamber I m
    rw [liveCarrierPath_coe_of_mem z₀ Z _ _ (by simpa only [Real.toNNReal_coe] using hw h')]
    simpa only [Real.toNNReal_coe] using hh h'
  have hlim := nnrealKilledCarrier_setIntegral_eq_of_conditional_backward_at_good_time
    A₀ z₀ Z τ g Q good s.coe_nonneg (NNReal.coe_lt_coe.mpr hst) hRight hBack hInit hGood
    (fun ε hε => ⟨(hGMeas ε hε t).aestronglyMeasurable,
      (hGMeas _ (add_pos hgap hε) s).aestronglyMeasurable⟩)
    (fun _ => ‖f.toBoundedContinuousFunction‖) (integrable_const _)
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖Gt ε t ω‖ ≤ ‖f.toBoundedContinuousFunction‖ ∧
      ‖Gt ((t : ℝ)-s+ε) s ω‖ ≤ ‖f.toBoundedContinuousFunction‖ from
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 from self_mem_nhdsWithin).mono
        fun ε hε => ae_of_all _ fun ω => ⟨hGtCap ε hε t ω,hGtCap _ (add_pos hgap hε) s ω⟩)
  have hTime : ((t : ℝ)-s).toNNReal = T.val := by
    change ((t : ℝ)-s).toNNReal = t-s
    rw [← NNReal.coe_sub hst.le,Real.toNNReal_coe]
  have hAct (z : Live) : Q ((t : ℝ)-s) z = ∫ y, g y ∂K z := by
    simpa only [hTime,K] using hRow _ hgap z
  have hEq : Q ((t : ℝ)-s) = fun z => ∫ y, g y ∂K z := funext hAct
  rw [hEq] at hlim
  exact hlim.2.2

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
