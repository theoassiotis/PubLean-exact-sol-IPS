module

public import InterlacingDiffusions.Stochastic.OneWallLifetimeTest
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkinData
public import InterlacingDiffusions.Analysis.ScalarDiffusionBoundedTest
public import LaguerreEvolution.Internal.CountableStoppingApproximation

/-! Dynkin's identity for the actual continued one-wall transition. Compact
interior tests have zero reflecting derivative and vanish at physical
death by genuine compact escape. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b E (fun _ => x))

theorem killed_cutoff_dynkin (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) (T : ℝ≥0) :
    (∫ ω, scalarLifetimeCutoff F.lifetime F.path f T ω ∂P) - f x =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω,
        scalarLifetimeCutoff F.lifetime F.path (scalarDiffusionGenerator a b f) r.toNNReal ω ∂P := by
  obtain ⟨E'⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected (E.cutoff_mem 0)
  obtain ⟨n,hn⟩ := E'.eventually_contains_compact hK hKI
  let p := E'.lower n
  let q := E'.upper n
  have hpq : p ≤ q := ((E'.lower_initial n).trans (E'.upper_initial n)).le
  have hDom : Icc p q ⊆ I := E'.inside n
  have hS : tsupport f ⊆ Icc p q := (hn n le_rfl).trans Ioo_subset_Icc_self
  have hZero₁ (y : ℝ) (hy : y ∉ Icc p q) : deriv f y = 0 :=
    deriv_of_notMem_tsupport (fun h => hy (hS h))
  have hZero₂ (y : ℝ) (hy : y ∉ Icc p q) : iteratedDeriv 2 f y = 0 := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact deriv_of_notMem_tsupport (fun h => hy (hS (tsupport_deriv_subset h)))
  obtain ⟨_,_,_,_,H,G,hH,hG,C_H,C_G,hHB,hGB,hHe,hGe⟩ :=
    R.exists_global_bounded_generator_test p q hpq hDom f hf hZero₁ hZero₂
  have hWall : deriv f wall = 0 :=
    deriv_of_notMem_tsupport (fun h => D.endpoint_outside (hKI h))
  obtain ⟨M,_,hMm,hMc,_,_,hEq⟩ :=
    F.exists_neumann_test_representation R D f hf hWall H G hH C_H hHB hHe hGe T
  let V (t : ℝ≥0) (ω : Ω) :=
    ∫ r in Ioc (0 : ℝ) (t : ℝ), scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω
  let ζ (ω : Ω) := min (T : WithTop ℝ≥0) (F.lifetime ω)
  have hζ : IsStoppingTime ℱ ζ := (isStoppingTime_const ℱ T).min F.lifetime_isStoppingTime
  obtain ⟨hMi,hMean⟩ := continuous_martingale_bounded_stopped_mean ℱ M hMm hMc ζ hζ T
    (fun _ => min_le_left _ _)
  have hM0 : M 0 =ᵐ[P] (fun _ => 0) := by
    filter_upwards [hEq] with ω hω
    have he := hω 0 bot_le (F.lifetime_pos ω)
    simp only [F.path_initial,NNReal.coe_zero,Ioc_eq_empty_of_le le_rfl,Measure.restrict_empty,
      integral_zero_measure,add_zero] at he
    exact add_left_cancel (he.symm.trans (add_zero (f x)).symm)
  have hMi0 : (∫ ω, stoppedValue M ζ ω ∂P) = 0 := by
    rw [hMean,integral_congr_ae hM0,integral_zero]
  have hVcont (ω : Ω) : Continuous (fun t => V t ω) :=
    F.cutoff_primitive_continuous G hG C_G hGB ω
  have hVInt : Integrable (V T) P := by
    let η := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
    let : IsFiniteMeasure η :=
      ⟨by dsimp only [η]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let g (z : ℝ × Ω) := scalarLifetimeCutoff F.lifetime F.path G z.1.toNNReal z.2
    have hgm : Measurable g := measurable_occupation_integrand F.path_joint_measurable
      F.lifetime_isStoppingTime.measurable' hG.measurable
    have hgi : Integrable g (η.prod P) := Integrable.of_bound hgm.aestronglyMeasurable C_G
      (Eventually.of_forall fun z => by
        simp only [g,scalarLifetimeCutoff]
        split_ifs
        · exact hGB _
        · simpa only [norm_zero] using (C_G.coe_nonneg))
    exact hgi.integral_prod_right
  have hStopped :
      scalarLifetimeCutoff F.lifetime F.path f T =ᵐ[P]
        fun ω => f x + V T ω + stoppedValue M ζ ω := by
    filter_upwards [hEq,hMc,F.clock_tendsto_finite_lifetime,F.finite_lifetime_compact_escape]
      with ω he hM hCl hEsc
    by_cases hLive : (T : WithTop ℝ≥0) < F.lifetime ω
    · have hζω : ζ ω = (T : WithTop ℝ≥0) := min_eq_left hLive.le
      simp only [scalarLifetimeCutoff,ite_eq_left hLive,stoppedValue,hζω,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
      exact he T le_rfl hLive
    · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp
        (ne_of_lt ((le_of_not_gt hLive).trans_lt (WithTop.coe_lt_top T)))
      have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs ▸ le_of_not_gt hLive)
      have hζω : ζ ω = (s : WithTop ℝ≥0) :=
        (min_eq_right (hs.symm.trans_le (WithTop.coe_le_coe.mpr hsT))).trans hs.symm
      have hVT : V T ω = V s ω := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hsT))
        intro r hr
        have hsr : (s : ℝ) < r := lt_of_not_ge (fun h => hr.2 ⟨hr.1.1,h⟩)
        have hsc : s < r.toNNReal := lt_of_not_ge (fun h =>
          hsr.not_ge (Real.toNNReal_le_iff_le_coe.mp h))
        exact ite_eq_right (fun h => hsc.not_gt (WithTop.coe_lt_coe.mp (h.trans_eq hs.symm)))
      have hcl := (hCl s hs.symm).mono_right nhdsWithin_le_nhds
      have hRhs : Tendsto (fun n => f x + V (F.clock n ω) ω + M (F.clock n ω) ω)
          atTop (𝓝 (f x + V s ω + M s ω)) :=
        (tendsto_const_nhds.add ((hVcont ω).tendsto s |>.comp hcl)).add (hM.tendsto s |>.comp hcl)
      have hEscape := hEsc s hs.symm (tsupport f) hK (hKI.trans (subset_insert _ _))
      have hF : Tendsto (fun n => f (F.path (F.clock n ω) ω)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (hEscape.mono fun n hn => (image_eq_zero_of_notMem_tsupport hn.2.2).symm)
      have hRhs0 := hF.congr' (hEscape.mono fun n hn =>
        he _ (hn.1.le.trans hsT) ((WithTop.coe_lt_coe.mpr hn.1).trans_eq hs))
      have hResult := tendsto_nhds_unique hRhs0 hRhs
      simp only [scalarLifetimeCutoff,ite_eq_right hLive,stoppedValue,hζω,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe,hVT]
      exact hResult
  rw [integral_congr_ae hStopped]
  have hi : (∫ ω, f x + V T ω + stoppedValue M ζ ω ∂P) =
      (∫ ω, f x + V T ω ∂P) + (∫ ω, stoppedValue M ζ ω ∂P) := by
    simpa only [Pi.add_apply] using integral_add ((integrable_const (f x)).add hVInt) hMi
  rw [hi,integral_add (integrable_const (f x)) hVInt,hMi0,add_zero,
    integral_const,probReal_univ,one_smul,add_sub_cancel_left]
  have hSwap := integral_bounded_occupation_swap (P := P) F.path_joint_measurable
    F.lifetime_isStoppingTime.measurable' hG.measurable C_G hGB T
  have hGfun : G = scalarDiffusionGenerator a b f := funext hGe
  simpa only [V,hGfun] using hSwap

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily


namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

private theorem integral_law_eq_cutoff (z : ↑(insert wall I : Set ℝ)) (g : ℝ → ℝ)
    (hg : Measurable g) (t : ℝ≥0) :
    (∫ y, g y ∂F.law z t) =
      ∫ ω, scalarLifetimeCutoff (F.actual z).lifetime (F.actual z).path g t ω ∂P := by
  let X := F.actual z
  have hs : MeasurableSet {ω | (t : WithTop ℝ≥0) < X.lifetime ω} :=
    measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable'
  have hX := ((X.path_adapted t).mono (ℱ.le t)).measurable
  rw [law,integral_map hX.aemeasurable hg.aestronglyMeasurable,← integral_indicator hs]
  simp only [scalarLifetimeCutoff,indicator_apply,mem_ofPred_eq,X]

/-- Original-coefficient compact C² tests give the actual pointwise Dynkin
identity, including starts at the regular reflecting endpoint. -/
theorem integral_realTimeKernel_dynkin (x : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) (t : ℝ≥0) :
    let K := F.realTimeKernel hNull R D L hb hρ hnoise
    (∫ y, f y ∂K t x) - f x =
      ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ y, scalarDiffusionGenerator a b f y ∂K s.toNNReal x := by
  let K := F.realStartKernel hNull R D L hb hρ hnoise
  change (∫ y, f y ∂K (x,t)) - f x =
    ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ y, scalarDiffusionGenerator a b f y ∂K (x,s.toNNReal)
  by_cases hx : x ∈ insert wall I
  · let z : ↑(insert wall I : Set ℝ) := ⟨x,hx⟩
    have he (s : ℝ≥0) : K (x,s) = F.law z s :=
      F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s) hx
    have hG := (scalarGenerator_continuous_compactSupport R hf hK hKI).1.measurable
    simp_rw [he,F.integral_law_eq_cutoff z f hf.continuous.measurable,
      F.integral_law_eq_cutoff z _ hG]
    exact (F.actual z).killed_cutoff_dynkin R D f hf hK hKI t
  · have he (s : ℝ≥0) : K (x,s) = 0 :=
      F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,s) hx
    simp_rw [he,integral_zero_measure,image_eq_zero_of_notMem_tsupport
      (fun h => hx (Or.inr (hKI h))),sub_zero,MeasureTheory.integral_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
