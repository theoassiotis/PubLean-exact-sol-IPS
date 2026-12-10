import ExactSolIPS.BesselLaplace
import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountIto
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
import ScalarFellerConsumer

open Filter MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open scoped NNReal Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def besselBackwardTest (δ rate T : ℝ) (s : ℝ) (z : Unit → ℝ) :=
  besselLaplace δ rate (T - s) (z ())

private def besselBackwardDomain (rate T : ℝ) : Set (ℝ × (Unit → ℝ)) :=
  {p | 0 < 1 + 2 * (T - p.1) * rate}

private theorem isOpen_besselBackwardDomain (rate T : ℝ) : IsOpen (besselBackwardDomain rate T) := by
  change IsOpen ((fun p : ℝ × (Unit → ℝ) => 1 + 2 * (T-p.1) * rate) ⁻¹' Ioi 0)
  exact isOpen_Ioi.preimage (by fun_prop)

set_option maxHeartbeats 700000 in
private def besselBackwardJets (δ rate T : ℝ) :
    InterlacingDiffusions.Analysis.C12JetsOn (besselBackwardDomain rate T)
      (besselBackwardTest δ rate T) := by
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let q (s : ℝ) := 1 + 2 * (T - s) * rate
  let k (s : ℝ) := rate / q s
  let U := besselBackwardDomain rate T
  have hq : Continuous (fun p : ℝ × (Unit → ℝ) => q p.1) := by unfold q; fun_prop
  have hk : ContinuousOn (fun p : ℝ × (Unit → ℝ) => k p.1) U :=
    continuousOn_const.div hq.continuousOn (fun p hp => (show 0 < q p.1 from hp).ne')
  have hz : Continuous (fun p : ℝ × (Unit → ℝ) => p.2 ()) := (continuous_apply ()).comp continuous_snd
  have hpow : ContinuousOn (fun p : ℝ × (Unit → ℝ) => (q p.1) ^ (-δ / 2)) U :=
    hq.continuousOn.rpow_const (fun p hp => Or.inl (show 0 < q p.1 from hp).ne')
  have hexp : ContinuousOn (fun p : ℝ × (Unit → ℝ) => Real.exp (-k p.1 * p.2 ())) U :=
    Real.continuous_exp.comp_continuousOn (hk.neg.mul hz.continuousOn)
  have hTest : ContinuousOn (Function.uncurry (besselBackwardTest δ rate T)) U := by
    convert hpow.mul hexp using 1
    rfl
  have hTime : ContinuousOn (fun p : ℝ × (Unit → ℝ) =>
      -(2 * p.2 () * k p.1 ^ 2 - δ * k p.1) * Function.uncurry (besselBackwardTest δ rate T) p) U :=
    (((continuousOn_const (c := (2 : ℝ))).mul hz.continuousOn).mul (hk.pow 2)).sub
      ((continuousOn_const (c := δ)).mul hk) |>.neg.mul hTest
  refine {
    time := fun s z => -(2 * z () * k s ^ 2 - δ * k s) * besselBackwardTest δ rate T s z
    space := fun s z => (-k s * besselBackwardTest δ rate T s z) • e
    hessian := fun s z => (k s ^ 2 * besselBackwardTest δ rate T s z) • e.smulRight e
    continuous_value := hTest
    continuous_time := hTime
    continuous_space := (hk.neg.mul hTest).smul continuousOn_const
    continuous_hessian := ((hk.pow 2).mul hTest).smul continuousOn_const
    hasDerivAt_time := ?_
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · intro s z hs
    have h := (hasDerivAt_besselLaplace_time δ rate (T-s) (z ()) hs).comp s
      ((hasDerivAt_id s).const_sub T)
    convert h using 1
    · rfl
    · dsimp only [besselBackwardTest, q, k]
      ring
  · intro s z _
    have h := (hasDerivAt_besselLaplace_start δ rate (T-s) (z ())).hasFDerivAt.comp z e.hasFDerivAt
    convert h using 1
    · rfl
    · ext v
      change (-k s * besselBackwardTest δ rate T s z) * v () =
        v () * (-k s * besselBackwardTest δ rate T s z)
      ring
  · intro s z _
    have h := ((hasDerivAt_besselLaplace_start δ rate (T-s) (z ())).hasFDerivAt.comp z
      e.hasFDerivAt).const_mul (-k s)
    convert h.smul_const e using 1
    · rfl
    · ext v w
      change (k s ^ 2 * besselBackwardTest δ rate T s z) * (v () * w ()) =
        (-k s * (v () * (-k s * besselBackwardTest δ rate T s z))) * w ()
      ring

section Prefix

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}

set_option maxHeartbeats 1000000 in
/-- The backward test has zero generator on the physical compact prefix.
Its expected value at the horizon truncated by the exit is the initial value. -/
theorem besselLaplace_compact_prefix {δ l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE μ B hB F hBa hind
      (fun z => Real.sqrt (2 * (bessel δ).a z)) (bessel δ).b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ∀ s, ‖S.noise s ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u) (hl : 0 ≤ l)
    (t : ℝ≥0) {rate : ℝ} (hr : 0 ≤ rate) :
    let τ := fun ω => min t (scalarInteriorExit S.path l u T ω)
    Integrable (fun ω => besselLaplace δ rate (t - (τ ω : ℝ)) (S.path (τ ω) ω)) μ ∧
      (∫ ω, besselLaplace δ rate (t - (τ ω : ℝ)) (S.path (τ ω) ω) ∂μ) = besselLaplace δ rate t x := by
  dsimp only
  let τ := fun ω => min t (scalarInteriorExit S.path l u T ω)
  let J := besselBackwardJets δ rate t
  have htSub : scalarTimeSpaceCarrier l u t ⊆ besselBackwardDomain rate t := by
    rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
    change 0 < 1 + 2 * ((t : ℝ) - s) * rate
    have hst : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2
    positivity
  obtain ⟨E⟩ := J.exists_extension (isOpen_besselBackwardDomain rate t)
    (scalarTimeSpaceCarrier_compact l u t) htSub
  obtain ⟨C₁,C₂,h₁,h₂⟩ := E.bounded_partials
  have ha (z : ℝ) (hz : z ∈ Icc l u) : 0 ≤ (bessel δ).a z := by
    rw [bessel_a]
    exact mul_nonneg (by norm_num) (hl.trans hz.1)
  obtain ⟨M,hM,hMc,hM0,hRep⟩ := S.exit_c12_ito_representation C hC hT hlx hxu ha
    E.jets C₁ C₂ h₁ h₂
  have hGen (s : ℝ≥0) (hs : s ≤ t) (z : ℝ) (hz : z ∈ Icc l u) :
      scalarC12Generator E.jets (bessel δ).a (bessel δ).b s z = 0 := by
    have hx := E.subset_neighborhood (mem_scalarTimeSpaceCarrier l u z t s hs hz)
    have hspace := congrArg (fun L : (Unit → ℝ) →L[ℝ] ℝ => L (Pi.single () 1)) (E.eqOn_space hx)
    have hhess := congrArg (fun L : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
      L (Pi.single () 1) (Pi.single () 1)) (E.eqOn_hessian hx)
    have htime := E.eqOn_time hx
    dsimp only [Function.uncurry] at htime hspace hhess
    unfold scalarC12Generator
    rw [InterlacingDiffusions.Analysis.C12Jets.partial,
      InterlacingDiffusions.Analysis.C12Jets.secondPartial, htime, hspace, hhess,
      bessel_a, bessel_b]
    simp only [J, besselBackwardJets, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hStop : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simp only [τ, WithTop.coe_min]
    exact (isStoppingTime_const F t).min S.exit_isStoppingTime
  have hτ (ω : Ω) : τ ω ≤ T := (min_le_right _ _).trans
    (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)
  obtain ⟨hMi,_,hMean⟩ := continuous_martingale_bounded_stopping_mean F M hM hMc τ hStop T hτ
  have hMean0 : (∫ ω, M (τ ω) ω ∂μ) = 0 := by
    rw [hMean, integral_congr_ae hM0, integral_zero]
  have hInit : E.value 0 (fun _ => x) = besselLaplace δ rate t x := by
    have h := E.eqOn_value (E.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l u x t 0 bot_le ⟨hlx.le,hxu.le⟩))
    simpa [Function.uncurry, besselBackwardTest] using h
  have hEq : (fun ω => besselLaplace δ rate (t - (τ ω : ℝ)) (S.path (τ ω) ω)) =ᵐ[μ]
      (fun ω => M (τ ω) ω + besselLaplace δ rate t x) := by
    filter_upwards [hRep] with ω hω
    have hv := S.prefix_bounds hT hlx hxu ω (min_le_right t (scalarInteriorExit S.path l u T ω))
    have hValue := E.eqOn_value (E.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l u _ t (τ ω) (min_le_left _ _) hv))
    have hZero : (∫ r in Ioc 0 (τ ω : ℝ), scalarC12Generator E.jets (bessel δ).a
        (bessel δ).b r.toNNReal (S.path r.toNNReal ω)) = 0 := by
      calc
        _ = ∫ _ in Ioc 0 (τ ω : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr'
          have hrs : r.toNNReal ≤ τ ω := Real.toNNReal_le_iff_le_coe.mpr hr'.2
          exact hGen _ (hrs.trans (min_le_left _ _)) _
            (S.prefix_bounds hT hlx hxu ω (hrs.trans (min_le_right _ _)))
        _ = _ := integral_zero _ _
    have htEq := hω (τ ω) (min_le_right _ _)
    change E.value (τ ω) (fun _ => S.path (τ ω) ω) - E.value 0 (fun _ => x) = _ at htEq
    change E.value (τ ω) (fun _ => S.path (τ ω) ω) = _ at hValue
    rw [hValue, hInit, hZero, add_zero] at htEq
    exact sub_eq_iff_eq_add.mp htEq
  change Integrable (fun ω => besselLaplace δ rate (t - (τ ω : ℝ)) (S.path (τ ω) ω)) μ ∧ _
  refine ⟨(hMi.add (integrable_const _)).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_add hMi (integrable_const _), hMean0, integral_const]
  simp

set_option maxHeartbeats 1000000 in
/-- The genuine BESQ scalar path has this Laplace transform. The local
time-dependent identity is passed through the actual increasing exit clocks
under the uniform unit bound, using nonarrival. -/
theorem besselLaplace_nonarrivingFamily {δ x : ℝ}
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
    (S : ScalarInteriorFamily μ B hB F hBa hind (bessel δ).a (bessel δ).b E)
    (hLife : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) (hδ : 0 ≤ δ)
    (t : ℝ≥0) {rate : ℝ} (hr : 0 ≤ rate) :
    (∫ ω, Real.exp (-rate * S.path t ω) ∂μ) = besselLaplace δ rate t x := by
  let τ (n : ℕ) (ω : Ω) := min t (S.clock n ω)
  let v (n : ℕ) (ω : Ω) := besselLaplace δ rate (t - (τ n ω : ℝ)) (S.path (τ n ω) ω)
  have hl (n : ℕ) : 0 < E.lower n :=
    positiveHalfLine_mem_iff.mp (E.inside n ⟨le_rfl,(E.lower_initial n).le.trans (E.upper_initial n).le⟩)
  have hChart (n : ℕ) : Integrable (v n) μ ∧ (∫ ω, v n ω ∂μ) = besselLaplace δ rate t x := by
    have h := besselLaplace_compact_prefix (S.prefix_data n) (S.noise_cap n) (S.noise_bound n)
      (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n) (hl n).le t hr
    have he : v n =ᵐ[μ] (fun ω =>
        besselLaplace δ rate (t - (τ n ω : ℝ)) ((S.prefix_data n).path (τ n ω) ω)) := by
      filter_upwards [S.path_prefix] with ω hω
      dsimp only [v]
      rw [hω n (τ n ω) (min_le_right _ _)]
    exact ⟨h.1.congr he.symm,(integral_congr_ae he).trans h.2⟩
  have hBound (n : ℕ) : ∀ᵐ ω ∂μ, ‖v n ω‖ ≤ 1 := by
    filter_upwards [S.path_prefix] with ω hω
    have hPos : 0 < (S.prefix_data n).path (τ n ω) ω :=
      (hl n).trans_le ((S.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
        (E.lower_initial n) (E.upper_initial n) ω (min_le_right _ _)).1
    have hs : 0 ≤ (t : ℝ) - (τ n ω : ℝ) := sub_nonneg.mpr (by exact_mod_cast (min_le_left t (S.clock n ω)))
    dsimp only [v]
    rw [hω n (τ n ω) (min_le_right _ _)]
    exact norm_besselLaplace_le_one hδ hr hs hPos.le
  have hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => v n ω) atTop (𝓝 (Real.exp (-rate * S.path t ω))) := by
    filter_upwards [hLife,S.consistency_event] with ω hω hC
    have ht : (t : WithTop ℝ≥0) < S.lifetime ω := hω ▸ WithTop.coe_lt_top t
    obtain ⟨n,hn⟩ := (S.clock_lt_lifetime_coverage ω t).mp ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hτ : τ m ω = t := min_eq_left (hn.le.trans (hC n m hm).1)
    simp only [v,hτ,sub_self,besselLaplace_time_zero]
  have hD := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (hChart n).1.aestronglyMeasurable) (integrable_const _) hBound hLim
  exact tendsto_nhds_unique hD (tendsto_const_nhds.congr (fun n => (hChart n).2.symm))

/-- The transition measure of a canonical BESQ diffusion of dimension
`δ ≥ 2`, using the exact physical generator and its actual lifetime family. -/
theorem canonicalBessel_kernel_laplace {δ c : ℝ} (hδ : 2 ≤ δ)
    {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
    (H : LifetimeScalarKernelFamily (bessel δ).a (bessel δ).b E hB F hBa hind)
    (x : positiveHalfLine.carrier) (t : ℝ≥0) {rate : ℝ} (hr : 0 ≤ rate) :
    let R := scalarRegularOfPositive positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1
    IsProbabilityMeasure (H.kernel R (x,t)) ∧
      (∀ᵐ y ∂(H.kernel R (x,t)), 0 ≤ y) ∧
      (∫ y, Real.exp (-rate * y) ∂H.kernel R (x,t)) = besselLaplace δ rate t x.val := by
  intro R
  let S := H.interior x
  have hc : (1 : ℝ) ∈ positiveHalfLine.carrier := positiveHalfLine_mem_iff.mpr zero_lt_one
  have hLife := S.lifetime_eq_top_ae_of_both_fellerSigma_eq_top R hc one_pos hc
    ((lowerSigma_eq_paper positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1 hc).trans
      (bessel_fellerSigma_lower_eq_top δ hδ))
    ((upperSigma_eq_paper positiveHalfLine (bessel δ) (bessel_standing δ hδ 1).1 hc).trans
      (bessel_fellerSigma_upper_eq_top δ hδ))
  have hSurvives : ∀ᵐ ω ∂μ, ω ∈ {ω | (t : WithTop ℝ≥0) < S.lifetime ω} := by
    filter_upwards [hLife] with ω hω
    exact hω ▸ WithTop.coe_lt_top t
  have hEq : H.kernel R (x,t) = Measure.map (S.path t) μ := by
    change S.killedLaw t = _
    rw [ScalarInteriorFamily.killedLaw, Measure.restrict_eq_self_of_ae_mem hSurvives]
  have hm : Measurable (S.path t) := ((S.path_adapted t).mono (F.le t)).measurable
  rw [hEq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable measurableSet_Ici).2
    filter_upwards [hSurvives,S.path_mem_before_lifetime] with ω hω h
    exact (positiveHalfLine_mem_iff.mp (h t hω)).le
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact besselLaplace_nonarrivingFamily S hLife (by linarith) t hr

end Prefix

#print axioms besselLaplace_compact_prefix
#print axioms besselLaplace_nonarrivingFamily
#print axioms canonicalBessel_kernel_laplace
