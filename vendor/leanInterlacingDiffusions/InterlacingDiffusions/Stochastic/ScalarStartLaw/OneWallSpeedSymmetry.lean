module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedSymmetryExhaustion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactPhysicalWallOccupation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeRight
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedEstimates
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryLifetime
public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarOneWallMaximal

/-! Speed symmetry of the actual continued one-regular-wall reflecting law.
Compact mixed Poisson symmetry passes to the genuine maximal law through
its independently constructed compact chart kernels and strict killing. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction CompactlySupported Interval
open LaguerreGeneral.Internal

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

local notation "K" => F.realStartKernel hNull R D L hb hρ hnoise
local notation "Kstage" => F.uncappedChartKernel hNull R D L hb hρ hnoise

theorem uncappedChart_timeIntegral_speed_symmetry (n : ℕ) {c k rate : ℝ}
    (hc : c ∈ Icc (E.lower n) (E.upper n)) (hk : 0 < k) (hRate : 0 < rate)
    (f g : ℝ →ᵇ ℝ) (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I)
    (hfU : f (E.cutoff n) = 0) (hgU : g (E.cutoff n) = 0) :
    (∫ t, killedBilinear I (Kstage n) (fun x => scalarSpeedDensity a b c k x * f x) g t
         ∂scalarResolventTimeMeasure rate) =
      ∫ t, killedBilinear I (Kstage n) (fun x => scalarSpeedDensity a b c k x * g x) f t
         ∂scalarResolventTimeMeasure rate := by
  let l := E.lower n
  let u := E.upper n
  let J := if isLower then Ioc l u else Ico l u
  let m := scalarSpeedDensity a b c k
  let η := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure η := scalarResolventTimeMeasure_isFinite hRate
  let A := Classical.choice (E.exists_twoRegularExtension_of_bcPlus R D n)
  have hlu : l < u := E.lower_lt_upper n
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hcWide : c ∈ Ioo (l-1) (u+1) := ⟨hAl.trans_le hc.1,hc.2.trans_lt huC⟩
  have hJI : J ⊆ I := by cases isLower <;> exact E.inside n
  have hJm : MeasurableSet J := by
    cases isLower
    · exact measurableSet_Ico
    · exact measurableSet_Ioc
  have hJcc : J ⊆ Icc l u := by
    cases isLower
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
  have hJMeasure : volume.restrict J = volume.restrict (Ioc l u) := by
    cases isLower
    · exact restrict_Ico_eq_restrict_Ioc
    · rfl
  have hCutoff : (if isLower then u else l) = E.cutoff n := E.artificial_cutoff n
  let G (x : Icc l u) := (exists_compact_reflectedScaleFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) A.regular (mem_univ c) hAl hlu huC (subset_univ _) x.property).some
  have hOcc (w : ℝ → ℝ) (hw : IntegrableOn w I) (p : ℝ →ᵇ ℝ) (hp : p (if isLower then u else l) = 0) :
      (∫ t, killedBilinear I (Kstage n) w p t ∂η) =
        ∫ x in l..u, w x * compactMixedOccupationExpectation G isLower rate p x := by
    rw [killedBilinear_timeIntegral_swap (Kstage n)
      (F.uncappedChartKernel_mass_le_one hNull R D L hb hρ hnoise n) hw p η,
      intervalIntegral.integral_of_le hlu.le,← hJMeasure]
    calc
      _ = ∫ x in J, w x * ∫ t, (∫ y, p y ∂Kstage n (x,t.toNNReal)) ∂η := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero R.isOpen.measurableSet hJI
        intro x hx
        have hnot : x ∉ Icc l u := by
          intro hx'
          cases isLower
          · have hne : x ≠ u := by
              intro he
              change x = wall at he
              exact D.endpoint_outside (he ▸ hx.1)
            exact hx.2 ⟨hx'.1,lt_of_le_of_ne hx'.2 hne⟩
          · have hne : x ≠ l := by
              intro he
              change x = wall at he
              exact D.endpoint_outside (he ▸ hx.1)
            exact hx.2 ⟨lt_of_le_of_ne hx'.1 hne.symm,hx'.2⟩
        have hz (t : ℝ) : Kstage n (x,t.toNNReal) = 0 :=
          F.uncappedChartKernel_apply_of_notMem hNull R D L hb hρ hnoise n _ hnot
        simp_rw [hz,integral_zero_measure,integral_zero,mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := J) hJm] with x hx
        have hx' : x ∈ Icc l u := hJcc hx
        have hxK (t : ℝ) : Kstage n (x,t.toNNReal) =
            compactScalarOneWallKernel (F.charts n) ⟨x,hx'⟩ t.toNNReal :=
          F.uncappedChartKernel_apply_of_mem hNull R D L hb hρ hnoise n _ hx'
        simp_rw [hxK]
        rw [compactMixedOccupationExpectation,dite_eq_left hx']
        congr 1
        exact (F.charts n ⟨x,hx'⟩).killed_timeIntegral_eq_mixedOccupation R
          ((E.physical_wall n).symm ▸ D) ((E.physical_wall n).symm ▸ E.chart_subset n) hlu hx'
          L hb hρ hnoise (fun N _ hN => hNull N hN) A (G ⟨x,hx'⟩) p hp hRate
  have hSpeed (p q : ℝ →ᵇ ℝ) :
      (∫ x in l..u, m x * p x * compactMixedOccupationExpectation G isLower rate q x) =
        ∫ x in l..u, scalarSpeedDensity A.diffusion A.drift c k x * p x *
          compactMixedOccupationExpectation G isLower rate q x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlu.le] at hx
    simp only [m,A.fellerSpeedDensity_eq hc hx]
  have hfU' : f (if isLower then u else l) = 0 := hCutoff ▸ hfU
  have hgU' : g (if isLower then u else l) = 0 := hCutoff ▸ hgU
  rw [hOcc _ hf g hgU',hOcc _ hg f hfU',hSpeed f g,hSpeed g f]
  exact compactMixedOccupationExpectation_speed_symmetry_oriented G A.regular hcWide hAl hlu huC
    (subset_univ _) hk hRate isLower f g f.continuous.continuousOn g.continuous.continuousOn hfU' hgU'

theorem realStartKernel_timeIntegral_speed_symmetry {c k rate : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hRate : 0 < rate)
    (f g : ℝ →ᵇ ℝ) (hfC : HasCompactSupport f) (hgC : HasCompactSupport g)
    (hfI : tsupport f ⊆ I) (hgI : tsupport g ⊆ I)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) :
    (∫ t, killedBilinear I K (fun x => scalarSpeedDensity a b c k x * f x) g t
        ∂scalarResolventTimeMeasure rate) =
      ∫ t, killedBilinear I K (fun x => scalarSpeedDensity a b c k x * g x) f t
        ∂scalarResolventTimeMeasure rate := by
  let η := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure η := scalarResolventTimeMeasure_isFinite hRate
  have hTime (w : ℝ → ℝ) (hw : IntegrableOn w I) (p : ℝ →ᵇ ℝ) :
      Tendsto (fun n => ∫ t, killedBilinear I (Kstage n) w p t ∂η) atTop
        (𝓝 (∫ t, killedBilinear I K w p t ∂η)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (∫ x in I, ‖w x‖) * ‖p‖)
    · exact Eventually.of_forall fun n => (killedBilinear_measurable (Kstage n) hw p).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t =>
        killedBilinear_norm_le (Kstage n) (F.uncappedChartKernel_mass_le_one hNull R D L hb hρ hnoise n) hw p t
    · exact integrable_const _
    · exact Eventually.of_forall fun t => killedBilinear_tendsto Kstage K
        (F.uncappedChartKernel_mass_le_one hNull R D L hb hρ hnoise) hw p t
        (Eventually.of_forall fun x =>
          F.integral_uncappedChartKernel_tendsto hNull R D L hb hρ hnoise (x,t.toNNReal) p)
  have hC := E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hc
  have hF := E.eventually_cutoff_avoids_compact hfC (hfI.trans (subset_insert _ _))
  have hG := E.eventually_cutoff_avoids_compact hgC (hgI.trans (subset_insert _ _))
  have hEq : (fun n => ∫ t, killedBilinear I (Kstage n) (fun x => scalarSpeedDensity a b c k x * f x) g t ∂η)
      =ᶠ[atTop] (fun n => ∫ t, killedBilinear I (Kstage n) (fun x => scalarSpeedDensity a b c k x * g x) f t ∂η) := by
    filter_upwards [hC,hF,hG] with n hn hfn hgn
    exact F.uncappedChart_timeIntegral_speed_symmetry hNull R D L hb hρ hnoise n
      (Ioo_subset_Icc_self hn) hk hRate f g hf hg
      (notMem_support.mp (fun h => hfn (subset_tsupport _ h)))
      (notMem_support.mp (fun h => hgn (subset_tsupport _ h)))
  exact tendsto_nhds_unique ((hTime _ hf g).congr' hEq) (hTime _ hg f)

/-- Right continuity in real time follows from the actual strict-lifetime
observation on the nonnegative time domain. -/
theorem integral_realStartKernel_rightContinuous (x t : ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ y, g y ∂K (x,s.toNNReal)) (𝓝[>] t)
      (𝓝 (∫ y, g y ∂K (x,t.toNNReal))) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  let u (n : ℕ) := max t.toNNReal (s n).toNNReal
  have hU : Tendsto u atTop (𝓝 t.toNNReal) := by
    have hCont : ContinuousAt (fun z : ℝ => max t.toNNReal z.toNNReal) t :=
      (continuous_const.max continuous_real_toNNReal).continuousAt
    simpa only [u,Function.comp_def,max_self] using
      hCont.tendsto.comp (hs.mono_right nhdsWithin_le_nhds)
  apply (F.tendsto_integral_realStartKernel_of_upper R D L hb hρ hnoise hNull x g hU
    (fun _ => le_max_left _ _)).congr'
  filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
  have hh : t.toNNReal ≤ (s n).toNNReal := Real.toNNReal_mono hn.le
  simp only [u,Function.comp_def,max_eq_right hh]

/-- The source speed-weighted detailed balance identity for compact tests at
every time of the actual one-wall reflecting lifetime law. -/
theorem realStartKernel_speed_symmetry_compactTests {c k : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (f g : ℝ →ᵇ ℝ)
    (hfC : HasCompactSupport f) (hgC : HasCompactSupport g)
    (hfI : tsupport f ⊆ I) (hgI : tsupport g ⊆ I)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) (t : ℝ≥0) :
    (∫ x in I, scalarSpeedDensity a b c k x * f x * ∫ y, g y ∂K (x,t)) =
      ∫ x in I, scalarSpeedDensity a b c k x * g x * ∫ y, f y ∂K (x,t) := by
  by_cases ht : 0 < t
  · let p x := scalarSpeedDensity a b c k x * f x
    let q x := scalarSpeedDensity a b c k x * g x
    let M := max ((∫ x in I, ‖p x‖) * ‖g‖) ((∫ x in I, ‖q x‖) * ‖f‖)
    have hMass := F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise
    have he := LifetimeScalarKernelFamily.eq_of_signed_timeIntegral_moments
      (killedBilinear_measurable K hf g) (killedBilinear_measurable K hg f)
      (C := M)
      (fun s => (killedBilinear_norm_le K hMass hf g s).trans (le_max_left _ _))
      (fun s => (killedBilinear_norm_le K hMass hg f s).trans (le_max_right _ _))
      (fun _ => F.realStartKernel_timeIntegral_speed_symmetry hNull R D L hb hρ hnoise
        hc hk (by positivity) f g hfC hgC hfI hgI hf hg)
      (t := (t : ℝ)) (NNReal.coe_pos.mpr ht)
      (killedBilinear_rightContinuous K hMass hf g t
        (Eventually.of_forall fun x => F.integral_realStartKernel_rightContinuous hNull R D L hb hρ hnoise x t g))
      (killedBilinear_rightContinuous K hMass hg f t
        (Eventually.of_forall fun x => F.integral_realStartKernel_rightContinuous hNull R D L hb hρ hnoise x t f))
    simpa only [killedBilinear,Real.toNNReal_coe] using he
  · have hZero : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with x hx
    have hx' : x ∈ insert wall I := Or.inr hx
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,0) hx',
      F.law_zero,integral_dirac,integral_dirac]
    ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
