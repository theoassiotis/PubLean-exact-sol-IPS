module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFLipschitz
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeSemigroup
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Strong restart at small deterministic times identifies the actual
wall-start CDF with the Lipschitz extension of its interior CDF. This uses
no continued density premise at the reflecting wall. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (X : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

set_option quotPrecheck false
local notation "State" => (insert wall I : Set ℝ)
local notation "K" => X.realStartKernel hNull R D L hb hρ hNoise

include hNull R D L hb hρ hNoise in
private theorem law_real_add_eq_integral_surviving_start
    (x : State) (s t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    (X.law x (s+t)).real A =
      ∫ ω in {ω | (s : WithTop ℝ≥0) < (X.actual x).lifetime ω},
        (K ((X.actual x).path s ω,t)).real A ∂P := by
  let Dₛ := {ω | (s : WithTop ℝ≥0) < (X.actual x).lifetime ω}
  let v (y : ℝ) := K (y,t) A
  have hv : Measurable v := ((K).measurable_coe hA).comp (measurable_id.prodMk measurable_const)
  have hp : Measurable ((X.actual x).path s) :=
    (((X.actual x).path_adapted s).mono (ℱ.le s)).measurable
  have hK : Measurable (fun y => K (y,t)) := (K).measurable.comp (measurable_id.prodMk measurable_const)
  have hFin (ω : Ω) : v ((X.actual x).path s ω) < ⊤ :=
    ((measure_mono (subset_univ A)).trans (X.realStartKernel_mass_le_one hNull R D L hb hρ hNoise _)).trans_lt
      ENNReal.one_lt_top
  rw [measureReal_def,X.law_add hNull R D L hb hρ hNoise x s t,
    Measure.bind_apply hA hK.aemeasurable]
  change (∫⁻ y, v y ∂Measure.map ((X.actual x).path s) (P.restrict Dₛ)).toReal = _
  rw [lintegral_map hv hp]
  exact (integral_toReal (hv.comp hp).aemeasurable (Eventually.of_forall hFin)).symm

include R D in
private theorem wall_path_small_positive_times_interior
    (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n, 0 < s n) :
    let x : State := ⟨wall,mem_insert wall I⟩
    let F := X.actual x
    ∀ᵐ ω ∂P, Tendsto (fun n => F.path (s n) ω) atTop (𝓝 wall) ∧
      ∀ᶠ n in atTop, (s n : WithTop ℝ≥0) < F.lifetime ω ∧ F.path (s n) ω ∈ I := by
  let x : State := ⟨wall,mem_insert wall I⟩
  let F := X.actual x
  have hNe (n : ℕ) : ∀ᵐ ω ∂P,
      (s n : WithTop ℝ≥0) < F.lifetime ω → F.path (s n) ω ≠ wall := by
    have h := X.law_singleton_eq_zero R D x (hs₀ n) wall
    rw [X.law_apply x (s n) (measurableSet_singleton wall)] at h
    apply ae_iff.mpr
    have hBad : {ω | ¬ ((s n : WithTop ℝ≥0) < F.lifetime ω → F.path (s n) ω ≠ wall)} =
        {ω | F.path (s n) ω ∈ ({wall} : Set ℝ) ∧ (s n : WithTop ℝ≥0) < F.lifetime ω} := by
      ext ω
      simp only [mem_ofPred_eq,mem_singleton_iff,not_imp,not_not,and_comm]
    rw [hBad]
    exact h
  filter_upwards [F.path_push_continuousAt_before_lifetime,F.path_mem_before_lifetime,
    ae_all_iff.mpr hNe] with ω hCont hMem hN
  have hL : ((0 : ℝ≥0) : WithTop ℝ≥0) < F.lifetime ω := by simpa only [WithTop.coe_zero] using F.lifetime_pos ω
  have hIni : F.path 0 ω = wall := F.path_initial ω
  have h := ((hCont 0 hL).1.tendsto.comp hs)
  rw [hIni] at h
  refine ⟨h,?_⟩
  have hs' : Tendsto (fun n => (s n : WithTop ℝ≥0)) atTop (𝓝 (0 : WithTop ℝ≥0)) := by
    simpa only [Function.comp_def,WithTop.coe_zero] using WithTop.continuous_coe.continuousAt.tendsto.comp hs
  have hAlive : Iio (F.lifetime ω) ∈ 𝓝 (0 : WithTop ℝ≥0) :=
    Iio_mem_nhds (by simpa only [WithTop.coe_zero] using hL)
  filter_upwards [hs'.eventually hAlive] with n hn
  exact ⟨hn,(mem_insert_iff.mp (hMem (s n) hn)).resolve_left (hN n hn)⟩

include G R D hNull hc hk L hb hρ hNoise in
/-- The full continued primal CDF is continuous from the interior at its
actual reflecting start. No continued density at the wall is assumed. -/
theorem absorbedRealCDF_continuousWithinAt_start_regularWall
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) :
    ContinuousWithinAt (fun x => X.absorbedRealCDF t x y.val) I wall := by
  let x : State := ⟨wall,mem_insert wall I⟩
  let F := X.actual x
  let S := regularWallCDFSide isLower wall y.val
  let q (t : ℝ≥0) (z : ℝ) :=
    if isLower then X.absorbedRealCDF t z y.val else 1-X.absorbedRealCDF t z y.val
  have hS : MeasurableSet S := measurableSet_regularWallCDFSide isLower wall y.val
  have hRow (r : ℝ≥0) (z : ℝ) (hz : z ∈ State) : q r z = (X.law ⟨z,hz⟩ r).real S := by
    have hh := X.absorbedRealCDF_eq_regularWall_side_law R D ⟨z,hz⟩ r y
    cases isLower
    · simp only [Bool.false_eq_true,ite_false] at hh
      change 1-X.absorbedRealCDF r z y.val = _
      linarith only [hh]
    · exact hh
  obtain ⟨r,hr,hLoc⟩ := X.exists_absorbedRealCDF_lipschitz_near_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ y hEnd t
  let V := I ∩ Metric.ball wall r
  have hLip : LipschitzOnWith 1 (q t) V := by
    have hh := hLoc t ht le_rfl
    cases isLower
    · apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro u hu v hv
      have h := lipschitzOnWith_iff_dist_le_mul.mp hh v hv u hu
      rw [dist_comm v u] at h
      change dist (1-X.absorbedRealCDF t u y.val) (1-X.absorbedRealCDF t v y.val) ≤ _
      simp only [Real.dist_eq] at h ⊢
      rw [show 1-X.absorbedRealCDF t u y.val-(1-X.absorbedRealCDF t v y.val) =
        X.absorbedRealCDF t v y.val-X.absorbedRealCDF t u y.val by ring]
      exact h
    · exact hh
  obtain ⟨g,hg,hEq⟩ := hLip.extend_real
  let s (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs₀ (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  let Rₙ (n : ℕ) := {ω | (s n : WithTop ℝ≥0) < F.lifetime ω}
  let H (n : ℕ) (ω : Ω) :=
    (Rₙ n).indicator (fun ω => (K (F.path (s n) ω,t)).real S) ω
  have hR (n : ℕ) : MeasurableSet (Rₙ n) :=
    measurableSet_lt measurable_const F.lifetime_isStoppingTime.measurable'
  have hm (n : ℕ) : Measurable (fun ω => (K (F.path (s n) ω,t)).real S) :=
    ENNReal.measurable_toReal.comp (((K).measurable_coe hS).comp
      (((F.path_adapted (s n)).mono (ℱ.le (s n))).measurable.prodMk measurable_const))
  have hHmeas (n : ℕ) : AEStronglyMeasurable (H n) P :=
    ((hm n).indicator (hR n)).stronglyMeasurable.aestronglyMeasurable
  have hHbound (n : ℕ) : ∀ᵐ ω ∂P, ‖H n ω‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun ω => ?_
    change ‖(Rₙ n).indicator (fun z => (K (F.path (s n) z,t)).real S) ω‖ ≤ (1 : ℝ)
    by_cases hω : ω ∈ Rₙ n
    · rw [Set.indicator_of_mem hω,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ S)).trans (X.realStartKernel_mass_le_one hNull R D L hb hρ hNoise _))).trans_eq
        ENNReal.toReal_one
    · rw [Set.indicator_of_notMem hω,norm_zero]
      exact zero_le_one
  have hHeq (n : ℕ) : ∫ ω, H n ω ∂P = q (s n+t) wall := by
    rw [hRow _ _ x.property]
    rw [law_real_add_eq_integral_surviving_start X R D hNull L hb hρ hNoise x (s n) t hS]
    exact integral_indicator (hR n)
  have hPoint : ∀ᵐ ω ∂P, Tendsto (fun n => H n ω) atTop (𝓝 (g wall)) := by
    filter_upwards [X.wall_path_small_positive_times_interior R D s hs hs₀] with ω hω
    have hPath : Tendsto (fun n => F.path (s n) ω) atTop (𝓝 wall) := hω.1
    apply (hg.continuous.continuousAt.tendsto.comp hPath).congr'
    filter_upwards [hω.2,hPath.eventually (Metric.ball_mem_nhds wall hr)] with n hn hball
    let z := F.path (s n) ω
    have hz : z ∈ State := mem_insert_of_mem wall hn.2
    have hV : z ∈ V := ⟨hn.2,hball⟩
    have hAlive : ω ∈ Rₙ n := hn.1
    change g z = (Rₙ n).indicator (fun ω => (K (F.path (s n) ω,t)).real S) ω
    rw [Set.indicator_of_mem hAlive]
    rw [X.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (z,t) hz]
    exact ((hRow t z hz).symm.trans (hEq hV)).symm
  have hI := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    hHmeas (integrable_const _) hHbound hPoint
  have hIq : Tendsto (fun n => q (s n+t) wall) atTop (𝓝 (g wall)) := by
    simpa only [hHeq,integral_const,probReal_univ,one_smul] using hI
  have hTime : Tendsto (fun n => q (s n+t) wall) atTop (𝓝 (q t wall)) := by
    have hN : Tendsto (fun n => (s n+t,y.val)) atTop (𝓝 (t,y.val)) := by
      simpa only [zero_add] using (hs.add_const t).prodMk_nhds tendsto_const_nhds
    have hT := (X.absorbedRealCDF_continuousAt_time_terminal R D x ht y).tendsto.comp hN
    cases isLower
    · exact hT.const_sub 1
    · exact hT
  have hWall : g wall = q t wall := tendsto_nhds_unique hIq hTime
  have hCont : ContinuousWithinAt (q t) I wall := by
    change Tendsto (q t) (𝓝[I] wall) (𝓝 (q t wall))
    rw [← hWall]
    apply Tendsto.congr' _ (hg.continuous.continuousAt.continuousWithinAt : ContinuousWithinAt g I wall)
    have hBall : Metric.ball wall r ∈ 𝓝[I] wall :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds wall hr)
    filter_upwards [self_mem_nhdsWithin (s := I) (a := wall),hBall] with z hz hball
    exact (hEq ⟨hz,hball⟩).symm
  cases isLower
  · have hOne : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ)) I wall := continuous_const.continuousWithinAt
    have h := hOne.sub hCont
    convert h using 1
    funext u
    simp only [q,Bool.false_eq_true,ite_false,Pi.sub_apply,sub_sub_cancel]
  · exact hCont

include G R D hNull hc hk L hb hρ hNoise in
/-- The actual full CDF satisfies the reflecting start Neumann
condition independently of construction of a continued primal density. -/
theorem absorbedRealCDF_start_hasDerivWithinAt_zero_at_regularWall
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) :
    HasDerivWithinAt (fun x => X.absorbedRealCDF t x y.val) 0 (insert wall I) wall :=
  X.absorbedRealCDF_start_hasDerivWithinAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ y hEnd ht
    (X.absorbedRealCDF_continuousWithinAt_start_regularWall G R D hNull hc hk L hb hρ hNoise q₀ y hEnd ht)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
