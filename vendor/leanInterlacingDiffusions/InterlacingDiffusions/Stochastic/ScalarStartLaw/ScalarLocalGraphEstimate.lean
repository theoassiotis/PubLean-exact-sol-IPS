module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelEllipticTest
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Local graph-norm estimate via the original scale flux. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Interval Topology
open InterlacingDiffusions
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem norm_integral_subinterval_le {l r p q : ℝ}
    (hlr : l ≤ r) (hp : p ∈ Icc l r) (hq : q ∈ Icc l r)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc l r)) :
    ‖∫ x in p..q, g x‖ ≤ ∫ x in l..r, ‖g x‖ := by
  rw [intervalIntegral.integral_of_le hlr]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply setIntegral_mono_set
    ((hg.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (fun x => norm_nonneg (g x)))
  exact ae_of_all _ (fun x hx => by
    change x ∈ Ioc (min p q) (max p q) at hx
    exact ⟨(le_min hp.1 hq.1).trans_lt hx.1,hx.2.trans (max_le hp.2 hq.2)⟩)

private theorem exists_norm_le_average_outer {l r p q : ℝ}
    (hpq : p < q) (hlp : l ≤ p) (hqr : q ≤ r)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc l r)) :
    ∃ x ∈ Icc p q, ‖g x‖ ≤ (∫ y in l..r, ‖g y‖) / (q-p) := by
  have hOuter : Icc p q ⊆ Icc l r := Icc_subset_Icc hlp hqr
  obtain ⟨x,hx,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpq.le) (hg.norm.mono hOuter)
  refine ⟨x,hx,(le_div_iff₀ (sub_pos.mpr hpq)).mpr ?_⟩
  have hInt : IntervalIntegrable (fun y => ‖g y‖) volume p q :=
    (hg.norm.mono hOuter).intervalIntegrable_of_Icc hpq.le
  have hM := intervalIntegral.integral_mono_on hpq.le
    (intervalIntegrable_const (μ := volume) (c := ‖g x‖)) hInt
    (isMinOn_iff.mp hMin)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hM
  refine hM.trans ?_
  rw [intervalIntegral.integral_of_le hpq.le,
    intervalIntegral.integral_of_le (hlp.trans (hpq.le.trans hqr))]
  exact setIntegral_mono_set
    ((hg.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (fun _ => norm_nonneg _))
    (ae_of_all _ (fun _ hz => Ioc_subset_Ioc hlp hqr hz))

/-- Fix a compact interior interval and two separated subintervals of it.
The original scalar generator controls the suprema of the function and
its first derivative by local integrals, without derivatives of the drift. -/
theorem scalar_local_graph_estimate
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l p q r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → ∀ x ∈ Icc l r,
        ‖u x‖ + ‖deriv u x‖ ≤
          C * (∫ y in l..r, ‖u y‖) +
          D * (∫ y in l..r, ‖scalarSpeedDensity a b c k y * scalarDiffusionGenerator a b u y‖) := by
  let s := scalarScaleDensity a b c k
  have hlr : l < r := hlp.trans (hpq.trans hqr)
  have hSc : ContinuousOn s (Icc l r) := (R.scaleDensity_continuousOn hc k).mono hJ
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hSc
  let S := s z
  have hS : 0 < S := scalarScaleDensity_pos a b c hk z
  have hSL (x : ℝ) (hx : x ∈ Icc l r) : S ≤ s x := isMinOn_iff.mp hMin x hx
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hSc
  let M := max 0 E
  have hM : 0 ≤ M := le_max_left _ _
  have hSu (x : ℝ) (hx : x ∈ Icc l r) : ‖s x‖ ≤ M := (hE x hx).trans (le_max_right _ _)
  let A := ((1/(p-l)) + 1/(r-q))/(q-p)/S
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1/(p-l)+(r-l+1)*M*A,(r-l+1)*M,by positivity,by positivity,?_⟩
  intro u hu x hx
  let U := ∫ y in l..r, ‖u y‖
  let w (y : ℝ) := scalarSpeedDensity a b c k y * scalarDiffusionGenerator a b u y
  let W := ∫ y in l..r, ‖w y‖
  let F := scalarScaleFlux a b c k u
  have huc : ContinuousOn u (Icc l r) := hu.continuousOn.mono hJ
  have hu0 : 0 ≤ U := intervalIntegral.integral_nonneg hlr.le (fun _ _ => norm_nonneg _)
  have hw0 : 0 ≤ W := intervalIntegral.integral_nonneg hlr.le (fun _ _ => norm_nonneg _)
  have hU₁ (y : ℝ) (hy : y ∈ I) : ContDiffAt ℝ 1 (deriv u) y :=
    (hu.contDiffAt (R.isOpen.mem_nhds hy)).derivWithin (by norm_num)
  have hD₁ : ContinuousOn (deriv u) I := fun y hy =>
    (hU₁ y hy).continuousAt.continuousWithinAt
  have hD₂ : ContinuousOn (deriv (deriv u)) I := by
    intro y hy
    have h : ContDiffAt ℝ 0 (deriv (deriv u)) y := (hU₁ y hy).derivWithin (by norm_num)
    exact h.continuousAt.continuousWithinAt
  obtain ⟨v,hv,hvU⟩ := exists_norm_le_average_outer hlp le_rfl (hpq.le.trans hqr.le) huc
  obtain ⟨t,ht,htU⟩ := exists_norm_le_average_outer hqr (hlp.le.trans hpq.le) le_rfl huc
  have hvJ : v ∈ Icc l r := Icc_subset_Icc le_rfl (hpq.le.trans hqr.le) hv
  have htJ : t ∈ Icc l r := Icc_subset_Icc (hlp.le.trans hpq.le) le_rfl ht
  have hvt : v < t := hv.2.trans_lt (hpq.trans_le ht.1)
  have hD (y : ℝ) (hy : y ∈ I) : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (R.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  obtain ⟨j,hj,hjSlope⟩ := exists_deriv_eq_slope u hvt (huc.mono (Icc_subset_Icc hvJ.1 htJ.2))
    (fun y hy => (hD y (hJ (Icc_subset_Icc hvJ.1 htJ.2 (Ioo_subset_Icc_self hy)))).differentiableWithinAt)
  have hjJ : j ∈ Icc l r := Icc_subset_Icc hvJ.1 htJ.2 (Ioo_subset_Icc_self hj)
  have hDen : q-p ≤ t-v := sub_le_sub ht.1 hv.2
  have hh : 0 < q-p := sub_pos.mpr hpq
  have hjU : ‖deriv u j‖ ≤ (U/(p-l)+U/(r-q))/(q-p) := by
    rw [hjSlope, norm_div, Real.norm_of_nonneg (sub_nonneg.mpr hvt.le)]
    apply (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add htU hvU)) (sub_nonneg.mpr hvt.le)).trans
    have hn : 0 ≤ U/(r-q)+U/(p-l) := by positivity
    rw [add_comm (U/(p-l)) (U/(r-q))]
    exact div_le_div_of_nonneg_left hn hh hDen
  have hFj : ‖F j‖ ≤ A*U := by
    have hs : 0 < s j := hS.trans_le (hSL j hjJ)
    change ‖deriv u j / s j‖ ≤ A*U
    rw [norm_div,Real.norm_of_nonneg hs.le]
    calc
      _ ≤ ((U/(p-l)+U/(r-q))/(q-p)) / s j := div_le_div_of_nonneg_right hjU hs.le
      _ ≤ ((U/(p-l)+U/(r-q))/(q-p)) / S := by
        apply div_le_div_of_nonneg_left _ hS (hSL j hjJ)
        positivity
      _ = _ := by dsimp [A]; ring
  have hwc : ContinuousOn w (Icc l r) := by
    unfold w scalarDiffusionGenerator
    exact ((R.speedDensity_continuousOn hc hk).mul
      ((R.diffusion.continuousOn.mul hD₂).add (R.drift.mul hD₁))).mono hJ
  have hFx (y : ℝ) (hy : y ∈ Icc l r) : ‖F y‖ ≤ A*U + W := by
    have hDif : F y-F j = ∫ z in j..y, w z := by
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro z hz
        exact R.hasDerivAt_scaleFlux hu hc hk (hJ (uIcc_subset_Icc hjJ hy hz))
      · exact (hwc.mono (uIcc_subset_Icc hjJ hy)).intervalIntegrable
    have hBound : ‖F y-F j‖ ≤ W := by
      rw [hDif]
      exact norm_integral_subinterval_le hlr.le hjJ hy hwc
    calc
      ‖F y‖ = ‖(F y-F j)+F j‖ := by rw [sub_add_cancel]
      _ ≤ ‖F y-F j‖+‖F j‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hBound,hFj]
  have hDer (y : ℝ) (hy : y ∈ Icc l r) : ‖deriv u y‖ ≤ M*(A*U+W) := by
    have hss : s y ≠ 0 := (hS.trans_le (hSL y hy)).ne'
    have he : deriv u y = s y * F y := by
      change deriv u y = s y * (deriv u y/s y)
      rw [mul_comm,div_mul_cancel₀ _ hss]
    rw [he,norm_mul]
    exact mul_le_mul (hSu y hy) (hFx y hy) (norm_nonneg _) hM
  have hValue : ‖u x-u v‖ ≤ (r-l)*(M*(A*U+W)) := by
    have hh : u x-u v = ∫ y in v..x, deriv u y := by
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro y hy
        exact (hD y (hJ (uIcc_subset_Icc hvJ hx hy))).hasDerivAt
      · exact (hD₁.mono (fun y hy => hJ (uIcc_subset_Icc hvJ hx hy))).intervalIntegrable
    rw [hh]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := v) (b := x) (fun y hy => hDer y (uIcc_subset_Icc hvJ hx (uIoc_subset_uIcc hy)))
    apply hI.trans
    have hab : |x-v| ≤ r-l := abs_le.mpr ⟨by linarith [hx.1,hvJ.2],by linarith [hx.2,hvJ.1]⟩
    rw [mul_comm (r-l)]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have hUval : ‖u x‖ ≤ U/(p-l)+(r-l)*(M*(A*U+W)) := by
    calc
      ‖u x‖ = ‖(u x-u v)+u v‖ := by rw [sub_add_cancel]
      _ ≤ ‖u x-u v‖+‖u v‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hValue,hvU]
  change ‖u x‖ + ‖deriv u x‖ ≤ (1/(p-l)+(r-l+1)*M*A)*U + (r-l+1)*M*W
  calc
    _ ≤ U/(p-l)+(r-l)*(M*(A*U+W)) + M*(A*U+W) := add_le_add hUval (hDer x hx)
    _ = _ := by ring


private theorem speedIntegral_norm_eq_weighted_interval
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hlr : l ≤ r) (hJ : Icc l r ⊆ I) (u : ℝ → ℝ) :
    (∫ x in Ioc l r, ‖u x‖ ∂scalarSpeedMeasure a b I c k) =
      ∫ x in l..r, scalarSpeedDensity a b c k x * ‖u x‖ := by
  let f := (Ioc l r).indicator (fun x => ‖u x‖)
  have hF : Function.support f ⊆ Icc l r := by
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem (fun h => hn (Ioc_subset_Icc_self h)) _)
  rw [← integral_indicator measurableSet_Ioc]
  change (∫ x, f x ∂scalarSpeedMeasure a b I c k) = _
  rw [integral_scalarSpeedMeasure_eq_interval R hc hk (hJ ⟨le_rfl,hlr⟩) (hJ ⟨hlr,le_rfl⟩) hlr hF,
    intervalIntegral.integral_of_le hlr,intervalIntegral.integral_of_le hlr]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change scalarSpeedDensity a b c k x * f x = scalarSpeedDensity a b c k x * ‖u x‖
  rw [show f x = ‖u x‖ from indicator_of_mem hx _]

/-- The same compact estimate using the original speed measure. -/
theorem scalar_local_speed_graph_estimate
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l p q r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → ∀ x ∈ Icc l r,
        ‖u x‖ + ‖deriv u x‖ ≤
          C * (∫ y in Ioc l r, ‖u y‖ ∂ν) +
          D * (∫ y in Ioc l r, ‖scalarDiffusionGenerator a b u y‖ ∂ν) := by
  let ν := scalarSpeedMeasure a b I c k
  let m := scalarSpeedDensity a b c k
  have hlr : l < r := hlp.trans (hpq.trans hqr)
  have hm : ContinuousOn m (Icc l r) := (R.speedDensity_continuousOn hc hk).mono hJ
  obtain ⟨z,hz,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hm
  let M := m z
  have hM : 0 < M := R.speedDensity_pos hk (hJ hz)
  have hmL (y : ℝ) (hy : y ∈ Icc l r) : M ≤ m y := isMinOn_iff.mp hMin y hy
  obtain ⟨C,D,hC,hD,hGraph⟩ := scalar_local_graph_estimate R hc hk hlp hpq hqr hJ
  refine ⟨C/M,D,div_nonneg hC hM.le,hD,?_⟩
  intro u hu x hx
  let Lu := scalarDiffusionGenerator a b u
  have hBoundU : M * (∫ y in l..r, ‖u y‖) ≤ ∫ y in Ioc l r, ‖u y‖ ∂ν := by
    rw [speedIntegral_norm_eq_weighted_interval R hc hk hlr.le hJ u, ← intervalIntegral.integral_const_mul]
    have huc := (hu.continuousOn.mono hJ).norm
    exact intervalIntegral.integral_mono_on hlr.le
      ((huc.const_mul M).intervalIntegrable_of_Icc hlr.le)
      ((hm.mul huc).intervalIntegrable_of_Icc hlr.le)
      (fun y hy => mul_le_mul_of_nonneg_right (hmL y hy) (norm_nonneg _))
  have heqD : (∫ y in l..r, ‖m y * Lu y‖) = ∫ y in Ioc l r, ‖Lu y‖ ∂ν := by
    rw [speedIntegral_norm_eq_weighted_interval R hc hk hlr.le hJ Lu]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hlr.le] at hy
    change ‖m y * Lu y‖ = m y * ‖Lu y‖
    rw [norm_mul,Real.norm_of_nonneg (R.speedDensity_pos hk (hJ hy)).le]
  have hBoundU' : (∫ y in l..r, ‖u y‖) ≤ (∫ y in Ioc l r, ‖u y‖ ∂ν)/M :=
    (le_div_iff₀ hM).mpr (by simpa only [mul_comm M] using hBoundU)
  refine (hGraph u hu x hx).trans ?_
  change C*(∫ y in l..r, ‖u y‖) + D*(∫ y in l..r, ‖m y*Lu y‖) ≤ _
  rw [heqD]
  apply add_le_add ?_ le_rfl
  calc
    _ ≤ C*((∫ y in Ioc l r, ‖u y‖ ∂ν)/M) := mul_le_mul_of_nonneg_left hBoundU' hC
    _ = _ := by ring


private theorem local_norm_integral_le_eLpNorm {ν : Measure ℝ} {K : Set ℝ} (hK : ν K < ∞)
    {u : ℝ → ℝ} (hu : MemLp u 2 ν) :
    (∫ y in K, ‖u y‖ ∂ν) ≤ ((ν K)^((1 : ℝ)/2)).toReal * (eLpNorm u 2 ν).toReal := by
  let μ := ν.restrict K
  have hu' := hu.mono_measure (Measure.restrict_le_self (μ := ν) (s := K))
  have hComp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) hu'.aestronglyMeasurable
  have he : 1/(1 : ℝ≥0∞).toReal - 1/(2 : ℝ≥0∞).toReal = (1 : ℝ)/2 := by norm_num
  rw [he,Measure.restrict_apply_univ] at hComp
  have hPow : (ν K)^((1 : ℝ)/2) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.ne
  have hMono : eLpNorm u 2 μ ≤ eLpNorm u 2 ν :=
    eLpNorm_mono_measure u (Measure.restrict_le_self (μ := ν) (s := K))
  have hMain : eLpNorm u 1 μ ≤ eLpNorm u 2 ν * (ν K)^((1 : ℝ)/2) :=
    hComp.trans (by gcongr)
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hPow) hMain
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm hu'.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hu'.aestronglyMeasurable, mul_comm] at hR
  exact hR

/-- A pointwise interior C¹ estimate in terms of actual speed-L² graph
norms. It applies to each compactly contained interval under (R). -/
theorem scalar_local_speed_L2_graph_estimate
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l p q r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → MemLp u 2 ν →
        MemLp (scalarDiffusionGenerator a b u) 2 ν → ∀ x ∈ Icc l r,
        ‖u x‖ + ‖deriv u x‖ ≤ C*(eLpNorm u 2 ν).toReal +
          D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal := by
  let ν := scalarSpeedMeasure a b I c k
  let M := ((ν (Ioc l r))^((1 : ℝ)/2)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hf : ν (Ioc l r) < ∞ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt
      (scalarSpeedMeasure_lt_top_of_compact R hc hk isCompact_Icc hJ)
  obtain ⟨C,D,hC,hD,hEst⟩ := scalar_local_speed_graph_estimate R hc hk hlp hpq hqr hJ
  refine ⟨C*M,D*M,mul_nonneg hC hM,mul_nonneg hD hM,?_⟩
  intro u hu hU hG x hx
  refine (hEst u hu x hx).trans ?_
  calc
    _ ≤ C*(M*(eLpNorm u 2 ν).toReal) +
        D*(M*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal) :=
      add_le_add (mul_le_mul_of_nonneg_left (local_norm_integral_le_eLpNorm hf hU) hC)
        (mul_le_mul_of_nonneg_left (local_norm_integral_le_eLpNorm hf hG) hD)
    _ = _ := by ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
