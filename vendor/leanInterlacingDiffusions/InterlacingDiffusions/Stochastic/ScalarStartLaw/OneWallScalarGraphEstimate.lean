module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarLocalGraphEstimate
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointScale
public import InterlacingDiffusions.Analysis.ScalarOneWallExhaustion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
import Mathlib.Tactic

/-! Speed-L² graph estimates uniform through a single regular wall. A fixed
interior anchor estimate is propagated with the original scale-flux identity.
No boundary condition, wall value, or Neumann trace is assumed for the test
function. The source application is Proposition 5.6 of arXiv:1607.07182v3. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Interval Topology ENNReal NNReal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem oneWall_norm_integral_le_eLpNorm {ν : Measure ℝ} {K : Set ℝ} (hK : ν K < ∞)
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

private theorem oneWall_speedIntegral_norm_eq_weighted_interval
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
  rw [integral_scalarSpeedMeasure_eq_interval R hc hk (hJ ⟨le_rfl,hlr⟩)
    (hJ ⟨hlr,le_rfl⟩) hlr hF,intervalIntegral.integral_of_le hlr,intervalIntegral.integral_of_le hlr]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change scalarSpeedDensity a b c k x * f x = scalarSpeedDensity a b c k x * ‖u x‖
  rw [show f x = ‖u x‖ from indicator_of_mem hx _]

private theorem oneWall_scaleFlux_increment_le_L2
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hMass : scalarSpeedMeasure a b I c k (Icc l r) < ∞)
    (u : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u I)
    (hG : MemLp (scalarDiffusionGenerator a b u) 2 (scalarSpeedMeasure a b I c k))
    {x : ℝ} (hx : x ∈ I) (hcJ : c ∈ Icc l r) (hxJ : x ∈ Icc l r) :
    ‖scalarScaleFlux a b c k u x - scalarScaleFlux a b c k u c‖ ≤
      ((scalarSpeedMeasure a b I c k (Icc l r))^((1 : ℝ)/2)).toReal *
        (eLpNorm (scalarDiffusionGenerator a b u) 2 (scalarSpeedMeasure a b I c k)).toReal := by
  let ν := scalarSpeedMeasure a b I c k
  let Lu := scalarDiffusionGenerator a b u
  let w := fun y => scalarSpeedDensity a b c k y * Lu y
  have hSeg : Icc (min c x) (max c x) ⊆ I := R.ordConnected.uIcc_subset hc hx
  have hSegJ : Ioc (min c x) (max c x) ⊆ Icc l r :=
    Ioc_subset_Icc_self.trans (uIcc_subset_Icc hcJ hxJ)
  have hFin : ν (Ioc (min c x) (max c x)) < ∞ := (measure_mono hSegJ).trans_lt hMass
  have hDiff (y : ℝ) (hy : y ∈ I) : ContDiffAt ℝ 1 (deriv u) y :=
    (hu.contDiffAt (R.isOpen.mem_nhds hy)).derivWithin (by norm_num)
  have hd₁ : ContinuousOn (deriv u) I := fun y hy => (hDiff y hy).continuousAt.continuousWithinAt
  have hd₂ : ContinuousOn (deriv (deriv u)) I := by
    intro y hy
    have h : ContDiffAt ℝ 0 (deriv (deriv u)) y := (hDiff y hy).derivWithin (by norm_num)
    exact h.continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Icc (min c x) (max c x)) := by
    unfold w Lu scalarDiffusionGenerator
    exact ((R.speedDensity_continuousOn hc hk).mul
      ((R.diffusion.continuousOn.mul hd₂).add (R.drift.mul hd₁))).mono hSeg
  have hFTC : scalarScaleFlux a b c k u x - scalarScaleFlux a b c k u c =
      ∫ y in c..x, w y := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y hy
      exact R.hasDerivAt_scaleFlux hu hc hk (hSeg hy)
    · exact hwc.intervalIntegrable
  have heq : (∫ y in Ioc (min c x) (max c x), ‖w y‖) =
      ∫ y in Ioc (min c x) (max c x), ‖Lu y‖ ∂ν := by
    rw [oneWall_speedIntegral_norm_eq_weighted_interval R hc hk (min_le_max) hSeg Lu,
      intervalIntegral.integral_of_le (min_le_max)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    change ‖scalarSpeedDensity a b c k y * Lu y‖ = scalarSpeedDensity a b c k y * ‖Lu y‖
    rw [norm_mul,Real.norm_of_nonneg (R.speedDensity_pos hk (hSeg (Ioc_subset_Icc_self hy))).le]
  have hPow : ((ν (Ioc (min c x) (max c x)))^((1 : ℝ)/2)).toReal ≤
      ((ν (Icc l r))^((1 : ℝ)/2)).toReal := by
    apply ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMass.ne)
    gcongr

  rw [hFTC]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (heq.le.trans ((oneWall_norm_integral_le_eLpNorm hFin hG).trans
      (mul_le_mul_of_nonneg_right hPow ENNReal.toReal_nonneg)))

/-- A fixed interior graph estimate propagates uniformly to any finite-speed
compact chart with bounded scale density, including a physical endpoint.
The conclusion is only on the interior portion, so no wall value is assumed. -/
theorem oneWall_scalar_speed_L2_graph_estimate_of_bounds
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k) (hcJ : c ∈ Icc l r)
    (M : ℝ) (hM : 0 ≤ M)
    (hScale : ∀ x ∈ Icc l r, ‖scalarScaleDensity a b c k x‖ ≤ M)
    (hMass : scalarSpeedMeasure a b I c k (Icc l r) < ∞) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → MemLp u 2 ν →
        MemLp (scalarDiffusionGenerator a b u) 2 ν → ∀ x ∈ I ∩ Icc l r,
        ‖u x‖ + ‖deriv u x‖ ≤ C*(eLpNorm u 2 ν).toReal +
          D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal := by
  obtain ⟨l₀,r₀,hlc,hcr,hJ₀⟩ := scalar_open_interval_margin R.isOpen hc
  let p := (2*l₀+r₀)/3
  let q := (l₀+2*r₀)/3
  have hlp : l₀ < p := by dsimp [p]; linarith
  have hpq : p < q := by dsimp [p,q]; linarith
  have hqr : q < r₀ := by dsimp [q]; linarith
  obtain ⟨C₀,D₀,hC₀,hD₀,hAnchor⟩ := scalar_local_speed_L2_graph_estimate R hc hk hlp hpq hqr hJ₀
  let ν := scalarSpeedMeasure a b I c k
  let H := ((ν (Icc l r))^((1 : ℝ)/2)).toReal
  let K := (scalarScaleDensity a b c k c)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (scalarScaleDensity_pos a b c hk c).le
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hLen : 0 ≤ r-l+1 := by linarith [hcJ.1,hcJ.2]
  refine ⟨C₀+(r-l+1)*M*K*C₀,D₀+(r-l+1)*M*(K*D₀+H),by positivity,by positivity,?_⟩
  intro u hu hU hG x hx
  let U := (eLpNorm u 2 ν).toReal
  let V := (eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal
  let A := C₀*U+D₀*V
  have hA : 0 ≤ A := by dsimp [A,U,V]; positivity
  have hAt : ‖u c‖ + ‖deriv u c‖ ≤ A := hAnchor u hu hU hG c ⟨hlc.le,hcr.le⟩
  have hFu : ‖scalarScaleFlux a b c k u c‖ ≤ K*A := by
    change ‖deriv u c / scalarScaleDensity a b c k c‖ ≤ K*A
    rw [norm_div,Real.norm_of_nonneg (scalarScaleDensity_pos a b c hk c).le,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (u c)]) hK
  have hDer (y : ℝ) (hy : y ∈ I ∩ Icc l r) : ‖deriv u y‖ ≤ M*(K*A+H*V) := by
    have hInc := oneWall_scaleFlux_increment_le_L2 R hc hk hMass u hu hG hy.1 hcJ hy.2
    have hFlux : ‖scalarScaleFlux a b c k u y‖ ≤ K*A+H*V := by
      calc
        _ = ‖(scalarScaleFlux a b c k u y - scalarScaleFlux a b c k u c) +
            scalarScaleFlux a b c k u c‖ := by rw [sub_add_cancel]
        _ ≤ ‖scalarScaleFlux a b c k u y - scalarScaleFlux a b c k u c‖ +
            ‖scalarScaleFlux a b c k u c‖ := norm_add_le _ _
        _ ≤ _ := by dsimp only [H,V,ν] at *; linarith only [hInc,hFu]
    have he : deriv u y = scalarScaleDensity a b c k y * scalarScaleFlux a b c k u y := by
      unfold scalarScaleFlux
      rw [mul_comm,div_mul_cancel₀ _ (scalarScaleDensity_pos a b c hk y).ne']
    rw [he,norm_mul]
    exact mul_le_mul (hScale y hy.2) hFlux (norm_nonneg _) hM
  have huc : ContinuousOn u (Icc (min c x) (max c x)) :=
    hu.continuousOn.mono (R.ordConnected.uIcc_subset hc hx.1)
  have hSeg : uIcc c x ⊆ I ∩ Icc l r := fun y hy =>
    ⟨R.ordConnected.uIcc_subset hc hx.1 hy,uIcc_subset_Icc hcJ hx.2 hy⟩
  have hVal : ‖u x-u c‖ ≤ (r-l)*(M*(K*A+H*V)) := by
    have hd (y : ℝ) (hy : y ∈ uIcc c x) : DifferentiableAt ℝ u y :=
      (hu.contDiffAt (R.isOpen.mem_nhds (hSeg hy).1)).differentiableAt (by norm_num)
    have hbnd := (convex_uIcc c x).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => hd y hy) (fun y hy => hDer y (hSeg hy)) (left_mem_uIcc) (right_mem_uIcc)
    have hDist : ‖x-c‖ ≤ r-l := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.2.1,hcJ.2],by linarith [hx.2.2,hcJ.1]⟩
    exact hbnd.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hDist (show 0 ≤ M*(K*A+H*V) by positivity))
  have huval : ‖u x‖ ≤ A+(r-l)*(M*(K*A+H*V)) := by
    calc
      _ = ‖(u x-u c)+u c‖ := by rw [sub_add_cancel]
      _ ≤ ‖u x-u c‖+‖u c‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_nonneg (deriv u c)]
  calc
    _ ≤ A+(r-l)*(M*(K*A+H*V))+M*(K*A+H*V) := add_le_add huval (hDer x hx)
    _ = _ := by dsimp only [A,U,V]; ring


/-- BC+ gives finite actual speed mass on a closed compact segment meeting
one selected regular endpoint. The indicator speed measure still assigns
zero mass to the physical endpoint outside I. -/
theorem oneWall_scalarSpeedMeasure_lt_top
    {a b : ℝ → ℝ} {I : Set ℝ} {e c k l r : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l r \ {e} ⊆ I) (hlr : l ≤ r) (hcJ : c ∈ Icc l r) (hk : 0 < k) :
    scalarSpeedMeasure a b I c k (Icc l r) < ∞ := by
  have hm := (D.continuousOn_scale_speed_compact R hdom hlr hcJ hk).2.1
  have hi := hm.integrableOn_compact (μ := volume) isCompact_Icc
  rw [scalarSpeedMeasure,withDensity_apply _ measurableSet_Icc]
  refine lt_of_le_of_lt ?_ hi.hasFiniteIntegral
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (scalarSpeedWeight a b I c k x) ≤ ‖scalarSpeedDensity a b c k x‖ₑ
  rw [Real.enorm_eq_ofReal_abs]
  by_cases hx : x ∈ I
  · rw [scalarSpeedWeight,indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · rw [scalarSpeedWeight,indicator_of_notMem hx,ENNReal.ofReal_zero]
    exact bot_le

/-- The speed-L² graph estimate on a fixed compact interval meeting a
regular physical endpoint. Constants are uniform as x approaches that wall;
no test-function boundary condition or wall value is a premise. -/
theorem oneWall_scalar_speed_L2_graph_estimate
    {a b : ℝ → ℝ} {I : Set ℝ} {e c k l r : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l r \ {e} ⊆ I) (hlr : l ≤ r)
    (hc : c ∈ I) (hcJ : c ∈ Icc l r) (hk : 0 < k) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → MemLp u 2 ν →
        MemLp (scalarDiffusionGenerator a b u) 2 ν → ∀ x ∈ I ∩ Icc l r,
        ‖u x‖ + ‖deriv u x‖ ≤ C*(eLpNorm u 2 ν).toReal +
          D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal := by
  have hs := (D.continuousOn_scale_speed_compact R hdom hlr hcJ hk).1
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  exact oneWall_scalar_speed_L2_graph_estimate_of_bounds R hc hk hcJ (max 0 M)
    (le_max_left _ _) (fun x hx => (hM x hx).trans (le_max_right _ _))
    (oneWall_scalarSpeedMeasure_lt_top R D hdom hlr hcJ hk)

/-- Every compact stage of an actual one-wall exhaustion has a locally
uniform graph estimate. The proof enlarges the chart once to include c, so
no restriction on the position of the speed-measure anchor is added. -/
theorem oneWall_exhaustion_speed_L2_graph_estimate
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (n : ℕ) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → MemLp u 2 ν →
        MemLp (scalarDiffusionGenerator a b u) 2 ν → ∀ x ∈ I ∩ Icc (W.lower n) (W.upper n),
        ‖u x‖ + ‖deriv u x‖ ≤ C*(eLpNorm u 2 ν).toReal +
          D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal := by
  obtain ⟨n₀,hn₀⟩ := W.covers c hc
  let N := max n n₀
  have hcSide := W.strict_side_of_mem R.ordConnected D.endpoint_outside hc
  have hcWide : c ∈ Icc (W.lower N) (W.upper N) := by
    have hOrder := W.ordered n₀ N (le_max_right _ _)
    cases isLower
    · exact ⟨hOrder.trans hn₀.le,hcSide.le⟩
    · exact ⟨hcSide.le,hn₀.le.trans hOrder⟩
  obtain ⟨C,D₀,hC,hD,hEst⟩ := oneWall_scalar_speed_L2_graph_estimate R D (W.chart_subset N)
    (W.lower_lt_upper N).le hc hcWide hk
  refine ⟨C,D₀,hC,hD,fun u hu hU hG x hx => ?_⟩
  exact hEst u hu hU hG x ⟨hx.1,W.chart_mono (le_max_left _ _) hx.2⟩

/-- The same constants bound spatial increments uniformly on the interior
portion of a chart meeting the regular wall. This is the Lipschitz estimate
needed for one-wall L² evaluation and continuous Riesz rows. -/
theorem oneWall_exhaustion_speed_L2_graph_value_increment
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hc : c ∈ I) (hk : 0 < k) (n : ℕ) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u I → MemLp u 2 ν →
        MemLp (scalarDiffusionGenerator a b u) 2 ν →
        (∀ x ∈ I ∩ Icc (W.lower n) (W.upper n),
          ‖u x‖ + ‖deriv u x‖ ≤ C*(eLpNorm u 2 ν).toReal +
            D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal) ∧
        ∀ x ∈ I ∩ Icc (W.lower n) (W.upper n),
          ∀ z ∈ I ∩ Icc (W.lower n) (W.upper n),
          ‖u x-u z‖ ≤ (C*(eLpNorm u 2 ν).toReal +
            D*(eLpNorm (scalarDiffusionGenerator a b u) 2 ν).toReal) * ‖x-z‖ := by
  obtain ⟨C,D₀,hC,hD,hEst⟩ := oneWall_exhaustion_speed_L2_graph_estimate W R D hc hk n
  refine ⟨C,D₀,hC,hD,fun u hu hU hG => ⟨hEst u hu hU hG,?_⟩⟩
  have hDiff (x : ℝ) (hx : x ∈ I ∩ Icc (W.lower n) (W.upper n)) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (R.isOpen.mem_nhds hx.1)).differentiableAt (by norm_num)
  have hDer (x : ℝ) (hx : x ∈ I ∩ Icc (W.lower n) (W.upper n)) :
      ‖deriv u x‖ ≤ C*(eLpNorm u 2 (scalarSpeedMeasure a b I c k)).toReal +
        D₀*(eLpNorm (scalarDiffusionGenerator a b u) 2 (scalarSpeedMeasure a b I c k)).toReal := by
    exact (le_add_of_nonneg_left (norm_nonneg (u x))).trans (hEst u hu hU hG x hx)
  intro x hx z hz
  exact (R.ordConnected.convex.inter (convex_Icc _ _)).norm_image_sub_le_of_norm_deriv_le
    hDiff hDer hz hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw
