module

public import InterlacingDiffusions.Analysis.TwoRegularNeumannGraphPrimitives
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Closed-interval spatial regularity from convergence in the original
speed graph. The continuous value readout is identified by an almost-everywhere
subsequence, while the explicit scale primitive controls spatial increments. -/

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped Interval Topology ENNReal NNReal

namespace InterlacingDiffusions.Analysis

open Stochastic.ScalarStartLaw Stochastic.ScalarTwoRegularSiegmundFamily

variable {a b : ℝ → ℝ} {l r : ℝ} (E : ScalarTwoRegularExtension a b l r)
variable (hlr : l < r)

local notation "c" => (l+r)/2
local notation "J" => Icc l r
local notation "I" => Ioo l r
local notation "s" => scalarScaleDensity E.diffusion E.drift c 1
local notation "speedD" => scalarSpeedDensity E.diffusion E.drift c 1
local notation "ν" => scalarSpeedMeasure a b I c 1

include E hlr

private theorem twoRegular_ae_volume_restrict {p : ℝ → Prop} (hp : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂volume.restrict I, p x := by
  rw [twoRegular_speed_measure_eq_restrict_withDensity hlr E] at hp
  have hm : Continuous speedD := continuousOn_univ.mp
    (E.regular.speedDensity_continuousOn (mem_univ c) (by norm_num))
  have h := (ae_withDensity_iff hm.measurable.ennreal_ofReal).mp hp
  filter_upwards [h] with x hx
  exact hx (ENNReal.ofReal_pos.mpr (E.regular.speedDensity_pos (by norm_num) (mem_univ x))).ne'

private theorem twoRegular_ae_mem : ∀ᵐ x ∂ν, x ∈ I := by
  rw [twoRegular_speed_measure_eq_restrict_withDensity hlr E]
  exact (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- The extended speed primitive on the physical interval integrates against
the original speed measure, which has zero mass at either wall. -/
theorem twoRegular_speedIntegral_eq_setIntegral (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ J) :
    scalarSpeedIntegral E.diffusion E.drift c 1 l g x =
      ∫ z in Ioc l x, g z ∂ν := by
  unfold scalarSpeedIntegral
  have hm : Measurable (fun z => ENNReal.ofReal (speedD z)) :=
    (continuousOn_univ.mp (E.regular.speedDensity_continuousOn (mem_univ c)
      (show (0 : ℝ) < 1 by norm_num))).measurable.ennreal_ofReal
  rw [intervalIntegral.integral_of_le hx.1, twoRegular_speed_measure_eq_restrict_withDensity hlr E,
    restrict_Ioo_eq_restrict_Icc, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr ((Ioc_subset_Icc_self).trans (Icc_subset_Icc le_rfl hx.2)),
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change speedD z * g z = (ENNReal.ofReal (speedD z)).toReal • g z
    rw [ENNReal.toReal_ofReal (E.regular.speedDensity_pos (by norm_num) (mem_univ z)).le,
      smul_eq_mul]

/-- Closed-interval continuous readouts are square integrable for the
original speed, regardless of values assigned off the physical interval. -/
theorem twoRegular_memLp_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g J) : MemLp g 2 ν := by
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlr E
  let g₀ (z : ℝ) : ℝ := g (projIcc l r hlr.le z)
  have hg₀ : Continuous g₀ := (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_projIcc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hMem : MemLp g₀ ∞ ν := memLp_top_of_bound hg₀.aestronglyMeasurable M
    (Eventually.of_forall fun z => hM _ (projIcc l r hlr.le z).property)
  have hTwo : MemLp g₀ 2 ν := hMem.mono_exponent le_top
  refine MemLp.ae_eq ?_ hTwo
  filter_upwards [twoRegular_ae_mem E hlr] with z hz
  dsimp only [g₀]
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]

private theorem twoRegular_limit_spatialJet_bound {v w : ℝ → ℝ}
    (hv : Integrable v ν) (hw : Integrable w ν) {x : ℝ} (hx : x ∈ J) :
    ‖twoRegularSpatialJet E v x - twoRegularSpatialJet E w x‖ ≤
      ‖s x‖ * ∫ z, ‖v z - w z‖ ∂ν := by
  rw [twoRegularSpatialJet, twoRegularSpatialJet, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [twoRegular_speedIntegral_eq_setIntegral E hlr v hx,
    twoRegular_speedIntegral_eq_setIntegral E hlr w hx,
    ← integral_sub hv.integrableOn hw.integrableOn]
  exact norm_integral_le_integral_norm _ |>.trans
    (setIntegral_le_integral (hv.sub hw).norm (Eventually.of_forall fun _ => norm_nonneg _))

omit hlr in
private theorem twoRegular_continuousOn_generator {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ioo (l-1) (r+1))) :
    ContinuousOn (scalarDiffusionGenerator a b v) J := by
  have ha : ContinuousOn a J := (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
    (fun _ hx => (E.diffusion_eq hx).symm)
  have hb : ContinuousOn b J := (E.regular.drift.mono (subset_univ _)).congr
    (fun _ hx => (E.drift_eq hx).symm)
  have hD (x : ℝ) (hx : x ∈ J) : ContDiffAt ℝ 1 (deriv v) x :=
    (hv.contDiffAt (Ioo_mem_nhds ((sub_lt_self l zero_lt_one).trans_le hx.1)
      (hx.2.trans_lt (lt_add_one r)))).derivWithin (by norm_num)
  unfold scalarDiffusionGenerator
  exact (ha.mul (fun x hx => ((hD x hx).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)).add
    (hb.mul fun x hx => (hD x hx).continuousAt.continuousWithinAt)

/-- A continuous physical profile can be recovered from convergence in
measure of the values and convergence in speed L¹ of the generators. Its
first derivative is the reflecting scale primitive. -/
theorem twoRegular_neumann_graph_closure_of_convergence
    {ι : Type*} {F : Filter ι} [NeBot F] [F.IsCountablyGenerated]
    (v : ι → ℝ → ℝ) {u w : ℝ → ℝ} (hu : ContinuousOn u J) (hw : ContinuousOn w J)
    (hv : ∀ i, ContDiffOn ℝ 2 (v i) (Ioo (l-1) (r+1)) ∧ deriv (v i) l = 0 ∧ deriv (v i) r = 0)
    (hU : TendstoInMeasure ν v F u)
    (hW : Tendsto (fun i => ∫ z, ‖scalarDiffusionGenerator a b (v i) z - w z‖ ∂ν) F (𝓝 0)) :
    let ux := twoRegularSpatialJet E w
    ux l = 0 ∧ ux r = 0 ∧ ContinuousOn ux J ∧
      ∀ x ∈ J, HasDerivWithinAt u (ux x) J x ∧
        HasDerivWithinAt ux ((w x - b x * ux x) / a x) J x := by
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlr E
  let ux := twoRegularSpatialJet E w
  let W (i : ι) := scalarDiffusionGenerator a b (v i)
  let err (i : ι) := ∫ z, ‖W i z - w z‖ ∂ν
  have hwI := (twoRegular_memLp_of_continuousOn E hlr hw).integrable (by norm_num)
  have hWI (i : ι) := (twoRegular_memLp_of_continuousOn E hlr
    (twoRegular_continuousOn_generator E (hv i).1)).integrable (by norm_num)
  have hScale : Continuous s := continuousOn_univ.mp
    (E.regular.scaleDensity_continuousOn (mem_univ c) 1)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hScale.continuousOn
  have hBound (i : ι) (x : ℝ) (hx : x ∈ J) :
      ‖deriv (v i) x - ux x‖ ≤ M * err i := by
    rw [deriv_eq_twoRegularSpatialJet E (hv i).1 (hv i).2.1 hx]
    exact (twoRegular_limit_spatialJet_bound E hlr (hWI i) hwI hx).trans
      (mul_le_mul_of_nonneg_right (hM x hx) (integral_nonneg fun _ => norm_nonneg _))
  have hUX := continuousOn_twoRegularSpatialJet E hlr.le hw
  have hRight : ux r = 0 := by
    have hlim : Tendsto (fun i => M * err i) F (𝓝 0) := by
      simpa only [mul_zero] using hW.const_mul M
    have hconst : ‖ux r‖ ≤ 0 := ge_of_tendsto hlim <| Eventually.of_forall fun i => by
      simpa only [(hv i).2.2, zero_sub, norm_neg] using hBound i r ⟨hlr.le,le_rfl⟩
    exact norm_eq_zero.mp (le_antisymm hconst (norm_nonneg _))
  have hInc (z x : ℝ) (hz : z ∈ J) (hx : x ∈ J) :
      Tendsto (fun i => v i x - v i z) F (𝓝 (∫ y in z..x, ux y)) := by
    let δ := M * |x-z|
    have hlim : Tendsto (fun i => δ * err i) F (𝓝 0) := by
      simpa only [mul_zero] using hW.const_mul δ
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
    have hSeg : uIcc z x ⊆ J := uIcc_subset_Icc hz hx
    have hAt (y : ℝ) (hy : y ∈ J) : ContDiffAt ℝ 2 (v i) y :=
      (hv i).1.contDiffAt (Ioo_mem_nhds ((sub_lt_self l zero_lt_one).trans_le hy.1)
        (hy.2.trans_lt (lt_add_one r)))
    have hVc : ContinuousOn (deriv (v i)) (uIcc z x) := fun y hy =>
      ((hAt y (hSeg hy)).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => ((hAt y (hSeg hy)).differentiableAt (by norm_num)).hasDerivAt)
      hVc.intervalIntegrable
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := z) (b := x) (fun y hy => hBound i y (hSeg (uIoc_subset_uIcc hy)))
    rw [← hI, ← intervalIntegral.integral_sub hVc.intervalIntegrable
      (hUX.mono hSeg).intervalIntegrable]
    exact hb.trans_eq (by dsimp [δ]; ring)
  obtain ⟨ns,hns,hae⟩ := hU.exists_seq_tendsto_ae'
  have haeV := twoRegular_ae_volume_restrict E hlr hae
  have hν₀ : volume.restrict I ≠ 0 := by
    intro h
    have := congrArg (fun η : Measure ℝ => η univ) h
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at this
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)).ne' (by simpa using this)
  let : NeBot (ae (volume.restrict I)) := ae_neBot.mpr hν₀
  obtain ⟨z,hz,hzlim⟩ := (show ∀ᵐ z ∂volume.restrict I, z ∈ I ∧
      Tendsto (fun i => v (ns i) z) atTop (𝓝 (u z)) from (ae_restrict_mem measurableSet_Ioo).and haeV).exists
  let R (x : ℝ) := u z + ∫ y in z..x, ux y
  have hEqAE : u =ᵐ[volume.restrict I] R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, haeV] with x hx hlim
    have hEq := tendsto_nhds_unique (hlim.sub hzlim)
      ((hInc z x (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hx)).comp hns)
    dsimp only [R]
    linarith only [hEq]
  let ux₀ (x : ℝ) := ux (projIcc l r hlr.le x)
  have h₀ : Continuous ux₀ := (continuousOn_iff_continuous_domRestrict.mp hUX).comp continuous_projIcc
  let R₀ (x : ℝ) := u z + ∫ y in z..x, ux₀ y
  have hR₀D (x : ℝ) : HasDerivAt R₀ (ux₀ x) x := by
    exact (intervalIntegral.integral_hasDerivAt_right (h₀.intervalIntegrable z x)
      h₀.stronglyMeasurable.stronglyMeasurableAtFilter h₀.continuousAt).const_add (u z)
  have hR₀C : Continuous R₀ := continuous_iff_continuousAt.mpr fun x => (hR₀D x).continuousAt
  have hEqR : EqOn R R₀ J := by
    intro x hx
    apply congrArg (u z + ·)
    apply intervalIntegral.integral_congr
    intro y hy
    exact (congrArg (fun q : J => ux q)
      (projIcc_of_mem _ (uIcc_subset_Icc (Ioo_subset_Icc_self hz) hx hy))).symm
  have hEqAE₀ : u =ᵐ[volume.restrict I] R₀ :=
    hEqAE.trans ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hEqR (Ioo_subset_Icc_self hx))
  have hEq₀ : EqOn u R₀ I :=
    Measure.eqOn_open_of_ae_eq hEqAE₀ isOpen_Ioo (hu.mono Ioo_subset_Icc_self) hR₀C.continuousOn
  have hEq : EqOn u R₀ J :=
    hEq₀.of_subset_closure hu hR₀C.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo hlr.ne])
  refine ⟨twoRegularSpatialJet_lower E w, hRight, hUX, fun x hx => ⟨?_,
    twoRegularSpatialJet_hasDerivWithinAt E hlr.le hw hx⟩⟩
  have hd := (hR₀D x).hasDerivWithinAt.congr (fun y hy => hEq hy) (hEq hx)
  simpa only [ux₀, projIcc_of_mem _ hx] using hd

private theorem twoRegular_integral_norm_le_of_eLpNorm {g : ℝ → ℝ}
    (hg : MemLp g 2 ν) :
    (∫ z, ‖g z‖ ∂ν) ≤ (ν univ ^ ((1 : ℝ)/2)).toReal * (eLpNorm g 2 ν).toReal := by
  let : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlr E
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hg.aestronglyMeasurable
  have he : 1/(1 : ℝ≥0∞).toReal - 1/(2 : ℝ≥0∞).toReal = (1 : ℝ)/2 := by norm_num
  rw [he] at h
  have hp : ν univ ^ ((1 : ℝ)/2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hp) h
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable, mul_comm] at h'
  exact h'

/-- Convergence in the original speed L² graph gives the genuine first
and second spatial derivatives through both reflecting endpoints. -/
theorem twoRegular_neumann_graph_closure
    {ι : Type*} {F : Filter ι} [NeBot F] [F.IsCountablyGenerated]
    (v : ι → ℝ → ℝ) {u w : ℝ → ℝ} (hu : ContinuousOn u J) (hw : ContinuousOn w J)
    (hv : ∀ i, ContDiffOn ℝ 2 (v i) (Ioo (l-1) (r+1)) ∧ deriv (v i) l = 0 ∧ deriv (v i) r = 0)
    (hU : Tendsto (fun i => (eLpNorm (fun x => v i x - u x) 2 ν).toReal) F (𝓝 0))
    (hW : Tendsto (fun i =>
      (eLpNorm (fun x => scalarDiffusionGenerator a b (v i) x - w x) 2 ν).toReal) F (𝓝 0)) :
    let ux := twoRegularSpatialJet E w
    ux l = 0 ∧ ux r = 0 ∧ ContinuousOn ux J ∧
      ∀ x ∈ J, HasDerivWithinAt u (ux x) J x ∧
        HasDerivWithinAt ux ((w x - b x * ux x) / a x) J x := by
  have hSub : J ⊆ Ioo (l-1) (r+1) := fun _ hx => ⟨
    (sub_lt_self l zero_lt_one).trans_le hx.1, hx.2.trans_lt (lt_add_one r)⟩
  have hMv (i : ι) : MemLp (fun x => v i x - u x) 2 ν :=
    twoRegular_memLp_of_continuousOn E hlr (((hv i).1.continuousOn.mono hSub).sub hu)
  have hMw (i : ι) : MemLp (fun x => scalarDiffusionGenerator a b (v i) x - w x) 2 ν :=
    twoRegular_memLp_of_continuousOn E hlr ((twoRegular_continuousOn_generator E (hv i).1).sub hw)
  have hU' := (ENNReal.tendsto_toReal_zero_iff (fun i => (hMv i).eLpNorm_ne_top)).mp hU
  have hW' : Tendsto (fun i => ∫ z, ‖scalarDiffusionGenerator a b (v i) z - w z‖ ∂ν) F (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => twoRegular_integral_norm_le_of_eLpNorm E hlr (hMw i)) ?_
    simpa only [mul_zero] using hW.const_mul (ν univ ^ ((1 : ℝ)/2)).toReal
  exact twoRegular_neumann_graph_closure_of_convergence E hlr v hu hw hv
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hU') hW'

end InterlacingDiffusions.Analysis
