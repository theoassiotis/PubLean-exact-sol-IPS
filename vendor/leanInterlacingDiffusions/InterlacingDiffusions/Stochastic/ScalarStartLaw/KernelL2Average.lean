module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic

/-! A Jensen and Fubini estimate for taking time averages in the square
norm. The sampling measure is an actual probability measure in time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem probabilityAverage_memLp_two_and_sq_le
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (mTime : Measure T) [IsProbabilityMeasure mTime] (ν : Measure X) [SFinite ν]
    (u : T × X → ℝ) (hu : Measurable u) {C δ : ℝ} (hC : 0 ≤ C)
    (hU : ∀ q, ‖u q‖ ≤ C)
    (hL : ∀ᵐ s ∂mTime, Integrable (fun x => (u (s,x))^2) ν ∧
      (∫ x, (u (s,x))^2 ∂ν) ≤ δ^2) :
    MemLp (fun x => ∫ s, u (s,x) ∂mTime) 2 ν ∧
      (∫ x, (∫ s, u (s,x) ∂mTime)^2 ∂ν) ≤ δ^2 := by
  let q (z : T × X) := (u z)^2
  let A (x : X) := ∫ s, u (s,x) ∂mTime
  let B (x : X) := ∫ s, q (s,x) ∂mTime
  let D (s : T) := ∫ x, q (s,x) ∂ν
  have hq : Measurable q := hu.pow_const 2
  have hq₀ (z : T × X) : 0 ≤ q z := sq_nonneg _
  have hA : Measurable A := hu.stronglyMeasurable.integral_prod_left'.measurable
  have hD : Measurable D := hq.stronglyMeasurable.integral_prod_right'.measurable
  have hD₀ (s : T) : 0 ≤ D s := integral_nonneg (fun _ => hq₀ _)
  have hDi : Integrable D mTime := by
    refine (integrable_const (δ^2)).mono' hD.aestronglyMeasurable ?_
    filter_upwards [hL] with s hs
    rw [Real.norm_of_nonneg (hD₀ s)]
    exact hs.2
  have hProd : Integrable q (mTime.prod ν) := by
    apply (integrable_prod_iff hq.aestronglyMeasurable).mpr
    refine ⟨hL.mono (fun _ h => h.1),hDi.congr ?_⟩
    exact ae_of_all _ (fun _ => integral_congr_ae (ae_of_all _ (fun _ =>
      (Real.norm_of_nonneg (hq₀ _)).symm)))
  have hJensen (x : X) : (A x)^2 ≤ B x := by
    have hm : Measurable (fun s => u (s,x)) := hu.comp (measurable_id.prodMk measurable_const)
    have hm₁ : Integrable (fun s => u (s,x)) mTime :=
      (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ (fun _ => hU _))
    have hm₂ : Integrable (fun s => q (s,x)) mTime := by
      refine (integrable_const (C^2)).mono'
        (hq.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      exact ae_of_all _ (fun s => by
        rw [Real.norm_of_nonneg (hq₀ _)]
        exact (show (u (s,x))^2 ≤ C^2 by
          simpa only [Real.norm_eq_abs,sq_abs] using
            (sq_le_sq₀ (norm_nonneg _) hC).mpr (hU (s,x))))
    exact (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ (fun _ => mem_univ _))
        hm₁ hm₂
  have hBi : Integrable B ν := hProd.integral_prod_right
  have hAi : Integrable (fun x => (A x)^2) ν :=
    hBi.mono' (hA.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hJensen x)
  have hFub : (∫ x, B x ∂ν) = ∫ s, D s ∂mTime :=
    (integral_prod_symm _ hProd).symm.trans (integral_prod _ hProd)
  refine ⟨(memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hAi,?_⟩
  refine (integral_mono hAi hBi hJensen).trans ?_
  rw [hFub]
  exact (integral_mono_ae hDi (integrable_const _) (hL.mono (fun _ h => h.2))).trans_eq (by simp)


private theorem norm_sq_eLpNorm_real_eq {ν : Measure ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 ν) :
    (eLpNorm u 2 ν).toReal^2 = ∫ x, (u x)^2 ∂ν := by
  rw [← Lp.norm_toLp u hu,norm_sq_eq_re_inner (𝕜 := ℝ),L2.inner_def]
  change (∫ x, inner ℝ (hu.toLp u x) (hu.toLp u x) ∂ν) = _
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, pow_two]


/-- Local square estimates for a continuous comparison curve control the
normalized averages of a jointly measurable family. -/
theorem normalized_timeAverage_L2_limit
    {Y : Type*} [MetricSpace Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → ℝ → ℝ) (hAm : Measurable (uncurry A))
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ z : ℝ × ℝ, ‖A z.1 z.2‖ ≤ C)
    (Q : ℝ → Y) (hQ : Continuous Q) (t : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hEnergy : ∀ r, Integrable (fun x => (A r x-A t x)^2) ν ∧
      (∫ x, (A r x-A t x)^2 ∂ν) ≤ dist (Q r) (Q t)^2) :
    ∃ δ > (0 : ℝ), ∀ h > 0, h < δ →
      let V (x : ℝ) := (∫ r in Ioc t (t+h), A r x)/h - A t x
      MemLp V 2 ν ∧ (eLpNorm V 2 ν).toReal < ε := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp (hQ.continuousAt (x := t)) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun h hh hhδ => ?_⟩
  let V (z : ℝ × ℝ) := A z.1 z.2 - A t z.2
  let H : Set ℝ := Ioc t (t+h)
  let mTime := (ENNReal.ofReal h)⁻¹ • (volume.restrict H : Measure ℝ)
  have hH : MeasurableSet H := measurableSet_Ioc
  have hMass : (volume : Measure ℝ) H = ENNReal.ofReal h := by
    rw [Real.volume_Ioc,add_sub_cancel_left]
  let : IsProbabilityMeasure mTime := ⟨by
    rw [show mTime univ = (ENNReal.ofReal h)⁻¹ * (volume.restrict H univ) from rfl,
      Measure.restrict_apply_univ,hMass,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hh)
        ENNReal.ofReal_ne_top]⟩
  have hVm : Measurable V := hAm.sub (hAm.comp (measurable_const.prodMk measurable_snd))
  have hVb (z : ℝ × ℝ) : ‖V z‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by linarith only [hA z,hA (t,z.2)])
  have hNear' : ∀ᵐ r ∂mTime, Integrable (fun x => (V (r,x))^2) ν ∧
      (∫ x, (V (r,x))^2 ∂ν) ≤ (ε/2)^2 := by
    have hAC : mTime ≪ volume.restrict H := Measure.smul_absolutelyContinuous
    have hR : ∀ᵐ r ∂mTime, r ∈ H := (ae_restrict_mem hH).filter_mono hAC.ae_le
    filter_upwards [hR] with r hr
    obtain ⟨hInt,hSq⟩ := hEnergy r
    have hrDist : dist r t < δ := by
      change r ∈ Ioc t (t+h) at hr
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
      linarith only [hr.2,hhδ]
    have hrN : dist (Q r) (Q t) < ε/2 := hNear hrDist
    have hp := (sq_lt_sq₀ (dist_nonneg (x := Q r) (y := Q t)) (by positivity : 0 ≤ ε/2)).mpr hrN
    exact ⟨hInt,hSq.trans hp.le⟩
  obtain ⟨hA2,hAsq⟩ := probabilityAverage_memLp_two_and_sq_le mTime ν V hVm
    (show 0 ≤ 2*C by positivity) hVb hNear'
  have hForm (x : ℝ) : (∫ r, V (r,x) ∂mTime) = (∫ r in H, A r x)/h - A t x := by
    have hm : Measurable (fun r => A r x) := hAm.comp (measurable_id.prodMk measurable_const)
    have hInt : Integrable (fun r => A r x) mTime :=
      (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun r => hA (r,x))
    change (∫ r, A r x-A t x ∂mTime) = _
    rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul]
    congr 1
    change (∫ r, A r x ∂((ENNReal.ofReal h)⁻¹ • volume.restrict H)) = _
    rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hh.le,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hFun : (fun x => ∫ r, V (r,x) ∂mTime) = fun x => (∫ r in H, A r x)/h - A t x :=
    funext hForm
  rw [hFun] at hA2
  simp_rw [hForm] at hAsq
  refine ⟨hA2,?_⟩
  have hS : (eLpNorm (fun x => (∫ r in H, A r x)/h-A t x) 2 ν).toReal ≤ ε/2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [norm_sq_eLpNorm_real_eq hA2]; exact hAsq)
  exact hS.trans_lt (half_lt_self hε)

section ActualScalar

open InterlacingDiffusions
open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)


include hnull hc hk in
/-- The actual scalar test action agrees speed-almost everywhere with the
real representative of the checked complex operator. -/
theorem actualLifetimeL2Operator_real_test_ae
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) (g : ℝ → ℝ) (hg : Measurable g)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (g x : ℂ))
    (r : ℝ≥0) :
    (fun x => actualLifetimeL2Operator F R hnull hc hk r f x)
      =ᵐ[scalarSpeedMeasure a b I c k] fun x => ((∫ y, g y ∂F.realTimeKernel R r x : ℝ) : ℂ) := by
  let ν := scalarSpeedMeasure a b I c k
  have hK := actualLifetimeL2Operator_apply_ae F R hnull hc hk r f
  have h := ae_kernel_action_congr ν (F.realTimeKernel R r)
    (F.speedPairMeasure_swap R hnull hc hk r)
    (Lp.stronglyMeasurable f).measurable (Complex.continuous_ofReal.measurable.comp hg) hfg
  refine hK.trans (h.trans ?_)
  exact ae_of_all _ fun x => integral_complex_ofReal

include hnull hc hk in
/-- Normalized time averages converge to the actual scalar row in speed L²
for a bounded real representation of a speed-L² initial vector. -/
theorem actual_scalar_timeAverage_tendsto_L2
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (g x : ℂ))
    (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ h > 0, h < δ →
      let ν := scalarSpeedMeasure a b I c k
      let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
      let V (x : ℝ) := (∫ r in Ioc t (t+h), A r x)/h - A t x
      MemLp V 2 ν ∧ (eLpNorm V 2 ν).toReal < ε := by
  let ν := scalarSpeedMeasure a b I c k
  let Q (r : ℝ) := actualLifetimeL2Operator F R hnull hc hk r.toNNReal f
  let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  have hA (z : ℝ × ℝ) : ‖A z.1 z.2‖ ≤ C := by
    let ω := F.realTimeKernel R z.1.toNNReal z.2
    have hm : ω univ ≤ 1 := F.realStartKernel_mass_le_one R (z.2,z.1.toNNReal)
    exact norm_integral_subprobability_le ω hm hC hG
  have hAm : Measurable (uncurry A) := by
    have hm := (hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable
    exact hm.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  have hAe (r : ℝ) : (fun x => Q r x) =ᵐ[ν] fun x => (A r x : ℂ) :=
    actualLifetimeL2Operator_real_test_ae F R hnull hc hk f g hg hfg r.toNNReal
  have hCont : Continuous Q :=
    (actualLifetimeL2Operator_stronglyContinuous F R hnull hc hk f).comp continuous_real_toNNReal
  refine normalized_timeAverage_L2_limit ν A hAm C hC hA Q hCont t ε hε ?_
  intro r
  let u := Q r-Q t
  have hEq : (fun x => ‖u x‖^2) =ᵐ[ν] fun x => (A r x-A t x)^2 := by
    filter_upwards [Lp.coeFn_sub (Q r) (Q t),hAe r,hAe t] with x hz hrx htx
    rw [hz]
    change ‖Q r x-Q t x‖^2 = _
    rw [hrx,htx,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hu : Integrable (fun x => (A r x-A t x)^2) ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).congr hEq
  refine ⟨hu,?_⟩
  rw [← integral_congr_ae hEq,← norm_sq_Lp_two_eq,dist_eq_norm]

end ActualScalar
end InterlacingDiffusions.Stochastic.ScalarStartLaw
