module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The strict initial diagonal approximate identity for products of actual
subprobability rows. A missing mass is treated explicitly, so no boundary
state or conservativity is required. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace InterlacingDiffusions

private theorem abs_integral_sub_value_le_of_near
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ.real univ ≤ 1) {f : X → ℝ} (hf : Measurable f)
    {z : X} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hb : ∀ y, |f y| ≤ C)
    {A : Set X} (hAm : MeasurableSet A) (hA : ∀ y ∈ A, |f y-f z| ≤ ε) :
    |(∫ y, f y ∂μ)-f z| ≤ ε+3*C*(1-μ.real A) := by
  let g := fun y => f y-f z
  let h := Aᶜ.indicator (fun _ : X => 2*C)
  have hfI : Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => Real.norm_eq_abs _ ▸ hb y)
  have hI : Integrable h μ := (integrable_const (2*C)).indicator hAm.compl
  have hdom (y : X) : ‖g y‖ ≤ ε+h y := by
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ A
    · simpa only [g,h,indicator_of_notMem (notMem_compl_iff.mpr hy),add_zero] using hA y hy
    · rw [show h y = 2*C from indicator_of_mem hy _]
      exact (abs_sub _ _).trans (by linarith only [hb y,hb z,hε])
  have hNorm := norm_integral_le_of_norm_le ((integrable_const ε).add hI) (ae_of_all _ hdom)
  have hRight :
      (∫ y, ε+h y ∂μ) = μ.real univ*ε+μ.real Aᶜ*(2*C) := by
    rw [integral_add (integrable_const _) hI,integral_const,integral_indicator_const _ hAm.compl,
      smul_eq_mul,smul_eq_mul]
  change ‖∫ y, g y ∂μ‖ ≤ ∫ y, ε+h y ∂μ at hNorm
  rw [hRight,Real.norm_eq_abs] at hNorm
  have hMass : μ.real A ≤ μ.real univ := measureReal_mono (subset_univ _)
  have hComp : μ.real Aᶜ ≤ 1-μ.real A := by
    rw [measureReal_compl hAm]
    exact sub_le_sub_right hμ _
  have hMass' : μ.real A ≤ 1 := hMass.trans hμ
  have hEq : (∫ y, f y ∂μ)-f z = (∫ y, g y ∂μ)+(μ.real univ-1)*f z := by
    rw [show (∫ y, g y ∂μ) = (∫ y, f y ∂μ)-μ.real univ*f z by
      rw [integral_sub hfI (integrable_const _),integral_const,smul_eq_mul]]
    ring
  rw [hEq]
  calc
    _ ≤ |∫ y, g y ∂μ|+|(μ.real univ-1)*f z| := abs_add_le _ _
    _ ≤ (μ.real univ*ε+μ.real Aᶜ*(2*C))+(1-μ.real univ)*C := by
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hμ),neg_sub]
      exact add_le_add hNorm (mul_le_mul_of_nonneg_left (hb z) (sub_nonneg.mpr hμ))
    _ ≤ (1*ε+(1-μ.real A)*(2*C))+(1-μ.real A)*C := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hμ hε)
        (mul_le_mul_of_nonneg_right hComp (by positivity)))
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hMass 1) hC)
    _ = ε+3*C*(1-μ.real A) := by ring

/-- A scalar subprobability concentrating at a point converges on every
bounded Borel test continuous at that point. -/
theorem tendsto_integral_of_scalar_ball_mass
    {T : Type*} {L : Filter T} (μ : T → Measure ℝ) (z : ℝ)
    (hμ : ∀ t, μ t univ ≤ 1)
    (hCon : ∀ δ > (0 : ℝ), Tendsto (fun t => (μ t).real (Metric.ball z δ)) L (𝓝 1))
    (f : ℝ → ℝ) (hf : Measurable f) (hfz : ContinuousAt f z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) :
    Tendsto (fun t => ∫ y, f y ∂μ t) L (𝓝 (f z)) := by
  let _ (t : T) : IsFiniteMeasure (μ t) := ⟨(hμ t).trans_lt ENNReal.one_lt_top⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hBall⟩ := Metric.continuousAt_iff.mp hfz (ε/3) (by positivity)
  have hErr : Tendsto (fun t => 3*C*(1-(μ t).real (Metric.ball z δ))) L (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hCon δ hδ)).const_mul (3*C)
  filter_upwards [hErr.eventually (Iio_mem_nhds (show 0 < ε/3 by positivity))] with t ht
  have hMass : (μ t).real univ ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hμ t)
  have hTest := abs_integral_sub_value_le_of_near (μ t) hMass hf hC
    (show 0 ≤ ε/3 by positivity) hb measurableSet_ball
    (fun y hy => by simpa only [Real.dist_eq] using (hBall (Metric.mem_ball.mp hy)).le)
  rw [Real.dist_eq]
  exact hTest.trans_lt (by linarith only [ht,hε])

/-- Concentration of each coordinate subprobability near its initial point
implies convergence of the product test for every bounded Borel test
continuous at that point. -/
theorem tendsto_integral_pi_of_coordinate_ball_mass
    {T : Type*} {L : Filter T} {n : ℕ}
    (μ : T → Fin n → Measure ℝ) (z : Fin n → ℝ)
    (hμ : ∀ t i, μ t i univ ≤ 1)
    (hCon : ∀ i (δ : ℝ), 0 < δ →
      Tendsto (fun t => (μ t i).real (Metric.ball (z i) δ)) L (𝓝 1))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hfz : ContinuousAt f z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) :
    Tendsto (fun t => ∫ y, f y ∂Measure.pi (μ t)) L (𝓝 (f z)) := by
  let _ (t : T) (i : Fin n) : IsFiniteMeasure (μ t i) :=
    ⟨(hμ t i).trans_lt ENNReal.one_lt_top⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hBall⟩ := Metric.continuousAt_iff.mp hfz (ε/3) (by positivity)
  let A := Metric.ball z δ
  have hAm : MeasurableSet A := measurableSet_ball
  have hNear (y : Fin n → ℝ) (hy : y ∈ A) : |f y-f z| ≤ ε/3 :=
    (by simpa only [Real.dist_eq] using (hBall (Metric.mem_ball.mp hy)).le)
  have hProd (t : T) : (Measure.pi (μ t)).real A = ∏ i, (μ t i).real (Metric.ball (z i) δ) := by
    rw [measureReal_def,Measure.pi_ball _ _ hδ,ENNReal.toReal_prod]
    rfl
  have hA1 : Tendsto (fun t => (Measure.pi (μ t)).real A) L (𝓝 1) := by
    have h := tendsto_finsetProd Finset.univ (fun i _ => hCon i δ hδ)
    simp only [Finset.prod_const_one] at h
    exact h.congr' (Eventually.of_forall fun t => (hProd t).symm)
  have hErr : Tendsto (fun t => 3*C*(1-(Measure.pi (μ t)).real A)) L (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hA1
    simpa only [sub_self,mul_zero] using h.const_mul (3*C)
  have hNear' : ∀ᶠ t in L, 3*C*(1-(Measure.pi (μ t)).real A) < ε/3 :=
    hErr.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hNear'] with t ht
  have hMass : Measure.pi (μ t) univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one (fun i _ => hμ t i)
  have hMass' : (Measure.pi (μ t)).real univ ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hMass
  have hTest := abs_integral_sub_value_le_of_near (Measure.pi (μ t)) hMass' hf hC
    (show (0 : ℝ) ≤ ε/3 by positivity) hb hAm hNear
  rw [Real.dist_eq]
  exact hTest.trans_lt (by linarith only [ht,hε])

/-- The diagonal density integral restricted to a neighbourhood of a
strict initial configuration converges to the value of the test, using the
literal product density of the scalar killed rows. -/
theorem tendsto_diagonal_density_integral_of_subprobability
    {T : Type*} {L : Filter T} {n : ℕ} (μ : T → Fin n → Measure ℝ)
    (p : T → Fin n → ℝ → ℝ) (z : Fin n → ℝ)
    (hμ : ∀ t i, μ t i univ ≤ 1)
    (hCon : ∀ i (δ : ℝ), 0 < δ →
      Tendsto (fun t => (μ t i).real (Metric.ball (z i) δ)) L (𝓝 1))
    (hDensity : ∀ᶠ t in L, ∀ i,
      μ t i = volume.withDensity (fun y => ENNReal.ofReal (p t i y)))
    (hMeas : ∀ᶠ t in L, ∀ i, Measurable (p t i))
    (hPos : ∀ᶠ t in L, ∀ i y, 0 ≤ p t i y)
    (W : Set (Fin n → ℝ)) (hW : MeasurableSet W) (hWz : W ∈ 𝓝 z)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hfz : ContinuousAt f z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) :
    Tendsto (fun t => ∫ y in W, f y*(∏ i, p t i (y i)) ∂
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) L (𝓝 (f z)) := by
  let g := W.indicator f
  have hG : Measurable g := hf.indicator hW
  have hGz : g z = f z := indicator_of_mem (mem_of_mem_nhds hWz) f
  have hGc : ContinuousAt g z := by
    apply hfz.congr
    filter_upwards [hWz] with y hy
    exact (indicator_of_mem hy f).symm
  have hGb (y : Fin n → ℝ) : |g y| ≤ C := by
    by_cases hy : y ∈ W
    · simpa only [g,indicator_of_mem hy] using hb y
    · simp only [g,indicator_of_notMem hy,abs_zero]
      exact hC
  have hLimit := tendsto_integral_pi_of_coordinate_ball_mass μ z hμ hCon g hG hGc hC hGb
  rw [hGz] at hLimit
  apply hLimit.congr'
  filter_upwards [hDensity,hMeas,hPos] with t hd hm hp
  let μ₀ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let u (y : Fin n → ℝ) := ∏ i, ENNReal.ofReal (p t i (y i))
  have hUm : Measurable u := Finset.measurable_prod _
    (fun i _ => ((hm i).comp (measurable_pi_apply i)).ennreal_ofReal)
  have hTop : ∀ᵐ y ∂μ₀, u y < ∞ := ae_of_all _ fun y => ENNReal.prod_lt_top
    (fun i _ => ENNReal.ofReal_lt_top)
  have hF (i : Fin n) :
      IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (p t i y))) := by
    rw [← hd i]
    exact ⟨(hμ t i).trans_lt ENNReal.one_lt_top⟩
  let _ (i : Fin n) := hF i
  have hEq : Measure.pi (μ t) = μ₀.withDensity u := by
    rw [show μ t = (fun i => volume.withDensity (fun y => ENNReal.ofReal (p t i y))) from funext hd]
    exact pi_withDensity_scalar volume _ (fun i => (hm i).ennreal_ofReal)
  rw [hEq,integral_withDensity_eq_integral_toReal_smul hUm hTop]
  have hInt (y : Fin n → ℝ) :
      (u y).toReal • g y = W.indicator (fun y => f y*(∏ i, p t i (y i))) y := by
    rw [show (u y).toReal = ∏ i, p t i (y i) by
      simp only [u,ENNReal.toReal_prod,ENNReal.toReal_ofReal (hp _ _)]]
    by_cases hy : y ∈ W
    · simp only [g,indicator_of_mem hy,smul_eq_mul,mul_comm]
    · simp only [g,indicator_of_notMem hy,smul_zero]
  simp_rw [hInt,integral_indicator hW]
  rfl

end InterlacingDiffusions
