module

public import ExactSolIPS.ScalarDensityComposition
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Entire starting-variable extensions for scalar transition rows whose
actual measures are Gaussian with affine mean and start-independent variance. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ExactSolIPS

noncomputable section

/-- The deterministic coefficient of the starting point for an affine drift. -/
def affineGaussianSlope (driftRate : ℝ) (t : ℝ≥0) : ℝ := Real.exp (driftRate * t)

/-- The deterministic shift for drift `driftRate * x + driftOffset`,
including vanishing linear drift. -/
def affineGaussianIntercept (driftRate driftOffset : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (driftRate * t) * driftOffset *
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-(driftRate * s)))

/-- The variance of the affine diffusion with constant second-order
coefficient `a`. This integral formula also covers vanishing linear drift. -/
def affineGaussianVariance (a driftRate : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (∫ s in (0 : ℝ)..(t : ℝ), 2 * a * Real.exp (2 * driftRate * ((t : ℝ) - s))).toNNReal

@[simp]
theorem affineGaussianSlope_zero_rate (t : ℝ≥0) : affineGaussianSlope 0 t = 1 := by
  simp [affineGaussianSlope]

@[simp]
theorem affineGaussianIntercept_zero_rate (driftOffset : ℝ) (t : ℝ≥0) :
    affineGaussianIntercept 0 driftOffset t = driftOffset * (t : ℝ) := by
  simp [affineGaussianIntercept]

@[simp]
theorem affineGaussianVariance_zero_rate (a : ℝ) (t : ℝ≥0) :
    affineGaussianVariance a 0 t = (2 * a * (t : ℝ)).toNNReal := by
  rw [affineGaussianVariance]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  congr 1
  ring

private theorem integral_exp_affine (c d t : ℝ) (hc : c ≠ 0) :
    (∫ r in (0 : ℝ)..t, Real.exp (c * r + d)) =
      (Real.exp (c * t + d) - Real.exp d) / c := by
  have hDeriv (r : ℝ) : HasDerivAt (fun r => Real.exp (c * r + d) / c)
      (Real.exp (c * r + d)) r := by
    have hLinear : HasDerivAt (fun r : ℝ => c * r + d) c r := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id r).const_mul c).add_const d
    convert hLinear.exp.div_const c using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDeriv r)
    ((by fun_prop : Continuous (fun r : ℝ => Real.exp (c * r + d))).intervalIntegrable 0 t)]
  simp [sub_div]

theorem affineGaussianIntercept_of_rate_ne_zero (driftRate driftOffset : ℝ) (t : ℝ≥0)
    (hRate : driftRate ≠ 0) :
    affineGaussianIntercept driftRate driftOffset t =
      driftOffset * (Real.exp (driftRate * t) - 1) / driftRate := by
  unfold affineGaussianIntercept
  rw [show (fun s : ℝ => Real.exp (-(driftRate * s))) =
    (fun s : ℝ => Real.exp ((-driftRate) * s + 0)) by funext s; simp]
  rw [integral_exp_affine _ _ _ (neg_ne_zero.mpr hRate)]
  simp only [add_zero, Real.exp_zero, neg_mul, Real.exp_neg]
  have hExp := Real.exp_ne_zero (driftRate * (t : ℝ))
  field_simp
  ring

theorem affineGaussianVariance_of_rate_ne_zero (a driftRate : ℝ) (t : ℝ≥0)
    (hRate : driftRate ≠ 0) :
    affineGaussianVariance a driftRate t =
      (a * (Real.exp (2 * driftRate * (t : ℝ)) - 1) / driftRate).toNNReal := by
  unfold affineGaussianVariance
  congr 1
  rw [show (fun r : ℝ => 2 * a * Real.exp (2 * driftRate * ((t : ℝ) - r))) =
    (fun r : ℝ => 2 * a * Real.exp ((-2 * driftRate) * r + 2 * driftRate * (t : ℝ))) by
    funext r; congr 2; ring]
  rw [intervalIntegral.integral_const_mul,
    integral_exp_affine _ _ _ (mul_ne_zero (by norm_num) hRate)]
  rw [show (-2 * driftRate) * (t : ℝ) + 2 * driftRate * (t : ℝ) = 0 by ring, Real.exp_zero]
  field_simp
  ring

/-- Complexify the input to the affine mean, keeping the arrival point and
variance real. -/
def gaussianStartDensityComplex (slope intercept : ℝ) (v : ℝ≥0) (z : ℂ) (y : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ : ℝ) *
    Complex.exp (-((y : ℂ) - ((slope : ℂ) * z + (intercept : ℂ)))^2 / (2 * (v : ℝ)))

theorem gaussianStartDensityComplex_ofReal (slope intercept : ℝ) (v : ℝ≥0) (x y : ℝ) :
    gaussianStartDensityComplex slope intercept v (x : ℂ) y =
      (gaussianPDFReal (slope * x + intercept) v y : ℂ) := by
  rw [gaussianPDFReal, gaussianStartDensityComplex]
  push_cast
  rfl

theorem analyticAt_gaussianStartDensityComplex (slope intercept : ℝ) (v : ℝ≥0) (y : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w => gaussianStartDensityComplex slope intercept v w y) z := by
  unfold gaussianStartDensityComplex
  simp only [div_eq_mul_inv]
  fun_prop

/-- Equality of the actual coordinate law with a Gaussian uniquely fixes
the selected smooth density at every interior arrival point. -/
theorem ScalarTransitions.density_eq_gaussianPDFReal_of_coordinateKernel
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ I.carrier) {m : ℝ} {v : ℝ≥0}
    (h : p.coordinateKernel t x = gaussianReal m v) :
    v ≠ 0 ∧ EqOn (p.density t x) (gaussianPDFReal m v) I.carrier := by
  have hV : v ≠ 0 := by
    intro hv
    have he : (volume.restrict I.carrier).withDensity (p.interiorDensity t x) =
        Measure.dirac m := by
      rw [← p.coordinateKernel_interiorDensity t ht x hx, h, hv, gaussianReal_zero_var]
    have hs := congrArg (fun μ : Measure ℝ => μ {m}) he
    have hz : (volume.restrict I.carrier) {m} = 0 := measure_singleton m
    rw [withDensity_apply _ (measurableSet_singleton m), setLIntegral_measure_zero _ _ hz,
      Measure.dirac_apply_of_mem (mem_singleton m)] at hs
    exact zero_ne_one hs
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let ν : Measure ℝ := volume.restrict I.carrier
  have he : ν.withDensity (p.interiorDensity t x) = ν.withDensity (gaussianPDF m v) := by
    have hm : p.coordinateKernel t x = ν.withDensity (p.interiorDensity t x) :=
      p.coordinateKernel_interiorDensity t ht x hx
    have hmeas : MeasurableSet I.carrier := I.measurableSet_carrier
    have hRest : (ν.withDensity (p.interiorDensity t x)).restrict I.carrier =
        ν.withDensity (p.interiorDensity t x) := by
      rw [restrict_withDensity hmeas, Measure.restrict_restrict hmeas, inter_self]
    have hh := congrArg (fun μ : Measure ℝ => μ.restrict I.carrier) (hm.symm.trans h)
    rw [hRest, gaussianReal_of_var_ne_zero m hV, restrict_withDensity hmeas] at hh
    exact hh
  have hMeas : Measurable (p.interiorDensity t x) :=
    (p.measurable_interiorDensity t ht').comp (measurable_const.prodMk measurable_id)
  have hae := (withDensity_eq_iff_of_sigmaFinite hMeas.aemeasurable
    (measurable_gaussianPDF m v).aemeasurable).mp he
  have hReal : p.density t x =ᵐ[ν] gaussianPDFReal m v := by
    filter_upwards [hae, ae_restrict_mem I.measurableSet_carrier] with y hy hmem
    rw [p.interiorDensity_eq t x y hx hmem, gaussianPDF_def] at hy
    exact (ENNReal.ofReal_eq_ofReal_iff (p.nonnegative t ht' x hx y hmem)
      (gaussianPDFReal_nonneg _ _ _)).mp hy
  have hpCont : ContinuousOn (p.density t x) I.carrier :=
    (p.smooth t ht').continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hx,hy⟩)
  have hgCont : Continuous (gaussianPDFReal m v) := by
    unfold gaussianPDFReal
    fun_prop
  exact ⟨hV, Measure.eqOn_open_of_ae_eq hReal I.isOpen_carrier hpCont hgCont.continuousOn⟩

/-- A Gaussian law with affine mean and start-independent variance supplies
the starting-variable extension on the whole complex plane. -/
def affineGaussianDensityExtension {I : Interval} {C₀ : Coefficients}
    (p : ScalarTransitions I C₀) (slope intercept : ℝ≥0 → ℝ) (variance : ℝ≥0 → ℝ≥0)
    (hLaw : ∀ t : ℝ≥0, 0 < t → ∀ x ∈ I.carrier,
      p.coordinateKernel t x = gaussianReal (slope t * x + intercept t) (variance t)) :
    DensityExtension p where
  density t := gaussianStartDensityComplex (slope t.toNNReal) (intercept t.toNNReal)
    (variance t.toNNReal)
  region _ _ := univ
  analytic t _ y _ := ⟨isOpen_univ, fun z _ => analyticAt_gaussianStartDensityComplex _ _ _ y z⟩
  restricts t ht y hy x hx := by
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have h := (p.density_eq_gaussianPDFReal_of_coordinateKernel ht' hx
      (hLaw t.toNNReal ht' x hx)).2 hy
    rw [Real.coe_toNNReal _ ht.le] at h
    exact ⟨mem_univ _, (gaussianStartDensityComplex_ofReal _ _ _ _ _).trans
      (congrArg (fun r : ℝ => (r : ℂ)) h.symm)⟩

end
end ExactSolIPS
