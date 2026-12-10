module

public import ExactSolIPS.BesselBoundary
public import ExactSolIPS.BesselLaplace
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem gammaPDFReal_laplace {a r lmb : ℝ} (ha : 0 < a) (hr : 0 < r) (hlmb : 0 ≤ lmb) :
    IntegrableOn (fun y => Real.exp (-lmb*y) * gammaPDFReal a r y) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-lmb*y) * gammaPDFReal a r y) = (r/(r+lmb)) ^ a := by
  have hRate : 0 < r + lmb := add_pos_of_pos_of_nonneg hr hlmb
  have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      Real.exp (-lmb*y) * gammaPDFReal a r y =
        (r ^ a / Real.Gamma a) * (y ^ (a-1) * Real.exp (-(r+lmb)*y)) := by
    rw [gammaPDFReal, ite_eq_left hy.le]
    rw [show -(r+lmb)*y = -lmb*y + -(r*y) by ring, Real.exp_add]
    ring
  have hInt : IntegrableOn (fun y : ℝ => y ^ (a-1) * Real.exp (-(r+lmb)*y)) (Ioi 0) volume := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a-1) (by linarith) zero_lt_one hRate)
  refine ⟨(hInt.const_mul (r ^ a / Real.Gamma a)).congr
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun y hy => (he y hy).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  have hGamma := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hRate
  simp_rw [← neg_mul] at hGamma
  rw [hGamma, Real.div_rpow hr.le hRate.le, one_div, Real.inv_rpow hRate.le]
  field_simp

/-- The Poisson coefficients in the positive-dimensional squared-Bessel law. -/
def besselPoissonWeight (r x : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r*x) * (r*x)^k / k.factorial

theorem besselPoissonWeight_nonnegative {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ besselPoissonWeight r x k := by
  unfold besselPoissonWeight
  positivity

theorem summable_besselPoissonWeight (r x : ℝ) : Summable (besselPoissonWeight r x) := by
  change Summable (fun k : ℕ => Real.exp (-r*x) * (r*x)^k / k.factorial)
  simp_rw [mul_div_assoc]
  exact (Real.summable_pow_div_factorial (r*x)).mul_left (Real.exp (-r*x))

theorem tsum_besselPoissonWeight (r x : ℝ) : ∑' k, besselPoissonWeight r x k = 1 := by
  simp only [besselPoissonWeight, mul_div_assoc, tsum_mul_left]
  have he : (∑' k : ℕ, (r*x)^k / (k.factorial : ℝ)) = Real.exp (r*x) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (r*x)).tsum_eq
  rw [he, ← Real.exp_add]
  have hz : -r*x + r*x = 0 := by ring
  rw [hz, Real.exp_zero]

private theorem poissonGammaTerm_eq {ν r x y : ℝ} (hr : 0 < r) (hy : 0 < y) (k : ℕ) :
    besselPoissonWeight r x k * gammaPDFReal (ν+1+k) r y =
      (y ^ ν * (Real.exp (-r*(x+y)) * r^(ν+1))) *
        (r^2*x*y)^k / ((k.factorial : ℝ) * Real.Gamma (ν+1+k)) := by
  have hp : ν+1+(k:ℝ)-1 = ν+(k:ℝ) := by ring
  rw [besselPoissonWeight, gammaPDFReal, ite_eq_left hy.le, hp,
    Real.rpow_add hr, Real.rpow_natCast, Real.rpow_add hy, Real.rpow_natCast]
  rw [show -r*(x+y) = -r*x + -(r*y) by ring, Real.exp_add]
  simp only [mul_pow]
  ring

/-- The explicit BESQ series is a Poisson mixture of normalized gamma densities. -/
theorem besselDensitySeries_eq_poissonGamma {ν t x y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    besselDensitySeries ν t x y =
      ∑' k : ℕ, besselPoissonWeight ((2*t)⁻¹) x k * gammaPDFReal (ν+1+k) ((2*t)⁻¹) y := by
  have hT : 0 < 2*t := mul_pos (by norm_num) ht
  simp_rw [poissonGammaTerm_eq (inv_pos.mpr hT) hy, mul_div_assoc, tsum_mul_left]
  rw [besselDensitySeries_eq_gammaSeries]
  congr 1
  · rw [Real.inv_rpow hT.le, ← div_eq_mul_inv]
    congr 2
    congr 1
    ring
  · apply tsum_congr
    intro k
    congr 2
    field_simp

private theorem integrable_tsum_nonnegative {F : ℕ → ℝ → ℝ} {μ : Measure ℝ}
    (hMeas : ∀ k, Measurable (F k)) (hPos : ∀ k y, 0 ≤ F k y)
    (hInt : ∀ k, Integrable (F k) μ)
    (hSum : Summable (fun k => ∫ y, F k y ∂μ)) :
    Integrable (fun y => ∑' k, F k y) μ ∧
      (∫ y, ∑' k, F k y ∂μ) = ∑' k, ∫ y, F k y ∂μ := by
  have hL (k : ℕ) : (∫⁻ y, ENNReal.ofReal (F k y) ∂μ) = ENNReal.ofReal (∫ y, F k y ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt k) (Filter.Eventually.of_forall (hPos k))).symm
  have hFinite : (∫⁻ y, ∑' k, ENNReal.ofReal (F k y) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hMeas k).ennreal_ofReal.aemeasurable)]
    simp_rw [hL]
    exact hSum.tsum_ofReal_ne_top
  have hSummable : ∀ᵐ y ∂μ, Summable (fun k => F k y) := by
    filter_upwards [ae_lt_top' ((Measurable.tsum (fun k => (hMeas k).ennreal_ofReal)).aemeasurable)
      hFinite] with y hy
    have h := ENNReal.summable_toReal hy.ne
    simpa only [ENNReal.toReal_ofReal (hPos _ _)] using h
  have hFMeas : AEStronglyMeasurable (fun y => ∑' k, F k y) μ := (Measurable.tsum hMeas).aestronglyMeasurable
  have hIntegral : Integrable (fun y => ∑' k, F k y) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hFMeas
      (Filter.Eventually.of_forall fun y => tsum_nonneg (fun k => hPos k y))).mp
    convert hFinite using 1
    apply lintegral_congr_ae
    filter_upwards [hSummable] with y hy
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => hPos k y) hy
  refine ⟨hIntegral, (integral_tsum_of_summable_integral_norm hInt ?_).symm⟩
  simpa only [Real.norm_of_nonneg (hPos _ _)] using hSum

private theorem poissonGamma_laplace {ν r x lmb : ℝ}
    (hν : -1 < ν) (hr : 0 < r) (hx : 0 ≤ x) (hlmb : 0 ≤ lmb) :
    IntegrableOn (fun y => ∑' k : ℕ,
      besselPoissonWeight r x k * (Real.exp (-lmb*y) * gammaPDFReal (ν+1+k) r y)) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), ∑' k : ℕ,
        besselPoissonWeight r x k * (Real.exp (-lmb*y) * gammaPDFReal (ν+1+k) r y)) =
        (r/(r+lmb)) ^ (ν+1) * Real.exp (-(r*lmb/(r+lmb))*x) := by
  let ρ := r/(r+lmb)
  have hRate : 0 < r+lmb := add_pos_of_pos_of_nonneg hr hlmb
  have hρ : 0 < ρ := div_pos hr hRate
  have hρ1 : ρ ≤ 1 := (div_le_one hRate).mpr (by linarith)
  let F (k : ℕ) (y : ℝ) :=
    besselPoissonWeight r x k * (Real.exp (-lmb*y) * gammaPDFReal (ν+1+k) r y)
  have ha (k : ℕ) : 0 < ν+1+(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hTerm (k : ℕ) : IntegrableOn (F k) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), F k y) = besselPoissonWeight r x k * ρ ^ (ν+1+k) := by
    obtain ⟨hI,hVal⟩ := gammaPDFReal_laplace (ha k) hr hlmb
    refine ⟨hI.const_mul _, ?_⟩
    change (∫ y in Ioi (0 : ℝ), besselPoissonWeight r x k *
      (Real.exp (-lmb*y) * gammaPDFReal (ν+1+k) r y)) = _
    rw [integral_const_mul, hVal]
  have hNonneg (k : ℕ) (y : ℝ) : 0 ≤ F k y :=
    mul_nonneg (besselPoissonWeight_nonnegative hr.le hx k)
      (mul_nonneg (Real.exp_nonneg _) (gammaPDFReal_nonneg (ha k) hr y))
  have hMeas (k : ℕ) : Measurable (F k) := by
    unfold F
    exact measurable_const.mul (((measurable_const.mul measurable_id).exp).mul
      (measurable_gammaPDFReal _ _))
  have hSummable : Summable (fun k => ∫ y in Ioi (0 : ℝ), F k y) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (hNonneg k))
      (fun k => ?_) (summable_besselPoissonWeight r x)
    rw [(hTerm k).2]
    exact mul_le_of_le_one_right (besselPoissonWeight_nonnegative hr.le hx k)
      (Real.rpow_le_one hρ.le hρ1 (ha k).le)
  obtain ⟨hInt,hVal⟩ := integrable_tsum_nonnegative hMeas hNonneg
    (fun k => (hTerm k).1) hSummable
  refine ⟨hInt, hVal.trans ?_⟩
  simp_rw [(fun k => (hTerm k).2)]
  have hEntry (k : ℕ) : besselPoissonWeight r x k * ρ ^ (ν+1+k) =
      (ρ^(ν+1) * Real.exp (-r*x)) * ((r*x*ρ)^k / k.factorial) := by
    rw [besselPoissonWeight, Real.rpow_add hρ, Real.rpow_natCast, mul_pow]
    ring
  simp_rw [hEntry, tsum_mul_left]
  have hExp : (∑' k : ℕ, (r*x*ρ)^k / (k.factorial : ℝ)) = Real.exp (r*x*ρ) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (r*x*ρ)).tsum_eq
  rw [hExp, mul_assoc, ← Real.exp_add]
  congr 2
  dsimp [ρ]
  field_simp
  ring

/-- The positive BESQ series has the Laplace transform of dimension `2(ν+1)`.
The gamma mixture supplies absolute integrability and justifies the sum exchange. -/
theorem besselDensitySeries_laplace {ν t x rate : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hx : 0 ≤ x) (hRate : 0 ≤ rate) :
    IntegrableOn (fun y => Real.exp (-rate*y) * besselDensitySeries ν t x y) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-rate*y) * besselDensitySeries ν t x y) =
        besselLaplace (2*(ν+1)) rate t x := by
  have hT : 0 < 2*t := mul_pos (by norm_num) ht
  have h := poissonGamma_laplace hν (inv_pos.mpr hT) hx hRate
  have he (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      Real.exp (-rate*y) * besselDensitySeries ν t x y =
        ∑' k : ℕ, besselPoissonWeight ((2*t)⁻¹) x k *
          (Real.exp (-rate*y) * gammaPDFReal (ν+1+k) ((2*t)⁻¹) y) := by
    rw [besselDensitySeries_eq_poissonGamma ht hy, ← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  refine ⟨h.1.congr ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
    (fun y hy => (he y hy).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, h.2]
  have hDen : 0 < 1 + 2*t*rate := by positivity
  have hRatio : (2*t)⁻¹ / ((2*t)⁻¹ + rate) = (1 + 2*t*rate)⁻¹ := by
    field_simp
  have hSlope : (2*t)⁻¹ * rate / ((2*t)⁻¹ + rate) = rate/(1+2*t*rate) := by
    field_simp
  rw [hRatio, hSlope, Real.inv_rpow hDen.le, besselLaplace]
  have hp : -(2*(ν+1))/2 = -(ν+1) := by ring
  rw [hp, Real.rpow_neg hDen.le]

theorem besselDensitySeries_nonnegative {ν t x y : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ besselDensitySeries ν t x y := by
  rw [besselDensitySeries_eq_poissonGamma ht hy]
  apply tsum_nonneg
  intro k
  have ha : 0 < ν+1+(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_nonneg (besselPoissonWeight_nonnegative (by positivity) hx k)
    (gammaPDFReal_nonneg ha (by positivity) y)

/-- The positive-dimensional series is a normalized Lebesgue density on `(0,∞)`. -/
theorem besselDensitySeries_integral_one {ν t x : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hx : 0 ≤ x) :
    IntegrableOn (besselDensitySeries ν t x) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), besselDensitySeries ν t x y) = 1 := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, besselLaplace_parameter_zero]
    using besselDensitySeries_laplace hν ht hx (show (0 : ℝ) ≤ 0 from le_rfl)

theorem besselDensitySeries_probability {ν t x : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hx : 0 ≤ x) :
    IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y => ENNReal.ofReal (besselDensitySeries ν t x y))) := by
  have h := besselDensitySeries_integral_one hν ht hx
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.1
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
        fun y hy => besselDensitySeries_nonnegative hν ht hx hy), h.2]
  simp

#print axioms besselDensitySeries_eq_poissonGamma
#print axioms besselDensitySeries_laplace
#print axioms besselDensitySeries_integral_one
#print axioms besselDensitySeries_probability

end
end ExactSolIPS
