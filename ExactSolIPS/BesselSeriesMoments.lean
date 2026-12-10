module

public import ExactSolIPS.BesselSeriesDerivatives

@[expose] public section

open Filter MeasureTheory Set

namespace ExactSolIPS
noncomputable section

private theorem besselDensityAnalyticFactor_swap (ν t z y : ℝ) :
    besselDensityAnalyticFactor ν t z y = besselDensityAnalyticFactor ν t y z := by
  simp only [besselDensityAnalyticFactor, add_comm z y, mul_comm z y]

/-- The speed-weight symmetry of the explicit BESQ density. -/
theorem besselDensitySeries_swap {ν t z y : ℝ} (hz : 0 < z) :
    besselDensitySeries ν t z y = y^ν / z^ν * besselDensitySeries ν t y z := by
  unfold besselDensitySeries
  rw [besselDensityAnalyticFactor_swap ν t z y]
  field_simp [(Real.rpow_pos_of_pos hz ν).ne']

/-- The fixed-time explicit BESQ kernel is jointly continuous on its open
state square. The power of the arrival coordinate is the only nonentire factor. -/
theorem continuousOn_besselDensitySeries_pair (ν t : ℝ) :
    ContinuousOn (fun w : ℝ × ℝ => besselDensitySeries ν t w.1 w.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hF : Continuous fun u : ℂ => Complex.regularizedHGFun 0 {(ν : ℂ) + 1} u :=
    continuous_iff_continuousAt.mpr fun u => (Complex.analyticAt_regularizedHGFun_zero u).continuousAt
  have hH : Continuous (fun w : ℝ × ℝ =>
      (Complex.regularizedHGFun 0 {(ν : ℂ)+1} ((w.1*w.2/(2*t)^2 : ℝ) : ℂ)).re) :=
    Complex.continuous_re.comp (hF.comp (Complex.continuous_ofReal.comp (by fun_prop)))
  have hA : Continuous (fun w : ℝ × ℝ => Real.exp (-(w.1+w.2)/(2*t)) / (2*t)^(ν+1)) := by
    fun_prop
  unfold besselDensitySeries besselDensityAnalyticFactor
  exact (continuous_snd.continuousOn.rpow_const (fun w hw => Or.inl (show 0 < w.2 from hw.2).ne')).mul
    (hA.mul hH).continuousOn

/-- All source-coordinate moments of the BESQ density with a fixed positive
arrival are absolutely integrable. -/
theorem polynomialWeightIntegrable_besselDensitySeries_column {ν t y : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (hy : 0 < y) :
    PolynomialWeightIntegrable positiveHalfLine (fun z => besselDensitySeries ν t z y) := by
  intro d
  have hI := polynomialWeightIntegrable_besselSeriesDerivativeEnvelope
    (ν := ν) (A := y) ht 0 d
  apply hI.mono'
  · exact ((continuous_id.pow d).mul (continuous_besselDensitySeries_start ν t y)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem positiveHalfLine.measurableSet_carrier] with z hz
  have hz₀ : 0 < z := by rwa [positiveHalfLine_carrier] at hz
  have hD := norm_iteratedDeriv_besselDensitySeries_terminal_le ht hz₀.le hy le_rfl 0
    (by exact_mod_cast hν)
  rw [iteratedDeriv_zero] at hD
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hz₀.le _)]
  exact mul_le_mul_of_nonneg_left hD (pow_nonneg hz₀.le _)

/-- All arrival-coordinate moments of the BESQ density with a fixed positive
start are absolutely integrable. Speed symmetry reduces this to the source
exponential envelope with one additional real power. -/
theorem polynomialWeightIntegrable_besselDensitySeries_row {ν t z : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (hz : 0 < z) :
    PolynomialWeightIntegrable positiveHalfLine (besselDensitySeries ν t z) := by
  intro d
  rw [positiveHalfLine_carrier]
  let A := besselSeriesDerivativeBound ν t z 0 / z^ν
  let B (y : ℝ) := A * (y^((d : ℝ)+ν) * Real.exp (-y/(4*t)))
  have hI : IntegrableOn B (Ioi 0) := by
    have hPower : -1 < (d : ℝ)+ν := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hRate : 0 < (4*t)⁻¹ := by positivity
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hPower one_pos hRate).const_mul A
    simpa only [IntegrableOn, B, Real.rpow_one,
      show ∀ y : ℝ, -(4*t)⁻¹*y = -y/(4*t) from fun y => by ring] using h
  apply hI.mono'
  · have hC : ContinuousOn (fun y => y^d * besselDensitySeries ν t z y) (Ioi 0) :=
      (continuous_id.pow d).continuousOn.mul
        ((contDiffOn_besselDensitySeries_terminal ν t z).continuousOn)
    exact hC.aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have hy₀ : 0 < y := hy
  have hD := norm_iteratedDeriv_besselDensitySeries_terminal_le ht hy₀.le hz le_rfl 0
    (by exact_mod_cast hν)
  rw [iteratedDeriv_zero] at hD
  have hRatio : 0 ≤ y^ν/z^ν := div_nonneg (Real.rpow_nonneg hy₀.le _) (Real.rpow_nonneg hz.le _)
  rw [besselDensitySeries_swap hz, norm_mul, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hy₀.le _), Real.norm_of_nonneg hRatio]
  calc
    _ ≤ y^d * (y^ν/z^ν * (besselSeriesDerivativeBound ν t z 0 * Real.exp (-y/(4*t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hRatio) (pow_nonneg hy₀.le _)
    _ = B y := by
      dsimp [B,A]
      rw [Real.rpow_add hy₀, Real.rpow_natCast]
      ring

end
end ExactSolIPS
