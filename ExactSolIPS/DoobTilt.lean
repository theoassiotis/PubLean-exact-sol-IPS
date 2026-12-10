module

public import ExactSolIPS.ContinuousChainContraction
public import ExactSolIPS.Statements

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace ExactSolIPS

noncomputable section

/-- The spatial harmonic weight is positive on each strict ordered row. -/
theorem vandermonde_pos_of_strictMono {N : ℕ} {y : Fin N → ℝ} (hy : StrictMono y) :
    0 < vandermonde y := by
  unfold vandermonde
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hy (Finset.mem_filter.mp hj).2)

theorem continuous_vandermonde (N : ℕ) : Continuous (vandermonde : (Fin N → ℝ) → ℝ) := by
  unfold vandermonde
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (continuous_apply j).sub (continuous_apply i)

/-- The exponential and Vandermonde factor in the Doob transform (24). -/
def vandermondeDoobWeight {N : ℕ} (C : Coefficients) (t : ℝ) (x y : Fin N → ℝ) : ℝ :=
  Real.exp (-t * vandermondeEigenvalue C N) * vandermonde y / vandermonde x

/-- Once Karlin–McGregor identifies the actual killed row,
weighting that measure gives precisely the density (24). -/
theorem withDensity_doobDensity_eq_tilted_killed {N : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (t : ℝ) (x : Fin N → ℝ) (hx : strictChamber I x)
    (killed : Measure (Fin N → ℝ))
    (hKilled : killed = (chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (scalarTransitionDeterminant p t x y)))
    (hMeas : AEMeasurable (scalarTransitionDeterminant p t x) (chamberLebesgue I N)) :
    (chamberLebesgue I N).withDensity (fun y => ENNReal.ofReal (doobDensity C p t x y)) =
      killed.withDensity (fun y => ENNReal.ofReal (vandermondeDoobWeight C t x y)) := by
  let d : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (scalarTransitionDeterminant p t x y)
  let w : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (vandermondeDoobWeight C t x y)
  have hC : Continuous (vandermondeDoobWeight C t x) :=
    (continuous_const.mul (continuous_vandermonde N)).div_const _
  have hD : AEMeasurable d (chamberLebesgue I N) := hMeas.ennreal_ofReal
  have hW : AEMeasurable w (chamberLebesgue I N) := hC.measurable.ennreal_ofReal.aemeasurable
  rw [hKilled, ← withDensity_mul₀ hD hW]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber I N)
    (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hyI
  have hPos : 0 ≤ vandermondeDoobWeight C t x y :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
      (vandermonde_pos_of_strictMono hx.2).le
  change ENNReal.ofReal (vandermondeDoobWeight C t x y * scalarTransitionDeterminant p t x y) =
    ENNReal.ofReal (scalarTransitionDeterminant p t x y) * ENNReal.ofReal (vandermondeDoobWeight C t x y)
  rw [ENNReal.ofReal_mul hPos, mul_comm]

/-- A nonnegative normalized row of (24) defines a probability measure. -/
theorem isProbabilityMeasure_doobDensity_of_normalization {N : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarDensity) (t : ℝ) (x : Fin N → ℝ) (hx : StrictMono x)
    (hNorm : IntegrableOn (doobDensity C p t x) {y | strictChamber I y}
      (Measure.pi fun _ : Fin N => volume) ∧
      (∫ y in {y | strictChamber I y}, doobDensity C p t x y
        ∂(Measure.pi fun _ : Fin N => volume)) = 1)
    (hNonneg : 0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p t x) :
    IsProbabilityMeasure ((chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (doobDensity C p t x y))) := by
  have hPos : 0 ≤ᵐ[chamberLebesgue I N] doobDensity C p t x := by
    filter_upwards [hNonneg, ae_restrict_mem (measurableSet_strictChamber I N)
      (μ := Measure.pi fun _ : Fin N => (volume : Measure ℝ))] with y hy hyI
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (vandermonde_pos_of_strictMono hyI.2).le)
        (vandermonde_pos_of_strictMono hx).le) hy
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold chamberLebesgue at hPos ⊢
  rw [← ofReal_integral_eq_lintegral_ofReal hNorm.1 hPos, hNorm.2, ENNReal.ofReal_one]

/-- The strict-start row is a probability measure once scalar moments and
the determinant's sign have been identified. -/
theorem isProbabilityMeasure_doobDensity {N : ℕ} (I : Interval) (C : Coefficients)
    (p : ScalarTransitions I C) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ)
    (hx : strictChamber I x) (hMoment : PolynomialDensityAgreement I C p)
    (hNonneg : 0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t x) :
    IsProbabilityMeasure ((chamberLebesgue I N).withDensity
      (fun y => ENNReal.ofReal (doobDensity C p.density t x y))) :=
  isProbabilityMeasure_doobDensity_of_normalization I C p.density t x hx.2
    (doobDensity_normalization_of_polynomialDensityAgreement I C p t ht x hx hMoment) hNonneg

end
end ExactSolIPS
