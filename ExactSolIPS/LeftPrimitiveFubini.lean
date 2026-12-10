module

public import ExactSolIPS.LeftPrimitives
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology ContDiff

namespace ExactSolIPS
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The source interval contains the ordinary interval between any two of its points. -/
theorem Interval.Ioo_subset_carrier (I : Interval) {a b : ℝ}
    (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) : Ioo a b ⊆ I.carrier := by
  intro z hz
  exact ⟨ha.1.trans (EReal.coe_lt_coe hz.1), (EReal.coe_lt_coe hz.2).trans hb.2⟩

theorem leftIntegralKernel_nonnegative (k : ℕ) (x y : ℝ) :
    0 ≤ leftIntegralKernel k x y := by
  by_cases hy : y < x
  · simp only [leftIntegralKernel, ite_eq_left hy]
    exact div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  · simp [leftIntegralKernel, hy]

/-- The real scalar kernel in (12) is jointly Borel measurable. -/
theorem measurable_leftIntegralKernel (k : ℕ) :
    Measurable (fun z : ℝ × ℝ => leftIntegralKernel k z.1 z.2) := by
  unfold leftIntegralKernel
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (((measurable_fst.sub measurable_snd).pow_const _).div_const _) measurable_const

/-- The elementary polynomial integral needed for the triangular kernel convolution. -/
theorem integral_Ioo_shifted_power (a b : ℝ) (h : a < b) (j : ℕ) :
    (∫ z in Ioo a b, (z - a) ^ j / (j.factorial : ℝ)) =
      (b - a) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_sub_right (fun z : ℝ => z ^ j)]
  rw [integral_pow]
  simp only [sub_self, zero_pow (by omega : j + 1 ≠ 0), sub_zero]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- The triangle kernel whose two integration orders give the source composition. -/
def leftPrimitiveTriangle (k : ℕ) (b y z : ℝ) : ℝ :=
  if z < b then leftIntegralKernel k z y else 0

theorem leftPrimitiveTriangle_nonnegative (k : ℕ) (b y z : ℝ) :
    0 ≤ leftPrimitiveTriangle k b y z := by
  unfold leftPrimitiveTriangle
  split_ifs <;> simp [leftIntegralKernel_nonnegative]

theorem measurable_leftPrimitiveTriangle (k : ℕ) (b : ℝ) :
    Measurable (fun w : ℝ × ℝ => leftPrimitiveTriangle k b w.1 w.2) := by
  unfold leftPrimitiveTriangle leftIntegralKernel
  apply Measurable.ite (measurableSet_lt measurable_snd measurable_const)
  · exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_snd.sub measurable_fst).pow_const _).div_const _) measurable_const
  · exact measurable_const

/-- A slice of the triangle is an ordinary bounded-interval polynomial. -/
theorem leftPrimitiveTriangle_eq_indicator (j : ℕ) (b y : ℝ) :
    leftPrimitiveTriangle (j + 1) b y =
      (Ioo y b).indicator (fun z : ℝ => (z - y) ^ j / (j.factorial : ℝ)) := by
  funext z
  by_cases hzb : z < b <;> by_cases hyz : y < z <;>
    simp [leftPrimitiveTriangle, leftIntegralKernel, hzb, hyz, and_comm]

/-- Absolute integrability of each bounded triangle slice. -/
theorem integrableOn_leftPrimitiveTriangle (I : Interval) (j : ℕ) (b y : ℝ)
    (hb : b ∈ I.carrier) (hy : y ∈ I.carrier) :
    IntegrableOn (leftPrimitiveTriangle (j + 1) b y) I.carrier volume := by
  rw [leftPrimitiveTriangle_eq_indicator]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
  have hCont : Continuous (fun z : ℝ => (z - y) ^ j / (j.factorial : ℝ)) :=
    ((continuous_id.sub continuous_const).pow _).div_const _
  have hInt := (hCont.intervalIntegrable (μ := volume) y b).1.mono_set Ioo_subset_Ioc_self
  simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (I.Ioo_subset_carrier hy hb)] using hInt

/-- The exact elementary kernel convolution on the source interval. -/
theorem integral_leftPrimitiveTriangle (I : Interval) (j : ℕ) (b y : ℝ)
    (hb : b ∈ I.carrier) (hy : y ∈ I.carrier) :
    (∫ z in I.carrier, leftPrimitiveTriangle (j + 1) b y z) =
      leftIntegralKernel (j + 2) b y := by
  rw [leftPrimitiveTriangle_eq_indicator, integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (I.Ioo_subset_carrier hy hb)]
  by_cases hyb : y < b
  · rw [integral_Ioo_shifted_power y b hyb j]
    simp [leftIntegralKernel, hyb]
  · rw [Ioo_eq_empty_of_le (by linarith : b ≤ y)]
    simp [leftIntegralKernel, hyb]

/-- The norm of each integrated triangle slice is an actual source kernel
against `|f|`; this is the exact absolute-moment majorant. -/
theorem integral_norm_leftPrimitiveTriangle (I : Interval) (j : ℕ) (b y : ℝ)
    (hb : b ∈ I.carrier) (hy : y ∈ I.carrier) (f : ℝ → ℝ) :
    (∫ z in I.carrier, ‖leftPrimitiveTriangle (j + 1) b y z * f y‖) =
      ‖leftIntegralKernel (j + 2) b y * f y‖ := by
  have hNorm (z : ℝ) : ‖leftPrimitiveTriangle (j + 1) b y z * f y‖ =
      leftPrimitiveTriangle (j + 1) b y z * ‖f y‖ := by
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (leftPrimitiveTriangle_nonnegative _ _ _ _)]
  simp_rw [hNorm]
  rw [integral_mul_const, integral_leftPrimitiveTriangle I j b y hb hy,
    norm_mul, Real.norm_of_nonneg (leftIntegralKernel_nonnegative (j + 2) b y)]

/-- Actual product integrability on the triangular domain, proved from the
source polynomial absolute moments by the elementary slice integral. -/
theorem PolynomialWeightIntegrable.integrable_triangle {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (j : ℕ) (b : ℝ) (hb : b ∈ I.carrier) :
    Integrable (fun w : ℝ × ℝ => leftPrimitiveTriangle (j + 1) b w.1 w.2 * f w.1)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier)) := by
  have hf : AEStronglyMeasurable f (volume.restrict I.carrier) := by
    simpa only [pow_zero, one_mul] using (hMoments 0).aestronglyMeasurable
  have hMeas : AEStronglyMeasurable
      (fun w : ℝ × ℝ => leftPrimitiveTriangle (j + 1) b w.1 w.2 * f w.1)
      ((volume.restrict I.carrier).prod (volume.restrict I.carrier)) :=
    (measurable_leftPrimitiveTriangle (j + 1) b).aestronglyMeasurable.mul hf.comp_fst
  apply (integrable_prod_iff hMeas).mpr
  constructor
  · filter_upwards [ae_restrict_mem I.measurableSet_carrier] with y hy
    exact (integrableOn_leftPrimitiveTriangle I j b y hb hy).mul_const (f y)
  · have hi := (hMoments.leftIntegral_integrand (j + 2) b).norm
    apply hi.congr
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with y hy
    exact (integral_norm_leftPrimitiveTriangle I j b y hb hy f).symm

/-- Integrating the original density variable first gives the cut-off primitive. -/
theorem integral_weighted_leftPrimitiveTriangle (I : Interval) (f : ℝ → ℝ)
    (j : ℕ) (b z : ℝ) :
    (∫ y in I.carrier, leftPrimitiveTriangle (j + 1) b y z * f y) =
      if z < b then leftIntegral I (j + 1) f z else 0 := by
  by_cases hz : z < b
  · simp [leftPrimitiveTriangle, hz, leftIntegral]
  · simp [leftPrimitiveTriangle, hz]

/-- Actual local lower-tail integrability of every positive-order primitive. -/
theorem PolynomialWeightIntegrable.leftIntegral_tail {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (j : ℕ) (b : ℝ) (hb : b ∈ I.carrier) :
    IntegrableOn (leftIntegral I (j + 1) f) (I.carrier ∩ Iio b) volume := by
  have hF := hMoments.integrable_triangle j b hb
  have hi : Integrable ((Iio b).indicator (leftIntegral I (j + 1) f))
      (volume.restrict I.carrier) := by
    convert hF.integral_prod_right using 1
    funext z
    rw [integral_weighted_leftPrimitiveTriangle]
    rfl
  rw [integrable_indicator_iff measurableSet_Iio] at hi
  simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm] using hi

/-- Every anchored primitive retains all polynomial absolute moments on
each fixed lower tail. This is the bound needed by successive signed
Fubini steps with observed edges fixed. -/
theorem PolynomialWeightIntegrable.leftIntegral_weighted_tail {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (m d : ℕ) (b : ℝ) (hb : b ∈ I.carrier) :
    IntegrableOn (fun z => z ^ d * leftIntegral I m f z) (I.carrier ∩ Iio b) volume := by
  cases m with
  | zero =>
    simpa only [leftIntegral, ite_eq_left rfl, ite_true] using!
      (hMoments d).mono_set inter_subset_left
  | succ j =>
    let w : Polynomial ℝ := (Polynomial.C (2 + b^2) + Polynomial.X^2)^d
    have hw (y : ℝ) : w.eval y = (2 + b^2 + y^2)^d := by simp [w]
    have hM : PolynomialWeightIntegrable I (fun y => w.eval y * f y) := by
      intro n
      have hEq : (fun y : ℝ => y^n * (w.eval y * f y)) =
          fun y => (Polynomial.X^n * w).eval y * f y := by
        funext y
        simp [mul_assoc]
      change IntegrableOn (fun y : ℝ => y^n * (w.eval y * f y)) I.carrier volume
      rw [hEq]
      exact hMoments.polynomial_mul _
    let μ : Measure ℝ := volume.restrict I.carrier
    let G (p : ℝ × ℝ) := p.2 ^ d * (leftPrimitiveTriangle (j+1) b p.1 p.2 * f p.1)
    let H (p : ℝ × ℝ) := leftPrimitiveTriangle (j+1) b p.1 p.2 * (w.eval p.1 * f p.1)
    have hH : Integrable H (μ.prod μ) := hM.integrable_triangle j b hb
    have hGm : AEStronglyMeasurable G (μ.prod μ) :=
      (measurable_snd.pow_const d).aestronglyMeasurable.mul
        (hMoments.integrable_triangle j b hb).aestronglyMeasurable
    have hG : Integrable G (μ.prod μ) := by
      apply hH.norm.mono' hGm
      apply Filter.Eventually.of_forall
      rintro ⟨y,z⟩
      by_cases hz : z < b <;> by_cases hy : y < z
      · have hby : |b| ≤ 1 + b^2 := by
          rw [← sq_abs b]
          nlinarith [sq_nonneg (|b| - 1)]
        have hyy : |y| ≤ 1 + y^2 := by
          rw [← sq_abs y]
          nlinarith [sq_nonneg (|y| - 1)]
        have hab : |z| ≤ 2 + b^2 + y^2 := by
          rw [abs_le]
          constructor
          · nlinarith [neg_abs_le y, sq_nonneg b]
          · nlinarith [le_abs_self b, sq_nonneg y]
        have hh := pow_le_pow_left₀ (abs_nonneg z) hab d
        have hbase : 0 ≤ (2 + b^2 + y^2 : ℝ) := by positivity
        simp only [G, H, norm_mul, norm_pow, Real.norm_eq_abs, hw, abs_of_nonneg hbase]
        calc
          _ ≤ (2 + b^2 + y^2)^d *
              (|leftPrimitiveTriangle (j+1) b y z| * |f y|) :=
            mul_le_mul_of_nonneg_right hh (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = _ := by ring
      all_goals simp [G, H, leftPrimitiveTriangle, leftIntegralKernel, hz, hy]
    have heq (z : ℝ) : (∫ y, G (y,z) ∂μ) =
        (Iio b).indicator (fun z => z^d * leftIntegral I (j+1) f z) z := by
      simp only [G]
      rw [integral_const_mul]
      change z^d * (∫ y in I.carrier, leftPrimitiveTriangle (j+1) b y z * f y) = _
      rw [integral_weighted_leftPrimitiveTriangle]
      by_cases hz : z < b <;> simp [hz, Set.indicator]
    have hi : Integrable ((Iio b).indicator (fun z => z^d * leftIntegral I (j+1) f z)) μ := by
      convert hG.integral_prod_right using 1
      exact (funext heq).symm
    rw [integrable_indicator_iff measurableSet_Iio] at hi
    simpa only [μ, IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm] using hi

/-- The first left primitive as an integral of the ordinary cutoff function. -/
theorem leftIntegral_one_eq_ite (I : Interval) (f : ℝ → ℝ) (x : ℝ) :
    leftIntegral I 1 f x = ∫ y in I.carrier, if y < x then f y else 0 := by
  simp [leftIntegral, leftIntegralKernel, ite_mul]

/-- The actual successive-primitive identity (12), obtained by justified Fubini.
No composition identity is supplied as a hypothesis. -/
theorem PolynomialWeightIntegrable.leftIntegral_succ_comp {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) (j : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    leftIntegral I (j + 2) f x = leftIntegral I 1 (leftIntegral I (j + 1) f) x := by
  have hF := hMoments.integrable_triangle j x hx
  have hSwap := integral_integral_swap
    (f := fun y z : ℝ => leftPrimitiveTriangle (j + 1) x y z * f y)
    (μ := volume.restrict I.carrier) (ν := volume.restrict I.carrier) hF
  have hLeft : (∫ z in I.carrier, ∫ y in I.carrier,
      leftPrimitiveTriangle (j + 1) x y z * f y) =
      leftIntegral I 1 (leftIntegral I (j + 1) f) x := by
    simp_rw [integral_weighted_leftPrimitiveTriangle]
    exact (leftIntegral_one_eq_ite I _ x).symm
  have hRight : (∫ y in I.carrier, ∫ z in I.carrier,
      leftPrimitiveTriangle (j + 1) x y z * f y) = leftIntegral I (j + 2) f x := by
    rw [leftIntegral, ite_eq_right (by omega : j + 2 ≠ 0)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem I.measurableSet_carrier] with y hy
    rw [integral_mul_const, integral_leftPrimitiveTriangle I j x y hx hy]
  exact hRight.symm.trans (hSwap.trans hLeft)

/-- An interior point has a larger interior cutoff, even with infinite endpoints. -/
theorem Interval.exists_gt_mem_carrier (I : Interval) (x : ℝ) (hx : x ∈ I.carrier) :
    ∃ b : ℝ, x < b ∧ b ∈ I.carrier := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (I.isOpen_carrier.mem_nhds hx)
  refine ⟨x + ε / 2, by linarith, hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith : 0 < ε / 2)]
  linarith

/-- The named Fubini/tail package is completely discharged by polynomial absolute moments. -/
theorem PolynomialWeightIntegrable.leftPrimitiveFubini {I : Interval} {f : ℝ → ℝ}
    (hMoments : PolynomialWeightIntegrable I f) : LeftPrimitiveFubini I f := by
  constructor
  · intro k x hx
    obtain ⟨b, hxb, hb⟩ := I.exists_gt_mem_carrier x hx
    refine ⟨b, hxb, ?_⟩
    cases k with
    | zero =>
      have hf : IntegrableOn f I.carrier volume := by simpa using hMoments 0
      simpa only [leftIntegral, ite_eq_left rfl] using! hf.mono_set inter_subset_left
    | succ j => exact hMoments.leftIntegral_tail j b hb
  · intro k x hx
    cases k with
    | zero => simp [leftIntegral]
    | succ j => exact hMoments.leftIntegral_succ_comp j x hx

/-- Moment and continuity hypotheses give the full derivative towers. -/
theorem leftPrimitiveDerivativeTower_of_moments (I : Interval) (f : ℝ → ℝ)
    (hMoments : PolynomialWeightIntegrable I f) (hCont : ContinuousOn f I.carrier) :
    LeftPrimitiveDerivativeTower I f :=
  leftPrimitiveDerivativeTower_of_Fubini I f hMoments.leftPrimitiveFubini hCont

/-- Finite-order regularity for the kernel sum from moment bounds
and local smoothness. -/
theorem contDiffAt_leftIntegral_of_moments (I : Interval) (f : ℝ → ℝ)
    (hMoments : PolynomialWeightIntegrable I f) (hSmooth : ContDiffOn ℝ ∞ f I.carrier)
    (k m : ℕ) (x : ℝ) (hx : x ∈ I.carrier) :
    ContDiffAt ℝ (m : ℕ) (leftIntegral I k f) x :=
  contDiffAt_leftIntegral_of_Fubini I f hMoments.leftPrimitiveFubini hSmooth k m x hx

/-- Kernel reduction with every primitive/Fubini regularity input discharged
by actual polynomial moments of the scalar densities. -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel_of_moments
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier)
    (hMoments : ∀ k ∈ Finset.Icc 1 (v.1.val + 1),
      PolynomialWeightIntegrable I (levelDensity p k t (particle x k))) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v :=
  reflectedBiorthogonalKernel_eq_reflectedKernel_of_Fubini
    p hRepresentation x hNodes t ht u v hu (fun k hk => (hMoments k hk).leftPrimitiveFubini)

/-- Lemma 3.3 supplies all real polynomial absolute moments of each actual density. -/
theorem ScalarTransitions.polynomialWeightIntegrable_density
    {I : Interval} {C₀ : Coefficients} (p : ScalarTransitions I C₀)
    (hDensity : PolynomialDensityAgreement I C₀ p) (t : ℝ) (ht : 0 < t)
    (x : ℝ) (hx : x ∈ I.carrier) : PolynomialWeightIntegrable I (p.density t x) := by
  intro d
  have hi := (hDensity (Polynomial.X ^ d) t ht x hx).1.re
  change IntegrableOn (fun y : ℝ =>
    ((p.density t x y : ℂ) * (Polynomial.X ^ d).eval (y : ℂ)).re) I.carrier volume at hi
  simpa [mul_comm, ← Complex.ofReal_pow] using hi

/-- After Lemma 3.3, the only remaining input to this source kernel reduction
is the separately named neighboring-density representation (62). -/
theorem reflectedBiorthogonalKernel_eq_reflectedKernel_of_densityAgreement
    {I : Interval} {C₀ : Coefficients} {N : ℕ}
    (p : LevelTransitions I C₀ N) (hRepresentation : ReflectedPsi62Representation p)
    (hDensity : ∀ a : Fin N,
      PolynomialDensityAgreement I (C₀.atLevel N (a.val + 1)) (p a))
    (x : Fin N → ℝ) (hNodes : ∀ a, x a ∈ I.carrier) (t : ℝ) (ht : 0 < t)
    (u v : Fin N × ℝ) (hu : u.2 ∈ I.carrier) :
    reflectedBiorthogonalKernel p x t u v = reflectedKernel p x t u v := by
  apply reflectedBiorthogonalKernel_eq_reflectedKernel_of_moments
    p hRepresentation x hNodes t ht u v hu
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkN : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
  have hx : particle x k ∈ I.carrier := by
    simp only [particle, dite_eq_left (And.intro hk0 hkN)]
    exact hNodes _
  simpa only [levelDensity, dite_eq_left (And.intro hk0 hkN)] using
    (p ⟨k - 1, by omega⟩).polynomialWeightIntegrable_density
      (hDensity ⟨k - 1, by omega⟩) t ht (particle x k) hx

end
end ExactSolIPS
