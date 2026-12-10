module

public import ExactSolIPS.Model
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Scale/speed calculations for (19), normalized at the interior anchor `1`.
The source generator is `2x ∂² + θ ∂`: speed therefore contains the
factor `1/2`, including the critical dimension `θ = 2`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ENNReal NNReal

namespace ExactSolIPS
noncomputable section

@[simp] theorem bessel_a (θ x : ℝ) : (bessel θ).a x = 2 * x := by
  simp [bessel, Coefficients.a]

@[simp] theorem bessel_b (θ x : ℝ) : (bessel θ).b x = θ := by
  simp [bessel, Coefficients.b]

/-- The logarithmic integral fixing the scale normalization at `1`. -/
theorem bessel_drift_scale_integral (θ x : ℝ) (hx : 0 < x) :
    (∫ y in (1 : ℝ)..x, (bessel θ).b y / (bessel θ).a y) =
      θ / 2 * Real.log x := by
  have heq : (fun y : ℝ => (bessel θ).b y / (bessel θ).a y) =
      fun y => θ / 2 * y⁻¹ := by
    funext y
    simp only [bessel_a, bessel_b]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hx]
  simp

/-- Exact scale density for every real dimension on the positive interior. -/
theorem bessel_scaleDensity (θ x : ℝ) (hx : 0 < x) :
    scaleDensity (bessel θ) 1 x = x ^ (-(θ / 2)) := by
  rw [scaleDensity, bessel_drift_scale_integral θ x hx, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- Exact speed density for the source normalization `a(x)=2x`. -/
theorem bessel_speedDensity (θ x : ℝ) (hx : 0 < x) :
    speedDensity (bessel θ) 1 x = (1 / 2 : ℝ) * x ^ (θ / 2 - 1) := by
  rw [speedDensity, bessel_a, bessel_scaleDensity θ x hx,
    Real.rpow_neg hx.le, Real.rpow_sub hx, Real.rpow_one]
  have hp : x ^ (θ / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
  field_simp

@[simp] theorem bessel_scaleDensity_two (x : ℝ) (hx : 0 < x) :
    scaleDensity (bessel 2) 1 x = x⁻¹ := by
  rw [bessel_scaleDensity 2 x hx]
  norm_num [Real.rpow_neg_one]

@[simp] theorem bessel_speedDensity_two (x : ℝ) (hx : 0 < x) :
    speedDensity (bessel 2) 1 x = (1 / 2 : ℝ) := by
  rw [bessel_speedDensity 2 x hx]
  norm_num

/-- The scalar source generator stays positive at every interior point. -/
theorem bessel_diffusion_positive (θ x : ℝ) (hx : 0 < x) : 0 < (bessel θ).a x := by
  rw [bessel_a]
  positivity

/-- The standing scalar dimensions at the different particle levels are
`θ+2(N-k)`, preserving the same diffusion coefficient `2x`. -/
theorem bessel_atLevel (θ : ℝ) (N k : ℕ) :
    (bessel θ).atLevel N k = bessel (θ + 2 * ((N : ℝ) - k)) := by
  unfold bessel Coefficients.atLevel
  dsimp
  congr 1 <;> ring

/-- Every source level retains the critical threshold when `θ≥2`. -/
theorem bessel_level_dimension_ge_two (θ : ℝ) (hθ : 2 ≤ θ) {N k : ℕ} (hk : k ≤ N) :
    2 ≤ θ + 2 * ((N : ℝ) - k) := by
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast hk
  linarith

/-- Oriented speed primitive on the positive interior. -/
theorem bessel_speedDensity_integral (θ x : ℝ) (hθ : 0 < θ) (hx : 0 < x) :
    (∫ y in (1 : ℝ)..x, speedDensity (bessel θ) 1 y) =
      (x ^ (θ / 2) - 1) / θ := by
  have heq : (∫ y in (1 : ℝ)..x, speedDensity (bessel θ) 1 y) =
      ∫ y in (1 : ℝ)..x, (1 / 2 : ℝ) * y ^ (θ / 2 - 1) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact bessel_speedDensity θ y (lt_of_lt_of_le (lt_min zero_lt_one hx) hy.1)
  rw [heq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < θ / 2 - 1))]
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  simp only [sub_add_cancel, Real.one_rpow]
  field_simp

/-- Oriented scale primitive away from the critical dimension. -/
theorem bessel_scaleDensity_integral (θ x : ℝ) (hθ : θ ≠ 2) (hx : 0 < x) :
    (∫ y in (1 : ℝ)..x, scaleDensity (bessel θ) 1 y) =
      (x ^ (1 - θ / 2) - 1) / (1 - θ / 2) := by
  have heq : (∫ y in (1 : ℝ)..x, scaleDensity (bessel θ) 1 y) =
      ∫ y in (1 : ℝ)..x, y ^ (-(θ / 2)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact bessel_scaleDensity θ y (lt_of_lt_of_le (lt_min zero_lt_one hx) hy.1)
  rw [heq, integral_rpow (Or.inr ⟨by intro h; apply hθ; linarith,
    notMem_uIcc_of_lt zero_lt_one hx⟩)]
  rw [show -(θ / 2) + 1 = 1 - θ / 2 by ring, Real.one_rpow]

/-- The logarithmic scale primitive at the critical dimension is retained
explicitly; it is not obtained by dividing by the vanishing exponent. -/
theorem bessel_scaleDensity_integral_two (x : ℝ) (hx : 0 < x) :
    (∫ y in (1 : ℝ)..x, scaleDensity (bessel 2) 1 y) = Real.log x := by
  have heq : (∫ y in (1 : ℝ)..x, scaleDensity (bessel 2) 1 y) =
      ∫ y in (1 : ℝ)..x, y⁻¹ := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact bessel_scaleDensity_two y (lt_of_lt_of_le (lt_min zero_lt_one hx) hy.1)
  rw [heq, integral_inv_of_pos zero_lt_one hx, div_one]

@[simp] theorem positiveHalfLine_mem_iff {x : ℝ} : x ∈ positiveHalfLine.carrier ↔ 0 < x := by
  simp [Interval.carrier, positiveHalfLine]

/-- Literal Feller lower-side integration domain at anchor `1`. -/
theorem positiveHalfLine_lower_one :
    positiveHalfLine.carrier ∩ End.lower.side 1 = Ioc (0 : ℝ) 1 := by
  ext x
  simp only [mem_inter_iff, positiveHalfLine_mem_iff, End.side, mem_Iic, mem_Ioc]

/-- Critical accessibility integrand on the full lower side. -/
theorem bessel_fellerSigma_integrand_two (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    scaleDensity (bessel 2) 1 z * |∫ y in (1 : ℝ)..z, speedDensity (bessel 2) 1 y| =
      (1 - z) / (2 * z) := by
  rw [bessel_scaleDensity_two z hz, bessel_speedDensity_integral 2 z (by norm_num) hz]
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rw [abs_of_nonpos (by linarith : (z - 1) / 2 ≤ 0)]
  ring

/-- Critical entrance integrand: its logarithmic singularity is integrable. -/
theorem bessel_fellerN_integrand_two (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    speedDensity (bessel 2) 1 z * |∫ y in (1 : ℝ)..z, scaleDensity (bessel 2) 1 y| =
      -(Real.log z) / 2 := by
  rw [bessel_speedDensity_two z hz, bessel_scaleDensity_integral_two z hz,
    abs_of_nonpos (Real.log_nonpos hz.le hz1)]
  ring


/-- Exact critical accessibility test at the lower endpoint. -/
theorem bessel_fellerSigma_lower_two :
    fellerSigma positiveHalfLine (bessel 2) 1 .lower =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - z) / (2 * z)) := by
  unfold fellerSigma
  rw [positiveHalfLine_lower_one]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  rw [bessel_fellerSigma_integrand_two z hz.1 hz.2]

/-- Exact critical entrance test at the lower endpoint. -/
theorem bessel_fellerN_lower_two :
    fellerN positiveHalfLine (bessel 2) 1 .lower =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (-(Real.log z) / 2) := by
  unfold fellerN
  rw [positiveHalfLine_lower_one]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  rw [bessel_fellerN_integrand_two z hz.1 hz.2]

/-- At the critical dimension the lower entrance integral is finite,
including the logarithmic case excluded by a noncritical power denominator. -/
theorem bessel_fellerN_lower_two_lt_top :
    fellerN positiveHalfLine (bessel 2) 1 .lower < ⊤ := by
  rw [bessel_fellerN_lower_two]
  have hlog : IntegrableOn Real.log (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).1
  exact (hlog.neg.div_const 2).lintegral_lt_top

/-- At the critical dimension the lower endpoint is inaccessible: the
accessibility integrand contains the nonintegrable reciprocal singularity. -/
theorem bessel_fellerSigma_lower_two_eq_top :
    fellerSigma positiveHalfLine (bessel 2) 1 .lower = ⊤ := by
  rw [bessel_fellerSigma_lower_two]
  by_contra hfinite
  let g : ℝ → ℝ := fun z => (1 - z) / (2 * z)
  have hgMeas : Measurable g := by unfold g; fun_prop
  have hgNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact div_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg (by norm_num) hz.1.le)
  have hg : IntegrableOn g (Ioc (0 : ℝ) 1) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hgMeas.aestronglyMeasurable hgNonneg).mp hfinite
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) volume := integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hinv : IntegrableOn (fun z : ℝ => z⁻¹) (Ioc (0 : ℝ) 1) volume := by
    have hsum : IntegrableOn (fun z => 2 * g z + 1) (Ioc (0 : ℝ) 1) volume :=
      (hg.const_mul 2).add hone
    apply hsum.congr_fun _ measurableSet_Ioc
    intro z hz
    change 2 * ((1 - z) / (2 * z)) + 1 = z⁻¹
    field_simp [ne_of_gt hz.1]
    ring
  have hrpow : IntegrableOn (fun z : ℝ => z ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    simpa only [Real.rpow_neg_one] using! hinv.mono_set Ioo_subset_Ioc_self
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hrpow
  norm_num at h

/-- The origin is an entrance boundary for critical BESQ(2), in the exact
Definition 1.1 Feller tests at anchor `1`. -/
theorem bessel_two_lower_isEntrance : IsEntrance positiveHalfLine (bessel 2) 1 .lower :=
  ⟨bessel_fellerSigma_lower_two_eq_top, bessel_fellerN_lower_two_lt_top⟩


/-- Noncritical lower accessibility integrand, with the true source speed
normalization and no asymptotic equivalence substituted for equality. -/
theorem bessel_fellerSigma_integrand_lower (θ z : ℝ) (hθ : 2 ≤ θ)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    scaleDensity (bessel θ) 1 z * |∫ y in (1 : ℝ)..z, speedDensity (bessel θ) 1 y| =
      (z ^ (-(θ / 2)) - 1) / θ := by
  have hθpos : 0 < θ := by linarith
  have hp : z ^ (θ / 2) ≤ 1 := Real.rpow_le_one hz.le hz1 (by linarith)
  rw [bessel_scaleDensity θ z hz, bessel_speedDensity_integral θ z hθpos hz,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hθpos.le), Real.rpow_neg hz.le]
  have hpow : z ^ (θ / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hz _)
  field_simp
  ring

/-- Above the critical dimension the lower entrance integrand has a
bounded continuous power form, hence no logarithmic limiting argument. -/
theorem bessel_fellerN_integrand_lower (θ z : ℝ) (hθ : 2 < θ)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    speedDensity (bessel θ) 1 z * |∫ y in (1 : ℝ)..z, scaleDensity (bessel θ) 1 y| =
      (1 - z ^ (θ / 2 - 1)) / (θ - 2) := by
  have hExp : 1 - θ / 2 < 0 := by linarith
  have hp : 1 ≤ z ^ (1 - θ / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz1 hExp.le
  rw [bessel_speedDensity θ z hz,
    bessel_scaleDensity_integral θ z (ne_of_gt hθ) hz,
    abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by linarith) hExp.le)]
  have hmul : z ^ (θ / 2 - 1) * z ^ (1 - θ / 2) = 1 := by
    rw [← Real.rpow_add hz, show (θ / 2 - 1) + (1 - θ / 2) = 0 by ring, Real.rpow_zero]
  have hden : θ - 2 ≠ 0 := by linarith
  have hden' : 1 - θ / 2 ≠ 0 := ne_of_lt hExp
  have halg (q r : ℝ) (hm : q * r = 1) :
      (1 / 2 * q) * -((r - 1) / (1 - θ / 2)) = (1 - q) / (θ - 2) := by
    rw [show 1 - θ / 2 = -(θ - 2) / 2 by ring]
    field_simp
    nlinarith [hm]
  exact halg _ _ hmul

/-- Lower entrance integral is finite above the critical dimension. -/
theorem bessel_fellerN_lower_lt_top (θ : ℝ) (hθ : 2 < θ) :
    fellerN positiveHalfLine (bessel θ) 1 .lower < ⊤ := by
  have heq : fellerN positiveHalfLine (bessel θ) 1 .lower =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - z ^ (θ / 2 - 1)) / (θ - 2)) := by
    unfold fellerN
    rw [positiveHalfLine_lower_one]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro z hz
    dsimp only
    rw [bessel_fellerN_integrand_lower θ z hθ hz.1 hz.2]
  rw [heq]
  have hp : IntegrableOn (fun z : ℝ => z ^ (θ / 2 - 1)) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < θ / 2 - 1)
      (a := 0) (b := 1)).1
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact ((hc.sub hp).div_const (θ - 2)).lintegral_lt_top

/-- Lower accessibility is infinite for all dimensions at or above two. -/
theorem bessel_fellerSigma_lower_eq_top (θ : ℝ) (hθ : 2 ≤ θ) :
    fellerSigma positiveHalfLine (bessel θ) 1 .lower = ⊤ := by
  have heq : fellerSigma positiveHalfLine (bessel θ) 1 .lower =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal ((z ^ (-(θ / 2)) - 1) / θ) := by
    unfold fellerSigma
    rw [positiveHalfLine_lower_one]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro z hz
    dsimp only
    rw [bessel_fellerSigma_integrand_lower θ z hθ hz.1 hz.2]
  rw [heq]
  by_contra hfinite
  let g : ℝ → ℝ := fun z => (z ^ (-(θ / 2)) - 1) / θ
  have hgMeas : Measurable g := by unfold g; fun_prop
  have hgNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    apply div_nonneg _ (by linarith)
    exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2 (by linarith))
  have hg : IntegrableOn g (Ioc (0 : ℝ) 1) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hgMeas.aestronglyMeasurable hgNonneg).mp hfinite
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hp : IntegrableOn (fun z : ℝ => z ^ (-(θ / 2))) (Ioc (0 : ℝ) 1) volume := by
    have hsum : IntegrableOn (fun z => θ * g z + 1) (Ioc (0 : ℝ) 1) volume :=
      (hg.const_mul θ).add hc
    apply hsum.congr_fun _ measurableSet_Ioc
    intro z hz
    dsimp only [g]
    have hθ0 : θ ≠ 0 := by linarith
    field_simp
    ring
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp
    (hp.mono_set Ioo_subset_Ioc_self)
  linarith

/-- The origin is an entrance boundary for every source BESQ dimension
`θ≥2`, including the separately verified critical logarithmic case. -/
theorem bessel_lower_isEntrance (θ : ℝ) (hθ : 2 ≤ θ) :
    IsEntrance positiveHalfLine (bessel θ) 1 .lower := by
  refine ⟨bessel_fellerSigma_lower_eq_top θ hθ, ?_⟩
  rcases eq_or_lt_of_le hθ with h | h
  · subst θ
    exact bessel_fellerN_lower_two_lt_top
  · exact bessel_fellerN_lower_lt_top θ h


/-- Literal upper-side domain for the source positive half line. -/
theorem positiveHalfLine_upper_one :
    positiveHalfLine.carrier ∩ End.upper.side 1 = Ici (1 : ℝ) := by
  ext z
  simp only [mem_inter_iff, positiveHalfLine_mem_iff, End.side, mem_Ici]
  exact ⟨And.right, fun hz => ⟨by linarith, hz⟩⟩

theorem bessel_fellerSigma_integrand_upper (θ z : ℝ) (hθ : 2 ≤ θ) (hz1 : 1 ≤ z) :
    scaleDensity (bessel θ) 1 z * |∫ y in (1 : ℝ)..z, speedDensity (bessel θ) 1 y| =
      (1 - z ^ (-(θ / 2))) / θ := by
  have hz : 0 < z := by linarith
  have hθpos : 0 < θ := by linarith
  have hp : 1 ≤ z ^ (θ / 2) := Real.one_le_rpow hz1 (by linarith)
  rw [bessel_scaleDensity θ z hz, bessel_speedDensity_integral θ z hθpos hz,
    abs_of_nonneg (div_nonneg (by linarith) hθpos.le)]
  simp only [Real.rpow_neg hz.le]
  have hpow : z ^ (θ / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hz _)
  field_simp

theorem bessel_fellerN_integrand_upper (θ z : ℝ) (hθ : 2 < θ) (hz1 : 1 ≤ z) :
    speedDensity (bessel θ) 1 z * |∫ y in (1 : ℝ)..z, scaleDensity (bessel θ) 1 y| =
      (z ^ (θ / 2 - 1) - 1) / (θ - 2) := by
  have hz : 0 < z := by linarith
  have hExp : 1 - θ / 2 < 0 := by linarith
  have hp : z ^ (1 - θ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 hExp.le
  rw [bessel_speedDensity θ z hz, bessel_scaleDensity_integral θ z (ne_of_gt hθ) hz,
    abs_of_nonneg (div_nonneg_of_nonpos (by linarith) hExp.le)]
  have hmul : z ^ (θ / 2 - 1) * z ^ (1 - θ / 2) = 1 := by
    rw [← Real.rpow_add hz, show (θ / 2 - 1) + (1 - θ / 2) = 0 by ring, Real.rpow_zero]
  have hden : θ - 2 ≠ 0 := by linarith
  have halg (q r : ℝ) (hm : q * r = 1) :
      (1 / 2 * q) * ((r - 1) / (1 - θ / 2)) = (q - 1) / (θ - 2) := by
    rw [show 1 - θ / 2 = -(θ - 2) / 2 by ring]
    field_simp
    nlinarith [hm]
  exact halg _ _ hmul

/-- A strictly positive lower bound on an infinite upper tail forces
infinite Feller integral; no measurability premise is needed for monotonicity. -/
theorem lintegral_upper_eq_top_of_pos_bound (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ z ∈ Ioi (2 : ℝ), c ≤ f z) :
    (∫⁻ z in Ici (1 : ℝ), ENNReal.ofReal (f z)) = ⊤ := by
  apply top_unique
  have hconst : (∫⁻ _z : ℝ in Ioi (2 : ℝ), ENNReal.ofReal c) = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  rw [← hconst]
  exact (setLIntegral_mono' measurableSet_Ioi (fun z hz => ENNReal.ofReal_le_ofReal (hbound z hz))).trans
    (lintegral_mono_set (fun z hz => by change (2 : ℝ) < z at hz; change (1 : ℝ) ≤ z; linarith))

/-- The upper endpoint has infinite accessibility integral for every θ≥2. -/
theorem bessel_fellerSigma_upper_eq_top (θ : ℝ) (hθ : 2 ≤ θ) :
    fellerSigma positiveHalfLine (bessel θ) 1 .upper = ⊤ := by
  unfold fellerSigma
  rw [positiveHalfLine_upper_one]
  have hθpos : 0 < θ := by linarith
  apply lintegral_upper_eq_top_of_pos_bound _ ((1 - (2 : ℝ) ^ (-(θ / 2))) / θ)
  · apply div_pos _ hθpos
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  · intro z hz
    rw [bessel_fellerSigma_integrand_upper θ z hθ (by have := hz; change (2 : ℝ) < z at this; linarith)]
    apply div_le_div_of_nonneg_right _ hθpos.le
    have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (le_of_lt hz) (by linarith : -(θ / 2) ≤ 0)
    linarith

/-- The upper entrance integral is infinite above the critical dimension. -/
theorem bessel_fellerN_upper_eq_top_of_gt (θ : ℝ) (hθ : 2 < θ) :
    fellerN positiveHalfLine (bessel θ) 1 .upper = ⊤ := by
  unfold fellerN
  rw [positiveHalfLine_upper_one]
  apply lintegral_upper_eq_top_of_pos_bound _ (((2 : ℝ) ^ (θ / 2 - 1) - 1) / (θ - 2))
  · apply div_pos _ (by linarith)
    exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  · intro z hz
    rw [bessel_fellerN_integrand_upper θ z hθ (by have := hz; change (2 : ℝ) < z at this; linarith)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hz) (by linarith : 0 ≤ θ / 2 - 1)
    linarith

/-- Critical upper entrance divergence uses the exact logarithm. -/
theorem bessel_fellerN_upper_two_eq_top :
    fellerN positiveHalfLine (bessel 2) 1 .upper = ⊤ := by
  unfold fellerN
  rw [positiveHalfLine_upper_one]
  apply lintegral_upper_eq_top_of_pos_bound _ (Real.log 2 / 2)
  · exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  · intro z hz
    have hz1 : 1 ≤ z := by change (2 : ℝ) < z at hz; linarith
    have hz0 : 0 < z := by linarith
    rw [bessel_speedDensity_two z hz0, bessel_scaleDensity_integral_two z hz0,
      abs_of_nonneg (Real.log_nonneg hz1)]
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_of_lt hz)
    linarith

/-- Infinity is natural for every dimension θ≥2, in the literal standing
definition (both Feller tests are infinite). -/
theorem bessel_upper_isNatural (θ : ℝ) (hθ : 2 ≤ θ) :
    IsNatural positiveHalfLine (bessel θ) 1 .upper := by
  refine ⟨bessel_fellerSigma_upper_eq_top θ hθ, ?_⟩
  rcases eq_or_lt_of_le hθ with h | h
  · subst θ
    exact bessel_fellerN_upper_two_eq_top
  · exact bessel_fellerN_upper_eq_top_of_gt θ h

/-- Equation (19) satisfies Definition 1.1 for every finite system and
θ≥2, at the common interior anchor `1`, including critical source levels. -/
theorem bessel_standing (θ : ℝ) (hθ : 2 ≤ θ) (N : ℕ) :
    Standing positiveHalfLine (bessel θ) N := by
  constructor
  · intro x hx
    exact bessel_diffusion_positive θ x (positiveHalfLine_mem_iff.mp hx)
  · refine ⟨1, positiveHalfLine_mem_iff.mpr zero_lt_one, ?_⟩
    intro i e
    rw [bessel_atLevel]
    have hdim := bessel_level_dimension_ge_two θ hθ (show i.val + 1 ≤ N by have := i.isLt; omega)
    cases e with
    | lower => exact Or.inr (bessel_lower_isEntrance _ hdim)
    | upper => exact Or.inl (bessel_upper_isNatural _ hdim)


end
end ExactSolIPS
