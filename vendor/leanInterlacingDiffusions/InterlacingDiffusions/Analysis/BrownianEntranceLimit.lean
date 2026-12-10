module

public import InterlacingDiffusions.Analysis.EntranceDensityLimit
public import InterlacingDiffusions.Analysis.BrownianTranslation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of strict Dyson starting laws to the coincident-start
entrance law used in §3.2. The polynomial limit uses Lemma 6.2. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace InterlacingDiffusions

/-- Real density of the positive-time Dyson transition on the ordered chamber. -/
def gaussianDysonDensity {n : ℕ} (v : ℝ≥0) (z y : Fin n → ℝ) : ℝ :=
  determinantKernel (fun a b => gaussianPDFReal a v b) z y * vandermonde y / vandermonde z

private theorem evaluationDeterminant_monomials {n : ℕ} (z : Fin n → ℝ) :
    evaluationDeterminant (fun j : Fin n => fun r => r ^ j.val) z = vandermonde z := by
  rfl

private theorem derivativeDeterminant_monomials (n : ℕ) (x : ℝ) :
    derivativeDeterminant (fun j : Fin n => fun r => r ^ j.val) x =
      coalescenceFactorials n := by
  have h := tendsto_evaluationDeterminant_div_vandermonde
    (g := fun j : Fin n => fun r => r ^ j.val) (x := x) (fun _ => by fun_prop)
  have he : (fun z : Fin n → ℝ =>
      evaluationDeterminant (fun j : Fin n => fun r => r ^ j.val) z / vandermonde z)
        =ᶠ[coalescingStarts n x] fun _ => (1 : ℝ) :=
    (eventually_coalescingStarts_strictMono x).mono fun z hz => by
      simp only [evaluationDeterminant_monomials, div_self (vandermonde_pos hz).ne']
  have hc : Tendsto (fun _ : Fin n → ℝ => (1 : ℝ)) (coalescingStarts n x) (𝓝 1) :=
    tendsto_const_nhds
  have h1 := tendsto_nhds_unique' (coalescingStarts_neBot n x) (h.congr' he) hc
  exact (div_eq_iff (coalescenceFactorials_pos n).ne').mp h1 |>.trans (one_mul _)

private theorem gaussianPDFReal_hasEntranceTaylor (v : ℝ≥0) (hv : v ≠ 0) (x y : ℝ) :
    HasEntranceTaylor (fun r => gaussianPDFReal r v)
      (fun r => Real.exp ((x ^ 2 - r ^ 2) / (2 * (v : ℝ))))
      (fun m y => y ^ m * ((m.factorial : ℝ) * (v : ℝ) ^ m)⁻¹) x y := by
  refine Eventually.of_forall fun r => ?_
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have he : HasSum (fun m : ℕ => (y ^ m * ((m.factorial : ℝ) * (v : ℝ) ^ m)⁻¹) *
      (r - x) ^ m) (Real.exp ((r - x) * y / (v : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    convert NormedSpace.expSeries_div_hasSum_exp ((r - x) * y / (v : ℝ)) using 1
    funext m
    rw [mul_inv, div_pow, mul_pow]
    ring
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq, ← Real.exp_add]
  have hnorm : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity))
  simp only [gaussianPDFReal, mul_div_mul_left _ _ hnorm, ← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- The exact full-line Dyson density tends pointwise to the known normalized
entrance density as the strict starts coalesce at any real point. -/
theorem tendsto_gaussianDysonDensity_coalescence {n : ℕ} (x : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    Tendsto (fun z => gaussianDysonDensity v z y) (coalescingStarts n x)
      (𝓝 (translatedBrownianEntranceDensity n x v y)) := by
  let h := fun j : Fin n => fun r : ℝ => r ^ j.val
  have hW : derivativeDeterminant h x ≠ 0 := by
    rw [derivativeDeterminant_monomials]
    exact (coalescenceFactorials_pos n).ne'
  have hh : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (h j) x := fun _ => by
    dsimp [h]
    fun_prop
  have hp (j : Fin n) : ContinuousAt (fun r => gaussianPDFReal r v (y j)) x := by
    unfold gaussianPDFReal
    fun_prop
  have he := lemma62_polynomial (t := (v : ℝ)) (rate := 0) hh hW hp
    (fun j => (gaussianPDFReal_pos x v (y j) hv).ne')
    (fun j => gaussianPDFReal_hasEntranceTaylor v hv x (y j)) (fun _ _ => rfl)
  rw [derivativeDeterminant_monomials] at he
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_self, zero_div,
    one_pow, div_self (coalescenceFactorials_pos n).ne', Finset.prod_inv_distrib] at he
  have hP (z : Fin n → ℝ) :
      evaluationDeterminant (fun j r => gaussianPDFReal r v (y j)) z =
        determinantKernel (fun a b => gaussianPDFReal a v b) z y := rfl
  convert he using 2
  · rename_i z
    unfold gaussianDysonDensity doobDeterminantDensity
    rw [evaluationDeterminant_monomials, evaluationDeterminant_monomials, hP]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    ring
  · unfold translatedBrownianEntranceDensity brownianEntranceNormalizer
    rw [evaluationDeterminant_monomials]
    ring

private theorem tendsto_l1_of_probabilityDensities {α β : Type*}
    [MeasurableSpace β] {μ : Measure β} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → β → ℝ} {f : β → ℝ}
    (hF : ∀ᶠ z in l, Integrable (F z) μ ∧ (∀ᵐ y ∂μ, 0 ≤ F z y) ∧ ∫ y, F z y ∂μ = 1)
    (hf : Integrable f μ) (hfpos : ∀ᵐ y ∂μ, 0 ≤ f y) (hfm : ∫ y, f y ∂μ = 1)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun z => F z y) l (𝓝 (f y))) :
    Tendsto (fun z => ∫ y, |F z y - f y| ∂μ) l (𝓝 0) := by
  have hmin : Tendsto (fun z => ∫ y, min (F z y) (f y) ∂μ) l (𝓝 1) := by
    rw [← hfm]
    apply tendsto_integral_filter_of_dominated_convergence f
    · exact hF.mono fun _ hz => (hz.1.inf hf).aestronglyMeasurable
    · exact hF.mono fun _ hz => (hz.2.1.and hfpos).mono fun y hy => by
        rw [Real.norm_of_nonneg (le_min hy.1 hy.2)]
        exact min_le_right _ _
    · exact hf
    · filter_upwards [hlim] with y hy
      have hc : Tendsto (fun _ : α => f y) l (𝓝 (f y)) := tendsto_const_nhds
      simpa only [min_self] using hy.min hc
  have hcalc : (fun z => (1 : ℝ) + 1 - 2 * ∫ y, min (F z y) (f y) ∂μ)
      =ᶠ[l] (fun z => ∫ y, |F z y - f y| ∂μ) := by
    filter_upwards [hF] with z hz
    have hminint : Integrable (fun y => min (F z y) (f y)) μ := hz.1.inf hf
    have hpoint (y) : |F z y - f y| = F z y + f y - 2 * min (F z y) (f y) := by
      by_cases h : F z y ≤ f y
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
        ring
      · have h' := le_of_not_ge h
        rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h']
        ring
    change _ = ∫ y, |F z y - f y| ∂μ
    simp_rw [hpoint]
    change _ = ∫ y, (F z + f) y - 2 * min (F z y) (f y) ∂μ
    rw [integral_sub (hz.1.add hf) (hminint.const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add hz.1 hf, integral_const_mul, hz.2.2, hfm]
  have ht : Tendsto (fun z => (1 : ℝ) + 1 - 2 * ∫ y, min (F z y) (f y) ∂μ)
      l (𝓝 ((1 : ℝ) + 1 - 2 * 1)) := tendsto_const_nhds.sub (hmin.const_mul 2)
  rw [show (1 : ℝ) + 1 - 2 * 1 = 0 by norm_num] at ht
  exact ht.congr' hcalc

/-- The normalized Dyson transition densities converge in (L^1) to the
coincident-start probability density. -/
theorem tendsto_gaussianDysonDensity_l1_coalescence {n : ℕ} (x : ℝ) (v : PositiveBrownianTime) :
    Tendsto (fun z => ∫ y in strictChamber n,
      |gaussianDysonDensity v.val z y - translatedBrownianEntranceDensity n x v.val y|)
      (coalescingStarts n x) (𝓝 0) := by
  let : (coalescingStarts n x).IsCountablyGenerated := by
    unfold coalescingStarts
    infer_instance
  have hv := v.property.ne'
  apply tendsto_l1_of_probabilityDensities
  · filter_upwards [eventually_coalescingStarts_strictMono (n := n) x] with z hz
    refine ⟨(integrableOn_gaussian_determinant_vandermonde z hv).div_const _, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
      exact div_nonneg (mul_nonneg (gaussian_determinant_nonneg z y v.val hz.monotone
        (show StrictMono y from hy).monotone) (vandermonde_pos hy).le) (vandermonde_pos hz).le
    · simp only [gaussianDysonDensity, integral_div,
        integral_gaussian_determinant_vandermonde z hv, div_self (vandermonde_pos hz).ne']
  · exact (integrable_translatedBrownianEntranceDensity n x v).integrableOn
  · exact Eventually.of_forall (translatedBrownianEntranceDensity_nonneg n x v)
  · exact integral_translatedBrownianEntranceDensity_real n x v
  · exact Eventually.of_forall (tendsto_gaussianDysonDensity_coalescence x hv)

private theorem gaussianDysonDensity_nonneg {n : ℕ} (v : ℝ≥0) (z y : StrictY n) :
    0 ≤ gaussianDysonDensity v z.val y.val :=
  div_nonneg (mul_nonneg (gaussian_determinant_nonneg _ _ v z.property.monotone
    y.property.monotone) (vandermonde_pos y.property).le) (vandermonde_pos z.property).le

/-- The strict Dyson transition row has the real density used in the
coalescence theorem. -/
theorem gaussianDyson_eq_withDensity {n : ℕ} (v : PositiveBrownianTime) (z : StrictY n) :
    gaussianDyson n v.val z = (chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (gaussianDysonDensity v.val z.val y.val)) := by
  have hV := measurable_chamberVandermonde n
  have hm := (measurable_gaussianKMPositive_density n v.val).mul
    ((hV.comp measurable_snd).div (hV.comp measurable_fst))
  rw [gaussianDyson_eq_densityKernel n v.property.ne', densityKernel_apply _ hm]
  congr 1
  funext y
  rw [gaussianDysonDensity, ENNReal.ofReal_div_of_pos (vandermonde_pos z.property),
    ENNReal.ofReal_mul (gaussian_determinant_nonneg _ _ _ z.property.monotone y.property.monotone),
    mul_div_assoc]
  rfl

/-- A bounded Borel test against the probability kernels is controlled by the
actual (L^1) distance between their chamber densities. -/
theorem abs_integral_gaussianDyson_sub_entrance_le {n : ℕ} (x : ℝ)
    (v : PositiveBrownianTime) (z : StrictY n) {f : StrictY n → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    |(∫ y, f y ∂gaussianDyson n v.val z) -
      ∫ y, f y ∂translatedBrownianEntranceMeasure n x v| ≤ C *
      ∫ y in strictChamber n,
        |gaussianDysonDensity v.val z.val y - translatedBrownianEntranceDensity n x v.val y| := by
  let μ := chamberVolume n
  let d (y : StrictY n) := gaussianDysonDensity v.val z.val y.val
  let e (y : StrictY n) := translatedBrownianEntranceDensity n x v.val y.val
  have hd : Integrable d μ := integrable_chamberVolume
    ((integrableOn_gaussian_determinant_vandermonde z.val v.property.ne').div_const _)
  have he : Integrable e μ := integrable_chamberVolume
    (integrable_translatedBrownianEntranceDensity n x v).integrableOn
  have htest {b : StrictY n → ℝ} (hb : Integrable b μ) :
      Integrable (fun y => b y * f y) μ := by
    refine (hb.norm.const_mul C).mono' (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  have hmass (b : StrictY n → ℝ) (hb : Integrable b μ) (hbp : ∀ y, 0 ≤ b y) :
      (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (b y))) = ∫ y, b y * f y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hb.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [ENNReal.toReal_ofReal (hbp y), smul_eq_mul]
  rw [gaussianDyson_eq_withDensity v z, translatedBrownianEntranceMeasure_eq_density,
    hmass d hd (gaussianDysonDensity_nonneg v.val z),
    hmass e he (fun y => translatedBrownianEntranceDensity_nonneg n x v y.val),
    ← integral_sub (htest hd) (htest he), ← integral_const_mul]
  rw [← integral_chamberVolume n (fun y =>
    C * |gaussianDysonDensity v.val z.val y - translatedBrownianEntranceDensity n x v.val y|)]
  have hb : ∀ᵐ y ∂μ, ‖d y * f y - e y * f y‖ ≤ C * |(d - e) y| :=
    Eventually.of_forall fun y => by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    norm_integral_le_of_norm_le ((hd.sub he).abs.const_mul C) hb

/-- The actual Dyson kernels converge against every bounded Borel test. -/
theorem tendsto_integral_gaussianDyson_coalescence {α : Type*} {l : Filter α}
    {n : ℕ} (x : ℝ) (v : PositiveBrownianTime) (z : α → StrictY n)
    (hz : Tendsto (fun a => (z a).val) l (𝓝 (fun _ => x))) {f : StrictY n → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun a => ∫ y, f y ∂gaussianDyson n v.val (z a)) l
      (𝓝 (∫ y, f y ∂translatedBrownianEntranceMeasure n x v)) := by
  have hstart : Tendsto (fun a => (z a).val) l (coalescingStarts n x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall fun a => (z a).property⟩
  have hlimit := ((tendsto_gaussianDysonDensity_l1_coalescence x v).comp hstart).const_mul C
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using hlimit))
  intro a
  rw [Real.dist_eq]
  exact abs_integral_gaussianDyson_sub_entrance_le x v (z a) hf hC

end InterlacingDiffusions
