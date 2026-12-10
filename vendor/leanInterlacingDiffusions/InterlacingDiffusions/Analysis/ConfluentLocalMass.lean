module

public import InterlacingDiffusions.Analysis.EntranceDensityLimit
public import InterlacingDiffusions.Analysis.KarlinMcGregor

/-! Localized normalization of the confluent determinant via scalar
short-time jet integrals and ordered Andréief. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

/-- The real confluent Doob density tested with a product cutoff. -/
def localizedConfluentDoobWeight {n : ℕ} (p : ℝ → ℝ → ℝ)
    (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ) (rate t x : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∏ j, χ (y j)) * (Real.exp (-rate*t) * evaluationDeterminant h y *
    (derivativeDeterminant (fun j r => p r (y j)) x / derivativeDeterminant h x))

/-- Product-cutoff mass is the determinant of scalar jet integrals. -/
theorem integral_localizedConfluentDoobWeight {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (p : ℝ → ℝ → ℝ)
    (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ) (rate t x : ℝ)
    (hInt : ∀ i j : Fin n, Integrable
      (fun y => (χ y * iteratedDeriv i.val (fun r => p r y) x) * h j y) μ) :
    (∫ y in strictChamber n, localizedConfluentDoobWeight p h χ rate t x y
      ∂Measure.pi (fun _ : Fin n => μ)) =
      (Real.exp (-rate*t) / derivativeDeterminant h x) *
        (Matrix.of (fun i j : Fin n => ∫ y,
          (χ y * iteratedDeriv i.val (fun r => p r y) x) * h j y ∂μ)).det := by
  let F (i : Fin n) (y : ℝ) := χ y * iteratedDeriv i.val (fun r => p r y) x
  have hPoint (y : Fin n → ℝ) : localizedConfluentDoobWeight p h χ rate t x y =
      (Real.exp (-rate*t) / derivativeDeterminant h x) *
        ((Matrix.of (fun i j => F i (y j))).det * (Matrix.of (fun i j => h i (y j))).det) := by
    have hDet : (Matrix.of (fun i j => F i (y j))).det =
        (∏ j, χ (y j)) * derivativeDeterminant (fun j r => p r (y j)) x :=
      Matrix.det_mul_row (fun j => χ (y j)) (Matrix.of (fun i j : Fin n => iteratedDeriv i.val (fun r => p r (y j)) x))
    have hH : (Matrix.of (fun i j => h i (y j))).det = evaluationDeterminant h y :=
      Matrix.det_transpose (Matrix.of (fun i j => h j (y i)))
    rw [localizedConfluentDoobWeight,hDet,hH]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul,integral_ordered_andreief μ F h hInt]

/-- Convergence of localized scalar jet actions to the jets of the input
functions gives unit mass for the tested confluent determinant. -/
theorem tendsto_integral_localizedConfluentDoobWeight {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (p : ℝ≥0 → ℝ → ℝ → ℝ)
    (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ) (rate x : ℝ) (hW : derivativeDeterminant h x ≠ 0)
    (hInt : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ i j : Fin n, Integrable
      (fun y => (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y) μ)
    (hJet : ∀ i j : Fin n, Tendsto (fun t : ℝ≥0 => ∫ y,
        (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y ∂μ)
      (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i.val (h j) x))) :
    Tendsto (fun t : ℝ≥0 => ∫ y in strictChamber n,
      localizedConfluentDoobWeight (p t) h χ rate t x y ∂Measure.pi (fun _ : Fin n => μ))
        (𝓝[Ioi 0] 0) (𝓝 1) := by
  let G (t : ℝ≥0) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j =>
    ∫ y, (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y ∂μ)
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => iteratedDeriv i.val (h j) x)
  have hG : Tendsto G (𝓝[Ioi 0] 0) (𝓝 H) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hJet i)
  have hDet : Tendsto (fun t => (G t).det) (𝓝[Ioi 0] 0) (𝓝 (derivativeDeterminant h x)) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hG
  have hE : Tendsto (fun t : ℝ≥0 => Real.exp (-rate*(t : ℝ))) (𝓝[Ioi 0] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ≥0 => Real.exp (-rate*(t : ℝ))) := by fun_prop
    simpa only [NNReal.coe_zero,mul_zero,Real.exp_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hProd := (hE.div_const (derivativeDeterminant h x)).mul hDet
  rw [div_mul_cancel₀ _ hW] at hProd
  refine hProd.congr' ?_
  filter_upwards [hInt] with t ht
  exact (integral_localizedConfluentDoobWeight μ (p t) h χ rate t x ht).symm

/-- A localized integral tending to one forces any larger candidate event
mass bounded by one to tend to one as well. -/
theorem tendsto_event_mass_one_of_localizedConfluentDoobWeight {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (p : ℝ≥0 → ℝ → ℝ → ℝ)
    (h : Fin n → ℝ → ℝ) (χ : ℝ → ℝ) (rate x : ℝ) (hW : derivativeDeterminant h x ≠ 0)
    (hInt : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ i j : Fin n, Integrable
      (fun y => (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y) μ)
    (hJet : ∀ i j : Fin n, Tendsto (fun t : ℝ≥0 => ∫ y,
        (χ y * iteratedDeriv i.val (fun r => p t r y) x) * h j y ∂μ)
      (𝓝[Ioi 0] 0) (𝓝 (iteratedDeriv i.val (h j) x)))
    {A : Type*} [MeasurableSpace A] (ν : ℝ≥0 → Measure A) (E : Set A)
    (hSub : ∀ t > 0, ν t univ ≤ 1)
    (hDom : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0,
      ENNReal.ofReal (∫ y in strictChamber n, localizedConfluentDoobWeight (p t) h χ rate t x y
        ∂Measure.pi (fun _ : Fin n => μ)) ≤ ν t E) :
    Tendsto (fun t => ν t E) (𝓝[Ioi 0] 0) (𝓝 1) := by
  have hLim := tendsto_integral_localizedConfluentDoobWeight μ p h χ rate x hW hInt hJet
  have hLower := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim
  simp only [ENNReal.ofReal_one] at hLower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hDom
  exact (show ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, t ∈ Ioi 0 from self_mem_nhdsWithin).mono fun t ht =>
    (measure_mono (subset_univ E)).trans (hSub t ht)

end InterlacingDiffusions
