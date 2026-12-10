import VandermondeGapControlConsumer
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

private theorem occupied_lintegral_le_of_exhaustion
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : E → ℝ≥0∞) (D : Set E) (Dₙ : ℕ → Set E)
    (hMono : Monotone Dₙ) (hCover : (⋃ n, Dₙ n) =ᵐ[μ] D)
    (B : ℝ≥0∞) (hBound : ∀ n, (∫⁻ z in Dₙ n, g z ∂μ) ≤ B) :
    (∫⁻ z in D, g z ∂μ) ≤ B := by
  rw [← Measure.restrict_congr_set hCover, setLIntegral_iUnion_of_directed g hMono.directed_le]
  exact iSup_le hBound

/-- Bounded expectations on two successive countable exhaustions give a
genuine integrable occupation on the full restricted measure. -/
theorem occupation_integrable_of_double_exhaustion
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (g : E → ℝ)
    (hg : Measurable g) (D : Set E) (Dₙ : ℕ → Set E) (Dₙₘ : ℕ → ℕ → Set E)
    (hNonneg : 0 ≤ᵐ[μ.restrict D] g)
    (hMono : Monotone Dₙ) (hCover : (⋃ n, Dₙ n) =ᵐ[μ] D)
    (hMono' : ∀ n, Monotone (Dₙₘ n)) (hCover' : ∀ n, (⋃ m, Dₙₘ n m) =ᵐ[μ] Dₙ n)
    (B : ℝ≥0∞) (hFinite : B < ⊤)
    (hBound : ∀ n m, (∫⁻ z in Dₙₘ n m, ENNReal.ofReal (g z) ∂μ) ≤ B) :
    IntegrableOn g D μ ∧ (∫⁻ z in D, ENNReal.ofReal (g z) ∂μ) ≤ B := by
  have h := occupied_lintegral_le_of_exhaustion μ (fun z => ENNReal.ofReal (g z))
    D Dₙ hMono hCover B fun n =>
      occupied_lintegral_le_of_exhaustion μ (fun z => ENNReal.ofReal (g z))
        (Dₙ n) (Dₙₘ n) (hMono' n) (hCover' n) B (hBound n)
  exact ⟨⟨hg.stronglyMeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hNonneg).2 (h.trans_lt hFinite)⟩,h⟩

/-- A bound on the stopped test increment and a lower bound on the bare
generator bound the occupation of every nonnegative term below the
repulsive excess. The generator expectation is the actual stopped Dynkin
identity on the same cut. -/
theorem occupation_lintegral_le_of_stopped_dynkin
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure E) [IsFiniteMeasure ρ]
    (D : Set E)
    (g bare tilted : E → ℝ) (increment : Ω → ℝ)
    (hBareInt : IntegrableOn bare D ρ) (hTiltInt : IntegrableOn tilted D ρ)
    (hIncInt : Integrable increment μ)
    (hDynkin : (∫ z in D, tilted z ∂ρ) = ∫ ω, increment ω ∂μ)
    {B L : ℝ} (hL : 0 ≤ L)
    (hInc : ∀ᵐ ω ∂μ, increment ω ≤ B)
    (hBare : ∀ᵐ z ∂ρ.restrict D, -L ≤ bare z)
    (hGap : ∀ᵐ z ∂ρ.restrict D, g z ≤ tilted z - bare z)
    (hGap₀ : ∀ᵐ z ∂ρ.restrict D, 0 ≤ g z) :
    (∫⁻ z in D, ENNReal.ofReal (g z) ∂ρ) ≤ ENNReal.ofReal (B + L * ρ.real univ) := by
  have hExcess : IntegrableOn (fun z => tilted z - bare z) D ρ := hTiltInt.sub hBareInt
  have hExcess₀ : 0 ≤ᵐ[ρ.restrict D] (fun z => tilted z - bare z) := by
    filter_upwards [hGap,hGap₀] with z hg hg₀
    exact hg₀.trans hg
  have hIncB : (∫ ω, increment ω ∂μ) ≤ B := by
    simpa using integral_mono_ae hIncInt (integrable_const B) hInc
  have hBareB : (∫ z in D, -L ∂ρ) ≤ ∫ z in D, bare z ∂ρ :=
    integral_mono_ae (integrable_const (-L)) hBareInt hBare
  have hMass : (ρ.restrict D).real univ ≤ ρ.real univ := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact measureReal_mono (μ := ρ) (subset_univ D)
  rw [integral_const, smul_eq_mul] at hBareB
  have hBareB' : -(L * ρ.real univ) ≤ ∫ z in D, bare z ∂ρ := by
    have h := mul_le_mul_of_nonneg_left hMass hL
    linarith
  calc
    (∫⁻ z in D, ENNReal.ofReal (g z) ∂ρ) ≤
        ∫⁻ z in D, ENNReal.ofReal (tilted z - bare z) ∂ρ :=
      lintegral_mono_ae (hGap.mono fun _ h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (∫ z in D, (tilted z - bare z) ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hExcess hExcess₀).symm
    _ ≤ ENNReal.ofReal (B + L * ρ.real univ) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_sub hTiltInt hBareInt, hDynkin]
      linarith

/-- The Ito scale-test occupation controls a physical inverse gap on all
stopped samples under the product time measure. A second exhaustion
removes the deterministic lower time cutoff, so tied initial coordinates
need no reciprocal gap at time zero. -/
theorem rankWeighted_inverseGap_occupation_of_stopped_dynkin
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (C : Coefficients) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (T : ℝ) (X : ℝ × Ω → Fin N → ℝ) (hX : Measurable X)
    (D : Set (ℝ × Ω)) (Dₙ : ℕ → Set (ℝ × Ω)) (Dₙₘ : ℕ → ℕ → Set (ℝ × Ω))
    (hD : MeasurableSet D)
    (hMono : Monotone Dₙ) (hMono' : ∀ n, Monotone (Dₙₘ n))
    {i j : Fin N} (hij : i < j)
    (increment : ℕ → ℕ → Ω → ℝ)
    (B L : ℝ) (hL : 0 ≤ L) :
    let ρ := (volume.restrict (Ioc 0 T)).prod μ
    let g := fun z => (X z j - X z i)⁻¹
    let bare := fun z => realVectorGenerator C (rankWeightedCoordinateTest φ) (X z)
    let tilted := fun z => realRepulsiveGenerator C (rankWeightedCoordinateTest φ) (X z)
    (∀ᵐ z ∂ρ.restrict D, StrictMono (X z)) →
    (∀ n m, ∀ᵐ z ∂ρ.restrict (Dₙₘ n m), StrictMono (X z) ∧
      (∀ k, 0 < C.a (X z k)) ∧ (∀ k, deriv φ (X z k) = (C.a (X z k))⁻¹)) →
    ((⋃ n, Dₙ n) =ᵐ[ρ] D) →
    (∀ n, (⋃ m, Dₙₘ n m) =ᵐ[ρ] Dₙ n) →
    (∀ n m, Integrable (increment n m) μ ∧
      (∀ᵐ ω ∂μ, increment n m ω ≤ B) ∧
      IntegrableOn bare (Dₙₘ n m) ρ ∧ IntegrableOn tilted (Dₙₘ n m) ρ ∧
      (∀ᵐ z ∂ρ.restrict (Dₙₘ n m), -L ≤ bare z) ∧
      (∫ z in Dₙₘ n m, tilted z ∂ρ) = ∫ ω, increment n m ω ∂μ) →
    IntegrableOn g D ρ ∧
      (∫⁻ z in D, ENNReal.ofReal (g z) ∂ρ) ≤ ENNReal.ofReal (B + L * max T 0) ∧
      ∀ᵐ ω ∂μ, IntegrableOn (fun t => D.indicator g (t,ω)) (Ioc 0 T) volume := by
  intro ρ g bare tilted hStrict hCut hCover hCover' hDynkin
  have hg : Measurable g := (((measurable_pi_apply j).comp hX).sub
    ((measurable_pi_apply i).comp hX)).inv
  have hg₀ : 0 ≤ᵐ[ρ.restrict D] g :=
    hStrict.mono fun _ hz => inv_nonneg.mpr (sub_nonneg.mpr (hz hij).le)
  have hMass : ρ.real univ = max T 0 := by
    rw [Measure.real, show ρ univ = (volume.restrict (Ioc 0 T)).prod μ univ from rfl,
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one,
      Real.volume_Ioc, sub_zero]
    by_cases hT : 0 ≤ T
    · rw [ENNReal.toReal_ofReal hT, max_eq_left hT]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hT), ENNReal.toReal_zero,
        max_eq_right (le_of_not_ge hT)]
  obtain ⟨hI,hBound⟩ := occupation_integrable_of_double_exhaustion ρ g hg D Dₙ Dₙₘ
    hg₀ hMono hCover hMono' hCover' (ENNReal.ofReal (B + L * ρ.real univ))
    ENNReal.ofReal_lt_top fun n m => by
      obtain ⟨hIncI,hIncB,hBareI,hTiltI,hBareB,hEq⟩ := hDynkin n m
      have hGap := (hCut n m).mono fun z hz =>
        inverse_gap_le_rankWeightedCoordinateTest_generator C hφ hz.1 hz.2.1 hz.2.2 i j hij
      have hGap₀ := (hCut n m).mono fun _ hz => inv_nonneg.mpr (sub_nonneg.mpr (hz.1 hij).le)
      exact occupation_lintegral_le_of_stopped_dynkin μ ρ (Dₙₘ n m) g bare tilted
        (increment n m) hBareI hTiltI hIncI hEq hL hIncB hBareB hGap hGap₀
  exact ⟨hI,hMass ▸ hBound,(hI.integrable_indicator hD).prod_left_ae⟩

#print axioms occupation_integrable_of_double_exhaustion
#print axioms occupation_lintegral_le_of_stopped_dynkin
#print axioms rankWeighted_inverseGap_occupation_of_stopped_dynkin

end ExactSolIPS
