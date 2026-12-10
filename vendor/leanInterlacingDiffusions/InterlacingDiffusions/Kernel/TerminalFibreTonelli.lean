module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! Nonnegative terminal-fibre integration for a jointly measurable block
density with finite section integrals. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace InterlacingDiffusions

/-- The second marginal of a nonnegative density is its literal section
projection. The zero extension is used for measurability on the product. -/
theorem map_snd_withDensity_restrict_of_terminal_fibres {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (S : Set (X × Y)) (W : Set Y) (D : Y → Set X)
    (hS : MeasurableSet S) (hW : MeasurableSet W) (hD : ∀ y ∈ W, MeasurableSet (D y))
    (hSections : ∀ x y, (x,y) ∈ S ↔ x ∈ D y ∧ y ∈ W)
    (q : X × Y → ℝ) (d : Y → ℝ) (hq : Measurable (S.indicator q))
    (hNonneg : ∀ y ∈ W, ∀ᵐ x ∂μ.restrict (D y), 0 ≤ q (x,y))
    (hProj : ∀ y ∈ W, IntegrableOn (fun x => q (x,y)) (D y) μ ∧
      (∫ x in D y, q (x,y) ∂μ) = d y) :
    Measure.map Prod.snd (((μ.prod ν).restrict S).withDensity (fun p => ENNReal.ofReal (q p))) =
      (ν.restrict W).withDensity (fun y => ENNReal.ofReal (d y)) := by
  classical
  let f (p : X × Y) : ℝ≥0∞ := ENNReal.ofReal (q p)
  have hF : Measurable (S.indicator f) := by
    convert hq.ennreal_ofReal using 1
    ext p
    by_cases h : p ∈ S <;> simp [f, h]
  have hMarg (y : Y) :
      (∫⁻ x, S.indicator f (x,y) ∂μ) = W.indicator (fun y => ENNReal.ofReal (d y)) y := by
    by_cases hy : y ∈ W
    · have hs : (fun x => S.indicator f (x,y)) = (D y).indicator (fun x => f (x,y)) := by
        funext x
        have h := hSections x y
        simp only [hy, and_true] at h
        by_cases hx : x ∈ D y <;> simp [h, hx]
      rw [hs, lintegral_indicator (hD y hy), indicator_of_mem hy]
      exact (ofReal_integral_eq_lintegral_ofReal (hProj y hy).1 (hNonneg y hy)).symm.trans
        (congrArg ENNReal.ofReal (hProj y hy).2)
    · rw [indicator_of_notMem hy]
      have hs : (fun x => S.indicator f (x,y)) = 0 := by
        funext x
        have hx : (x,y) ∉ S := fun h => hy ((hSections x y).mp h).2
        exact indicator_of_notMem hx _
      simp only [hs, lintegral_zero_fun]
  ext T hT
  rw [← withDensity_indicator hS, ← withDensity_indicator hW,
    Measure.map_apply measurable_snd hT, withDensity_apply _ (measurable_snd hT),
    withDensity_apply _ hT, ← lintegral_indicator (measurable_snd hT),
    ← lintegral_indicator hT, lintegral_prod_symm' _ (hF.indicator (measurable_snd hT))]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ T <;> simp [hy, hMarg y]

/-- Finite mass of the nonnegative density gives signed integrability and the
ordinary Lebesgue mass on the same reference measure. -/
theorem integrable_and_integral_eq_withDensity_mass_of_nonneg_ae {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (q : X → ℝ)
    (hq : AEStronglyMeasurable q μ) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hMass : μ.withDensity (fun x => ENNReal.ofReal (q x)) univ < ⊤) :
    Integrable q μ ∧ (∫ x, q x ∂μ) =
      (μ.withDensity (fun x => ENNReal.ofReal (q x))).real univ := by
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hMass
  have hIntegrable : Integrable q μ := by
    refine ⟨hq, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNonneg.mono fun _ h =>
      Real.enorm_eq_ofReal h)]
    exact hMass
  refine ⟨hIntegrable, ?_⟩
  rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integral_eq_lintegral_of_nonneg_ae hNonneg hq

/-- Measurable nonnegative sections determine an almost everywhere
nonnegative density on the product chamber. -/
theorem ae_nonnegative_on_terminal_fibres {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (S : Set (X × Y)) (W : Set Y) (D : Y → Set X)
    (hS : MeasurableSet S) (hD : ∀ y ∈ W, MeasurableSet (D y))
    (hSections : ∀ x y, (x,y) ∈ S ↔ x ∈ D y ∧ y ∈ W)
    (q : X × Y → ℝ) (hq : Measurable (S.indicator q))
    (hNonneg : ∀ y ∈ W, ∀ᵐ x ∂μ.restrict (D y), 0 ≤ q (x,y)) :
    ∀ᵐ p ∂(μ.prod ν).restrict S, 0 ≤ q p := by
  classical
  have hA : MeasurableSet {p : X × Y | 0 ≤ S.indicator q p} :=
    measurableSet_le measurable_const hq
  have hX (y : Y) : ∀ᵐ x ∂μ, 0 ≤ S.indicator q (x,y) := by
    by_cases hy : y ∈ W
    · have hNonneg' := (ae_restrict_iff' (hD y hy)).mp (hNonneg y hy)
      filter_upwards [hNonneg'] with x hx
      by_cases hs : (x,y) ∈ S
      · simpa only [indicator_of_mem hs] using hx ((hSections x y).mp hs).1
      · simp only [indicator_of_notMem hs, le_rfl]
    · exact ae_of_all _ fun x => by
        have hs : (x,y) ∉ S := fun h => hy ((hSections x y).mp h).2
        simp only [indicator_of_notMem hs, le_rfl]
  have hN := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν) hA).mpr
    ((Measure.ae_ae_comm (μ := μ) (ν := ν) hA).mpr (ae_of_all _ hX))
  filter_upwards [ae_mono Measure.restrict_le_self hN, ae_restrict_mem hS] with p hp hs
  simpa only [indicator_of_mem hs] using hp

end InterlacingDiffusions
