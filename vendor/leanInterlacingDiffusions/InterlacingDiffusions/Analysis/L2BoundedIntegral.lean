module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open Filter Function MeasureTheory
open scoped InnerProductSpace

namespace InterlacingDiffusions.Analysis

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  (ν : Measure S) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]

/-- Identify the Bochner integral of speed-L² classes by jointly
measurable bounded scalar representatives. -/
theorem l2_integral_eq_of_bounded_representatives
    (f : S → Lp ℂ 2 μ) (hf : Integrable f ν)
    (g : S → X → ℂ) (hg : Measurable (uncurry g))
    {C : ℝ} (hgC : ∀ s x, ‖g s x‖ ≤ C)
    (hfg : ∀ s, (fun x => f s x) =ᵐ[μ] g s)
    (v : Lp ℂ 2 μ) (hv : (fun x => v x) =ᵐ[μ] fun x => ∫ s, g s x ∂ν) :
    (∫ s, f s ∂ν) = v := by
  apply ext_inner_left ℂ
  intro J
  have hJi : Integrable (fun x => J x) μ := (Lp.memLp J).integrable (by norm_num)
  let F (s : S) (x : X) : ℂ := inner ℂ (J x) (g s x)
  have hFm : Measurable (uncurry F) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp
      (((Lp.stronglyMeasurable J).measurable.comp measurable_snd).prodMk hg)
  have hFb (s : S) (x : X) : ‖F s x‖ ≤ ‖J x‖ * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgC s x) (norm_nonneg _))
  have hF : Integrable (uncurry F) (ν.prod μ) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun s => ?_), ?_⟩
    · exact (hJi.norm.mul_const C).mono'
        (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (hFb s))
    · have hi : Integrable (fun _ : S => ∫ x, ‖J x‖ * C ∂μ) ν := integrable_const _
      refine hi.mono' hFm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
      exact ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hJi.norm.mul_const C)
          (ae_of_all _ (hFb s))
  have hLeft (s : S) : inner ℂ J (f s) = ∫ x, F s x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfg s] with x hx
    simp only [F, hx]
  have hRow (x : X) : Integrable (fun s => g s x) ν :=
    (integrable_const C).mono' (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun s => hgC s x)
  calc
    inner ℂ J (∫ s, f s ∂ν) = ∫ s, inner ℂ J (f s) ∂ν := (integral_inner hf J).symm
    _ = ∫ s, (∫ x, F s x ∂μ) ∂ν := by simp_rw [hLeft]
    _ = ∫ x, (∫ s, F s x ∂ν) ∂μ := integral_integral_swap hF
    _ = inner ℂ J v := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
      exact integral_inner (hRow x) (J x)

/-- Integration of real speed-L² classes against a finite row measure
is the inner product with the constant function one. -/
theorem continuous_l2_integral_of_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : Lp ℝ 2 μ => ∫ x, f x ∂μ) := by
  let hOne : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  let one := hOne.toLp _
  refine ((innerSL ℝ one).continuous).congr ?_
  intro f
  change inner ℝ one f = ∫ x, f x ∂μ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hOne.coeFn_toLp] with x hx
  change inner ℝ (one x) (f x) = f x
  rw [show one x = 1 from hx]
  simp

end InterlacingDiffusions.Analysis
