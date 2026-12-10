module

public import InterlacingDiffusions.Kernel.HTransform
public import InterlacingDiffusions.Kernel.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Lifting an actual eigenfunction through a deterministic kernel projection. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {φ : A → B} (hφ : Measurable φ) {h : B → ℝ≥0∞}

/-- The typed projection gives the equality on real Borel tests in
Proposition 2.15. -/
theorem integral_comp_of_kernel_projection
    (Q : Kernel A A) (K : Kernel B B)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Q = K ∘ₖ Kernel.deterministic φ hφ)
    (f : B → ℝ) (hf : Measurable f) (a : A) :
    (∫ a', f (φ a') ∂Q a) = ∫ b, f b ∂K (φ a) := by
  have hMap := congrArg (fun κ : Kernel A B => κ a) hproj
  rw [Kernel.deterministic_comp_eq_map,Kernel.map_apply _ hφ,Kernel.comp_deterministic_eq_comap,
    Kernel.comap_apply] at hMap
  rw [← hMap,integral_map hφ.aemeasurable hf.aestronglyMeasurable]

/-- A projection carries the eigenfunction back to the full state space. -/
theorem eigen_comp_projection
    (Q : Kernel A A) (K : Kernel B B)
    (hproj : Kernel.deterministic φ hφ ∘ₖ Q = K ∘ₖ Kernel.deterministic φ hφ)
    (hh : Measurable h) {c : ℝ≥0∞}
    (heigen : ∀ b, ∫⁻ b', h b' ∂K b = c*h b) (a : A) :
    ∫⁻ a', h (φ a') ∂Q a = c*h (φ a) := by
  calc
    _ = ∫⁻ b, h b ∂(Kernel.deterministic φ hφ ∘ₖ Q) a := by
      rw [Kernel.lintegral_comp _ _ _ hh]
      simp only [Kernel.lintegral_deterministic' hφ hh]
    _ = ∫⁻ b, h b ∂(K ∘ₖ Kernel.deterministic φ hφ) a := by rw [hproj]
    _ = _ := by
      rw [Kernel.comp_deterministic_eq_comap,Kernel.comap_apply]
      exact heigen (φ a)

private theorem weightedKernel_deterministic_projection (hh : Measurable h)
    (hposfin : ∀ b, 0 < h b ∧ h b < ∞) :
    weightedKernel (Kernel.deterministic φ hφ) 1 (h ∘ φ) h = Kernel.deterministic φ hφ := by
  apply Kernel.ext_fun
  intro a f hf
  rw [lintegral_weightedKernel _ _ (hh.comp hφ) hh _ hf,
    Kernel.lintegral_deterministic' hφ (show Measurable (fun b => (1*h b/(h ∘ φ) a)*f b) by
      exact ((measurable_const.mul hh).div measurable_const).mul hf),
    Kernel.lintegral_deterministic' hφ hf]
  simp only [one_mul,Function.comp_apply,
    ENNReal.div_self (hposfin (φ a)).1.ne' (hposfin (φ a)).2.ne]

/-- The same Y-only weighting normalizes the full-state kernel and
preserves its projection to the normalized Y kernel. -/
theorem projected_hTransform
    (Q : Kernel A A) (K : Kernel B B) [IsSFiniteKernel Q] [IsSFiniteKernel K]
    (hproj : Kernel.deterministic φ hφ ∘ₖ Q = K ∘ₖ Kernel.deterministic φ hφ)
    (hh : Measurable h) (hposfin : ∀ b, 0 < h b ∧ h b < ∞)
    {c : ℝ≥0∞} (hc : 0 < c ∧ c < ∞)
    (heigen : ∀ b, ∫⁻ b', h b' ∂K b = c*h b) :
    IsMarkovKernel (hTransform Q c (h ∘ φ)) ∧
      IsMarkovKernel (hTransform K c h) ∧
      Kernel.deterministic φ hφ ∘ₖ hTransform Q c (h ∘ φ) =
        hTransform K c h ∘ₖ Kernel.deterministic φ hφ := by
  refine ⟨isMarkovKernel_hTransform_of_eigen Q (hh.comp hφ) (fun a => hposfin (φ a)) hc
      (eigen_comp_projection hφ Q K hproj hh heigen),
    isMarkovKernel_hTransform_of_eigen K hh hposfin hc heigen,?_⟩
  have he := weightedKernel_intertwining Q K (Kernel.deterministic φ hφ) c⁻¹
    (hh.comp hφ) hh (fun a => (hposfin (φ a)).1.ne') (fun a => (hposfin (φ a)).2.ne)
    (fun b => (hposfin b).1.ne') (fun b => (hposfin b).2.ne) hproj
  simpa only [weightedKernel_deterministic_projection hφ hh hposfin,hTransform] using he

end InterlacingDiffusions
