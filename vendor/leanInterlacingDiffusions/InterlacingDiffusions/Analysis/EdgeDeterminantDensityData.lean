module

public import InterlacingDiffusions.Analysis.EdgeDeterminantFaces
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! Transfer of the scalar density hypotheses to the reflected state
interval for the left-edge determinant. -/

@[expose] public section
noncomputable section

open Function MeasureTheory Set

namespace InterlacingDiffusions

/-- Positive polynomial upper moments on the original state interval
are exactly the lower moments after spatial reflection. -/
theorem integrableOn_edgePrimitiveWeight_reflected {I : Set ℝ}
    (p : ℝ → ℝ → ℝ → ℝ) (d : ℕ) (t x y : ℝ)
    (h : IntegrableOn (fun z => edgePrimitiveWeight d z (-y) * p t (-x) z) (I ∩ Ici (-y))) :
    IntegrableOn (fun z => edgePrimitiveWeight d y z * edgeReflectDensity p t x z)
      (((fun z : ℝ => -z) ⁻¹' I) ∩ Iic y) := by
  have hemb : MeasurableEmbedding (fun z : ℝ => -z) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have ha := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    hemb).2 h
  have hset : (fun z : ℝ => -z) ⁻¹' (I ∩ Ici (-y)) =
      ((fun z : ℝ => -z) ⁻¹' I) ∩ Iic y := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_Ici, mem_Iic, neg_le_neg_iff]
  rw [hset] at ha
  simpa only [Function.comp_def, edgePrimitiveWeight, edgeReflectDensity, neg_sub_neg] using ha

/-- Reflection of a density applies the usual sign to its first source
derivative. This identity is valid for the totalised scalar derivative. -/
theorem edgeReflectDensity_source_deriv (p : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    deriv (fun r => edgeReflectDensity p t r y) x = -deriv (fun r => p t r (-y)) (-x) := by
  exact deriv_comp_neg (f := fun r => p t r (-y)) x

/-- Reflection preserves precisely the mixed source-terminal derivative
needed in a nonpositive entry. -/
theorem hasDerivAt_edgeReflectDensity_iteratedTerminal (p : ℝ → ℝ → ℝ → ℝ)
    (d : ℕ) (t x y : ℝ)
    (h : HasDerivAt (fun r => iteratedDeriv d (p t r) (-y))
      (iteratedDeriv d (fun z => deriv (fun r => p t r z) (-x)) (-y)) (-x)) :
    HasDerivAt (fun r => iteratedDeriv d (edgeReflectDensity p t r) y)
      (iteratedDeriv d (fun z => deriv (fun r => edgeReflectDensity p t r z) x) y) x := by
  have ha := (h.comp x (hasDerivAt_neg' x)).const_mul ((-1 : ℝ) ^ d)
  convert ha using 1
  · funext r
    change iteratedDeriv d (fun z => p t (-r) (-z)) y =
      (-1 : ℝ) ^ d * iteratedDeriv d (p t (-r)) (-y)
    simpa only [smul_eq_mul] using iteratedDeriv_comp_neg d (p t (-r)) y
  · simp only [edgeReflectDensity_source_deriv]
    let g (z : ℝ) := deriv (fun r => p t r z) (-x)
    change iteratedDeriv d (fun z => -g (-z)) y = (-1 : ℝ) ^ d * (iteratedDeriv d g (-y) * -1)
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, smul_eq_mul]
    ring

/-- The data for the left-edge reflecting face follow from the original
spatial density data and positive polynomial upper moments. -/
theorem EdgeBoundaryDensityData.reflected {n : ℕ} {I : Set ℝ}
    {p : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (h : EdgeBoundaryDensityData I p t)
    (hUpperMoments : ∀ i, ∀ d < n, ∀ x ∈ I, ∀ y ∈ I,
      IntegrableOn (fun z => edgePrimitiveWeight d z y * p i t x z) (I ∩ Ici y)) :
    EdgeBoundaryDensityData ((fun z : ℝ => -z) ⁻¹' I) (fun i => edgeReflectDensity (p i)) t := by
  let J := (fun z : ℝ => -z) ⁻¹' I
  have hneg : Continuous (fun w : ℝ × ℝ => (-w.1, -w.2)) :=
    continuous_fst.neg.prodMk continuous_snd.neg
  have hmap : MapsTo (fun w : ℝ × ℝ => (-w.1, -w.2)) (J ×ˢ J) (I ×ˢ I) :=
    fun _ hw => ⟨hw.1, hw.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (h.measurable i).comp hneg.measurable
  · intro i x hx y hy
    exact h.nonnegative i (-x) hx (-y) hy
  · intro i
    exact (h.continuousOn i).comp hneg.continuousOn hmap
  · intro i d hd x hx y hy
    exact integrableOn_edgePrimitiveWeight_reflected (p i) d t x y (hUpperMoments i d hd (-x) hx (-y) hy)
  · intro i
    apply (((h.sourceDerivative_continuousOn i).comp hneg.continuousOn hmap).neg).congr
    intro u _
    change deriv (fun r => edgeReflectDensity (p i) t r u.2) u.1 =
      -deriv (fun r => p i t r (-u.2)) (-u.1)
    exact edgeReflectDensity_source_deriv (p i) t u.1 u.2
  · intro i d hd x hx y hy
    exact hasDerivAt_edgeReflectDensity_iteratedTerminal (p i) d t x y
      (h.mixedDerivative i d hd (-x) hx (-y) hy)

end InterlacingDiffusions
