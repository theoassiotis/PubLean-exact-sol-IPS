module

public import ExactSolIPS.BesselBoundary

@[expose] public section

open Set
open scoped Topology

namespace ExactSolIPS

noncomputable section

/-- The positive BESQ density with complexified starting coordinate only.
The arrival-coordinate power uses the positive real branch. -/
def besselDensitySeriesComplex (ν t : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (y^ν : ℝ) * (Complex.exp (-(z + (y:ℂ)) / (2 * (t:ℂ))) / ((2*t)^(ν+1) : ℝ)) *
    Complex.regularizedHGFun 0 {(ν:ℂ)+1} (z * (y:ℂ) / (2 * (t:ℂ))^2)

theorem besselDensitySeriesComplex_ofReal (ν t z y : ℝ) :
    besselDensitySeriesComplex ν t (z:ℂ) y = (besselDensitySeries ν t z y : ℂ) := by
  rw [besselDensitySeries_eq_gammaSeries]
  unfold besselDensitySeriesComplex
  push_cast
  have he : ((z:ℂ) * (y:ℂ) / (2*(t:ℂ))^2) = ((z*y/(2*t)^2:ℝ):ℂ) := by push_cast; rfl
  rw [he, besselHypergeometric_ofReal]
  push_cast
  rfl

theorem analyticAt_besselDensitySeriesComplex (ν t y : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w => besselDensitySeriesComplex ν t w y) z := by
  have hArg : AnalyticAt ℂ (fun w : ℂ => w * (y:ℂ) / (2*(t:ℂ))^2) z := by
    simp only [div_eq_mul_inv]
    fun_prop
  have hHG := (Complex.analyticAt_regularizedHGFun_zero (b := {(ν:ℂ)+1})
    (z*(y:ℂ)/(2*(t:ℂ))^2)).comp (f := fun w : ℂ => w * (y:ℂ) / (2*(t:ℂ))^2) hArg
  have hExp : AnalyticAt ℂ (fun w : ℂ => (y^ν : ℝ) *
      (Complex.exp (-(w+(y:ℂ))/(2*(t:ℂ))) / ((2*t)^(ν+1) : ℝ))) z := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact hExp.mul hHG

/-- The analytic-extension assumption in the contour formula is
automatic for a scalar version identified with the positive BESQ density. -/
def besselDensityExtension {C₀ : Coefficients} (p : ScalarTransitions positiveHalfLine C₀) (ν : ℝ)
    (hSeries : ∀ t > 0, ∀ x ∈ positiveHalfLine.carrier, ∀ y ∈ positiveHalfLine.carrier,
      p.density t x y = besselDensitySeries ν t x y) : DensityExtension p where
  density := besselDensitySeriesComplex ν
  region _ _ := univ
  analytic t _ y _ := ⟨isOpen_univ,fun z _ => analyticAt_besselDensitySeriesComplex ν t y z⟩
  restricts t ht y hy x hx :=
    ⟨mem_univ _, by rw [hSeries t ht x hx y hy, besselDensitySeriesComplex_ofReal]⟩

end
end ExactSolIPS
