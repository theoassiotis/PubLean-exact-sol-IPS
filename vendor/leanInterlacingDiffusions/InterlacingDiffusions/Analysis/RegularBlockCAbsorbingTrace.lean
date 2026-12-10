module

public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Neumann first derivatives of the lower C row at a regular reflecting
dual wall can be read from absorbing primal time traces. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {S I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hS : IsOpen S) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
  {p : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
  {t : ℝ} (ht : t ∈ S)
  (hPDE : ∀ x ∈ I, J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)

include R hS hc hk ht hPDE in
/-- At an absorbing primal edge, the physical C derivative tends to zero
as soon as the primal time jet vanishes and the scale-weighted coefficient
has a nonzero finite trace. This uses the primal generator directly. -/
theorem tendsto_deriv_scalarBlockCEntry_zero_of_absorbing_trace
    (g : Filter ℝ) (hInterior : I ∈ g) {d : ℝ} (hd : d ≠ 0)
    (hTime : Tendsto (J.time t) g (𝓝 0))
    (hDenom : Tendsto (fun x => a x * scalarScaleDensity a b c k x) g (𝓝 d)) :
    Tendsto (deriv (scalarBlockCEntry a b c k p t)) g (𝓝 0) := by
  have he : deriv (scalarBlockCEntry a b c k p t) =ᶠ[g]
      (fun x => -J.time t x / (a x * scalarScaleDensity a b c k x)) := by
    filter_upwards [hInterior] with x hx
    exact (R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx (hPDE x hx)).deriv
  have hv := (hTime.neg.div hDenom hd).congr' he.symm
  simpa only [neg_zero,zero_div] using hv

include R hS hc hk ht hPDE in
/-- Right derivative zero at a regular lower wall for the continuous C
extension, given the actual primal absorbing trace data. -/
theorem hasDerivWithinAt_Ici_scalarBlockCEntry_zero_of_absorbing_trace
    {l d : ℝ} (hInterior : I ∈ 𝓝[>] l) (hd : d ≠ 0)
    (hC : ContinuousWithinAt (scalarBlockCEntry a b c k p t) I l)
    (hTime : Tendsto (J.time t) (𝓝[>] l) (𝓝 0))
    (hDenom : Tendsto (fun x => a x * scalarScaleDensity a b c k x) (𝓝[>] l) (𝓝 d)) :
    HasDerivWithinAt (scalarBlockCEntry a b c k p t) 0 (Ici l) l :=
  hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx
      (hPDE x hx)).differentiableAt.differentiableWithinAt)
    hC hInterior
    (R.tendsto_deriv_scalarBlockCEntry_zero_of_absorbing_trace hS hc hk J ht hPDE
      _ hInterior hd hTime hDenom)

include R hS hc hk ht hPDE in
/-- Left derivative zero at a regular upper wall for the continuous C
extension, given the actual primal absorbing trace data. -/
theorem hasDerivWithinAt_Iic_scalarBlockCEntry_zero_of_absorbing_trace
    {u d : ℝ} (hInterior : I ∈ 𝓝[<] u) (hd : d ≠ 0)
    (hC : ContinuousWithinAt (scalarBlockCEntry a b c k p t) I u)
    (hTime : Tendsto (J.time t) (𝓝[<] u) (𝓝 0))
    (hDenom : Tendsto (fun x => a x * scalarScaleDensity a b c k x) (𝓝[<] u) (𝓝 d)) :
    HasDerivWithinAt (scalarBlockCEntry a b c k p t) 0 (Iic u) u :=
  hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => (R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx
      (hPDE x hx)).differentiableAt.differentiableWithinAt)
    hC hInterior
    (R.tendsto_deriv_scalarBlockCEntry_zero_of_absorbing_trace hS hc hk J ht hPDE
      _ hInterior hd hTime hDenom)

end InterlacingDiffusions.ScalarDiffusionRegularOn
