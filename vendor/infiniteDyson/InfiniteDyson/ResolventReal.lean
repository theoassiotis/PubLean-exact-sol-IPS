module

public import InfiniteDyson.FiniteStieltjesAlgebra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Real derivatives and uniform derivative bounds for the scalar Itô
test in Lemma 8.22, arXiv:2609.26386v1. -/

@[expose] public section

open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- Differentiation in the particle position has opposite sign to (8.71)'s spectral derivative. -/
theorem hasDerivAt_resolvent_particle (x : ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt (fun y => resolvent y z) (-(resolvent x z ^ 2)) x := by
  have h := ((hasDerivAt_id (x : ℂ)).sub_const z).inv
    (real_sub_ne_zero_of_mem_upperHalfPlane x hz)
  convert h.comp_ofReal using 1 <;> simp [resolvent, inv_pow, neg_div]

theorem contDiff_resolvent_particle {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ContDiff ℝ 2 (fun y : ℝ => resolvent y z) := by
  have h : ContDiff ℝ 2 (fun y : ℝ => (y : ℂ) - z) :=
    Complex.ofRealCLM.contDiff.sub contDiff_const
  exact h.inv (fun x => real_sub_ne_zero_of_mem_upperHalfPlane x hz)

theorem deriv_resolvent_projection (L : ℂ →L[ℝ] ℝ) (x : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    deriv (fun y => L (resolvent y z)) x = L (-(resolvent x z ^ 2)) := by
  exact (L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_resolvent_particle x hz)).deriv

theorem iteratedDeriv_two_resolvent_projection (L : ℂ →L[ℝ] ℝ) (x : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    iteratedDeriv 2 (fun y => L (resolvent y z)) x = L (2 * resolvent x z ^ 3) := by
  change iteratedDeriv (1 + 1) _ _ = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv (fun y => L (resolvent y z)) =
    (fun y => L (-(resolvent y z ^ 2))) from funext fun y => deriv_resolvent_projection L y hz]
  have h : HasDerivAt (fun y => -(resolvent y z ^ 2)) (2 * resolvent x z ^ 3) x := by
    convert ((hasDerivAt_resolvent_particle x hz).pow 2).neg using 1
    push_cast
    ring
  exact (L.hasFDerivAt.comp_hasDerivAt x h).deriv

/-- The resolvent coefficient is bounded uniformly over the entire real line. -/
theorem norm_resolvent_le_inv_im (x : ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖resolvent x z‖ ≤ z.im⁻¹ := by
  have hz' : 0 < z.im := hz
  have h : z.im ≤ ‖(x : ℂ) - z‖ := by
    simpa [Complex.sub_im, abs_of_pos hz'] using Complex.abs_im_le_norm ((x : ℂ) - z)
  rw [resolvent, norm_inv]
  exact (inv_le_inv₀ (hz'.trans_le h) hz').2 h

end
end InfiniteDyson
