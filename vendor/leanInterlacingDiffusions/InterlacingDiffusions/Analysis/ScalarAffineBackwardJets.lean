module

public import InterlacingDiffusions.Analysis.C12BackwardBlock

/-! Fixed rank shifts and terminal speed factors preserve the scalar
backward jets of a cumulative row. -/

@[expose] public section
noncomputable section
open Set

namespace InterlacingDiffusions.Analysis.C12JetsOn

variable {S : Set (ℝ × ℝ)} {U : ℝ → ℝ → ℝ}

/-- Multiplying a row by a constant after subtracting a fixed shift. The
action on its genuine jets is the same constant multiplication. -/
def scalarAffine (J : C12JetsOn S U) (m d : ℝ) :
    C12JetsOn S (fun t x => m * (U t x-d)) where
  time t x := m * J.time t x
  space t x := m • J.space t x
  hessian t x := m • J.hessian t x
  continuous_value := continuousOn_const.mul (J.continuous_value.sub continuousOn_const)
  continuous_time := continuousOn_const.mul J.continuous_time
  continuous_space := J.continuous_space.const_smul m
  continuous_hessian := J.continuous_hessian.const_smul m
  hasDerivAt_time t x hx := ((J.hasDerivAt_time t x hx).sub_const d).const_mul m
  hasFDerivAt_space t x hx := ((J.hasFDerivAt_space t x hx).sub_const d).const_smul m
  hasFDerivAt_hessian t x hx := (J.hasFDerivAt_hessian t x hx).const_smul m

theorem scalarAffine_backward (J : C12JetsOn S U) (a b : ℝ → ℝ)
    (hPDE : ∀ t x, (t,x) ∈ S →
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)
    (m d : ℝ) (t x : ℝ) (hx : (t,x) ∈ S) :
    (J.scalarAffine m d).time t x =
      a x * (J.scalarAffine m d).hessian t x 1 1 +
      b x * (J.scalarAffine m d).space t x 1 := by
  simp only [scalarAffine,smul_apply,smul_eq_mul,hPDE t x hx]
  ring

end InterlacingDiffusions.Analysis.C12JetsOn

namespace InterlacingDiffusions.Analysis.C12Block

/-- The literal upper-right determinant row, with the supplied fixed rank
indicator and literal terminal speed factor, inherits the primal generator. -/
theorem exists_B_backward_jets
    {nx ny : ℕ} (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) (i : Fin nx) (j : Fin ny)
    {S : Set (ℝ × ℝ)} (a b : ℝ → ℝ)
    (J : C12JetsOn S (fun t x => F t x (yp j)))
    (hPDE : ∀ t x, (t,x) ∈ S →
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1) :
    ∃ L : C12JetsOn S (fun t x => diffusionBlockRows rank p F phat mhat xp yp
      (Sum.inl i) t x (Sum.inr j)), ∀ t x, (t,x) ∈ S →
        L.time t x = a x * L.hessian t x 1 1 + b x * L.space t x 1 :=
  ⟨J.scalarAffine (mhat (yp j)) (rank i j),
    J.scalarAffine_backward a b hPDE (mhat (yp j)) (rank i j)⟩

end InterlacingDiffusions.Analysis.C12Block
