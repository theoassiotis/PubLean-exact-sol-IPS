module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryJets
public import InterlacingDiffusions.Analysis.C12BackwardBlock
import Mathlib.Tactic

/-! The reflected block test agrees with the original literal block on the
physical carrier, including the primal reflecting wall. Lower C-row source
coordinates remain in the original open interval. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology
open InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

lemma regularBlock_test_fold_eq {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (W : ScalarOneWallExhaustion I isLower wall)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {nx ny : ℕ} (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ)
    (hX : ∀i, w (.inl i)∈insert wall I) (hY : ∀j, w (.inr j)∈I) :
    C12Block.test rank
      (fun t x y => p t (oneWallRegularArgument isLower wall x) y)
      (fun t x y => F t (oneWallRegularArgument isLower wall x) y)
      phat mhat xp yp t w = C12Block.test rank p F phat mhat xp yp t w := by
  rw [C12Block.test_eq_rowKernelDet,C12Block.test_eq_rowKernelDet]
  unfold rowKernelDet
  congr 1
  funext i j
  cases i with
  | inl i =>
    cases j <;> simp only [diffusionBlockRows,oneWallRegularArgument_eq_self_on_state W R D (hX i)]
  | inr i =>
    cases j with
    | inl j =>
      simp only [diffusionBlockRows]
      congr 1
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [oneWallRegularArgument_eventually_eq_self W R D (hY i)] with r hr
      rw [hr]
    | inr j => rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
