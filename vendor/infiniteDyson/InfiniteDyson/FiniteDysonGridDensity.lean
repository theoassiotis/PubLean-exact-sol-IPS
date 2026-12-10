module

public import InfiniteDyson.FiniteDysonGridLaw
public import InfiniteDyson.FiniteGaussianAntisymmetrization

/-! Telescoping the Dyson density on the Gaussian grid and transferring it
to ordinary Lebesgue integrals on the joint strict row chamber. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InfiniteDyson

/-- The previous grid value, with the deterministic initial value prepended. -/
def finiteGridPrevious {E : Type*} {m : ℕ} (x : E) (y : Fin m → E) (i : Fin m) : E :=
  (Fin.cons (α := fun _ : Fin (m+1) => E) x y) i.castSucc

/-- Elapsed times in the order of a grid of positive observation times. -/
def finiteGridElapsed {m : ℕ} (t : Fin m → Time) (i : Fin m) : Time :=
  t i - finiteGridPrevious 0 t i

theorem finiteGridPrevious_castSucc {E : Type*} {m : ℕ} (x : E) (y : Fin (m+1) → E)
    (i : Fin m) :
    finiteGridPrevious x y i.castSucc = finiteGridPrevious x (y ∘ Fin.castSucc) i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

theorem finiteGridPrevious_last {E : Type*} {m : ℕ} (x : E) (y : Fin (m+1) → E) :
    finiteGridPrevious x y (Fin.last m) = finiteGridLast x m (y ∘ Fin.castSucc) := by
  cases m <;> rfl

theorem finiteGridElapsed_castSucc {m : ℕ} (t : Fin (m+1) → Time) (i : Fin m) :
    finiteGridElapsed t i.castSucc = finiteGridElapsed (t ∘ Fin.castSucc) i := by
  simp only [finiteGridElapsed, finiteGridPrevious_castSucc, Function.comp_def]

theorem finiteGridElapsed_last {m : ℕ} (t : Fin (m+1) → Time) :
    finiteGridElapsed t (Fin.last m) = t (Fin.last m) - finiteGridLast 0 m (t ∘ Fin.castSucc) := by
  simp only [finiteGridElapsed, finiteGridPrevious_last]

theorem gaussianDysonChamberDensity_ne_top {n : ℕ} (v : Time) (x y : StrictY n) :
    gaussianDysonChamberDensity v x y ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (chamberVandermonde_pos_finite n x).1.ne')

theorem gaussianDysonChamberDensity_toReal {n : ℕ} (v : Time) (x y : StrictY n) :
    (gaussianDysonChamberDensity v x y).toReal =
      determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val *
        (vandermonde y.val / vandermonde x.val) := by
  simp only [gaussianDysonChamberDensity, chamberVandermonde, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (vandermonde_pos x.property).le,
    ENNReal.toReal_ofReal (vandermonde_pos y.property).le,
    ENNReal.toReal_ofReal (gaussian_determinant_nonneg x.val y.val v
      x.property.monotone y.property.monotone)]

theorem finiteGaussianDysonGridDensity_ne_top {n : ℕ} (x : StrictY n)
    (m : ℕ) (t : Fin m → Time) (y : Fin m → StrictY n) :
    finiteGaussianDysonGridDensity x m t y ≠ ⊤ := by
  induction m with
  | zero => exact ENNReal.one_ne_top
  | succ m ih =>
    exact ENNReal.mul_ne_top (ih _ _) (gaussianDysonChamberDensity_ne_top _ _ _)

/-- The adjacent Vandermonde ratios telescope, leaving exactly one
terminal factor divided by the starting Vandermonde. -/
theorem finiteGaussianDysonGridDensity_toReal_prod {n : ℕ} (x : StrictY n)
    (m : ℕ) (t : Fin m → Time) (y : Fin m → StrictY n) :
    (finiteGaussianDysonGridDensity x m t y).toReal =
      (∏ k, determinantKernel (fun a b => gaussianPDFReal a (finiteGridElapsed t k) b)
        (finiteGridPrevious x y k).val (y k).val) *
        (vandermonde (finiteGridLast x m y).val / vandermonde x.val) := by
  induction m with
  | zero => simp [finiteGaussianDysonGridDensity, finiteGridLast, (vandermonde_pos x.property).ne']
  | succ m ih =>
    rw [finiteGaussianDysonGridDensity, ENNReal.toReal_mul, gaussianDysonChamberDensity_toReal,
      ih, Fin.prod_univ_castSucc]
    simp only [finiteGridElapsed_castSucc, finiteGridPrevious_castSucc,
      finiteGridElapsed_last, finiteGridPrevious_last, Function.comp_apply]
    rw [show finiteGridLast x (m+1) y = y (Fin.last m) from rfl]
    have hprev := (vandermonde_pos (finiteGridLast x m (y ∘ Fin.castSucc)).property).ne'
    field_simp [hprev, (vandermonde_pos x.property).ne']

private theorem finiteChronologicalTerminalRow_eq_gridLast {m n : ℕ} (x : StrictY n)
    (y : Fin m → StrictY n) :
    finiteChronologicalTerminalRow m x.val (fun k => (y k).val) = (finiteGridLast x m y).val := by
  cases m with
  | zero => rfl
  | succ m => exact finiteChronologicalTerminalRow_eq_last _ _

theorem finiteGaussianDysonGridDensity_toReal {n : ℕ} (x : StrictY n)
    (m : ℕ) (t : Fin m → Time) (y : Fin m → StrictY n) :
    (finiteGaussianDysonGridDensity x m t y).toReal =
      finiteKilledChainWeight (fun k a b => gaussianPDFReal a (finiteGridElapsed t k) b)
        x.val (fun k => (y k).val) / vandermonde x.val := by
  rw [finiteGaussianDysonGridDensity_toReal_prod, finiteKilledChainWeight_eq_prod,
    finiteChronologicalTerminalRow_eq_gridLast, mul_div_assoc]
  simp_rw [finiteChronologicalPreviousRow_eq_cons, finiteGridPrevious]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  cases m with
  | zero => exact k.elim0
  | succ m =>
    congr 1
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl

end InfiniteDyson
