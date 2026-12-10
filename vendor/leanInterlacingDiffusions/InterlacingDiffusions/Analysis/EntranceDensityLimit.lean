module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Analysis.LocalRealTaylor
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The derivative, biorthogonal, and polynomial entrance-density limits in
Appendix 6 of *Interlacing Diffusions* (arXiv:1607.07182v3).
These are pointwise limits of the source Doob transition densities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The Doob density at a fixed time and a fixed terminal configuration. -/
def doobDeterminantDensity {n : ℕ} (p : ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ)
    (t rate : ℝ) (y z : Fin n → ℝ) : ℝ :=
  Real.exp (-rate * t) * evaluationDeterminant h y *
    (evaluationDeterminant (fun j r => p r (y j)) z / evaluationDeterminant h z)

private theorem tendsto_doobDeterminantDensity_of_normalized_numerator {n : ℕ}
    {p : ℝ → ℝ → ℝ} {h : Fin n → ℝ → ℝ} {t rate x c : ℝ} {y : Fin n → ℝ}
    (hh : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : Tendsto (fun z => evaluationDeterminant (fun j r => p r (y j)) z / vandermonde z)
      (coalescingStarts n x) (𝓝 c)) :
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (Real.exp (-rate * t) * evaluationDeterminant h y *
        (c / (derivativeDeterminant h x / coalescenceFactorials n)))) := by
  have hn := (coalescenceFactorials_pos n).ne'
  have hc : Tendsto (fun _ : Fin n → ℝ => Real.exp (-rate * t) * evaluationDeterminant h y)
      (coalescingStarts n x) (𝓝 (Real.exp (-rate * t) * evaluationDeterminant h y)) :=
    tendsto_const_nhds
  have h := hc.mul
    (hp.div (tendsto_evaluationDeterminant_div_vandermonde hh) (div_ne_zero hW hn))
  refine h.congr' ((eventually_coalescingStarts_strictMono x).mono fun z hz => ?_)
  change _ * (_ / vandermonde z / (_ / vandermonde z)) = _
  rw [doobDeterminantDensity, div_div_div_cancel_right₀ (vandermonde_pos hz).ne']

/-- The Wronskian form of the entrance-density limit displayed immediately
before Lemma 6.2. -/
theorem tendsto_doobDeterminantDensity_derivative {n : ℕ}
    {p : ℝ → ℝ → ℝ} {h : Fin n → ℝ → ℝ} {t rate x : ℝ} {y : Fin n → ℝ}
    (hh : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (fun r => p r (y j)) x) :
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 (Real.exp (-rate * t) * evaluationDeterminant h y *
        (derivativeDeterminant (fun j r => p r (y j)) x / derivativeDeterminant h x))) := by
  simpa only [div_div_div_cancel_right₀ (coalescenceFactorials_pos n).ne'] using
    tendsto_doobDeterminantDensity_of_normalized_numerator (t := t) (rate := rate)
      hh hW (tendsto_evaluationDeterminant_div_vandermonde hp)

/-- A convergent common-factor Taylor expansion of the normalized heat
kernel at time `t`, with that time held fixed in `p`, `f` and `a`. -/
def HasEntranceTaylor (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a : ℕ → ℝ → ℝ)
    (x y : ℝ) : Prop :=
  ∀ᶠ r in 𝓝 x,
    Summable (fun m => a m y * (r - x) ^ m) ∧
      p r y / p x y = f r * ∑' m, a m y * (r - x) ^ m

private theorem tendsto_evaluationDeterminant_div_vandermonde_taylor {n : ℕ}
    {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {x : ℝ} {y : Fin n → ℝ}
    (hp : ∀ j, ContinuousAt (fun r => p r (y j)) x) (hp0 : ∀ j, p x (y j) ≠ 0)
    (ha : ∀ j, HasEntranceTaylor p f a x (y j)) :
    Tendsto (fun z => evaluationDeterminant (fun j r => p r (y j)) z / vandermonde z)
      (coalescingStarts n x) (𝓝 (f x ^ n * (∏ j, p x (y j)) *
        (of fun i j : Fin n => a i.val (y j)).det)) := by
  let g (j : Fin n) (r : ℝ) := ∑' m, a m (y j) * (r - x) ^ m
  have hg (j : Fin n) : HasLocalRealTaylor (g j) (fun m => a m (y j)) x :=
    (ha j).mono fun _ hr => hr.1.hasSum
  have hfactor (j : Fin n) : ∀ᶠ r in 𝓝 x, p r (y j) = f r * g j r * p x (y j) :=
    (ha j).mono fun _ hr => (div_eq_iff (hp0 j)).mp hr.2
  have hf (j : Fin n) : ContinuousAt f x := by
    have hg0 : g j x ≠ 0 := by
      intro hz
      exact hp0 j (by simpa [hz] using mem_of_mem_nhds (hfactor j))
    have hgc := (hg j).analyticAt.continuousAt
    refine (((hp j).div_const (p x (y j))).div hgc hg0).congr ?_
    filter_upwards [ha j, hgc.eventually_ne hg0] with r hr hgr
    change (p r (y j) / p x (y j)) / g j r = f r
    rw [hr.2]
    exact mul_div_cancel_right₀ (f r) hgr
  have hfprod : Tendsto (fun z : Fin n → ℝ => ∏ i, f (z i)) (coalescingStarts n x)
      (𝓝 (f x ^ n)) := by
    simpa using tendsto_finsetProd Finset.univ
      (fun i _ => (hf i).tendsto.comp (tendsto_coalescingStarts_apply x i))
  have hjet : Tendsto (fun z => evaluationDeterminant g z / vandermonde z)
      (coalescingStarts n x) (𝓝 (of fun i j : Fin n => a i.val (y j)).det) := by
    have h := tendsto_evaluationDeterminant_div_vandermonde_jet
      (fun j => (hg j).analyticAt.contDiffAt)
    rw [show (of fun i j : Fin n => iteratedDeriv i.val (g j) x /
        (i.val.factorial : ℝ)) = of (fun i j : Fin n => a i.val (y j)) by
      ext i j
      exact ((hg j).coeff_eq_iteratedDeriv_div_factorial i.val).symm] at h
    exact h
  have hfactor' : ∀ᶠ z : Fin n → ℝ in coalescingStarts n x,
      ∀ i j, p (z i) (y j) = f (z i) * g j (z i) * p x (y j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (tendsto_coalescingStarts_apply x i).eventually (hfactor j)
  refine ((hfprod.mul tendsto_const_nhds).mul hjet).congr' (hfactor'.mono fun z hz => ?_)
  have he : evaluationDeterminant (fun j r => p r (y j)) z =
      (∏ i, f (z i)) * (∏ j, p x (y j)) * evaluationDeterminant g z := by
    unfold evaluationDeterminant
    rw [show (of (fun i j => p (z i) (y j))) =
        of (fun i j => f (z i) *
          (of (fun a b => p x (y b) * (of (fun a b => g b (z a))) a b)) i j) by
      ext i j
      simp only [Matrix.of_apply, hz i j]
      ring]
    rw [Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]
  change _ = evaluationDeterminant (fun j r => p r (y j)) z / vandermonde z
  rw [he, mul_div_assoc]

/-- Lemma 6.2, the biorthogonal formula with its exact normalization.
The factorial product comes from the Wronskian in the denominator. -/
theorem lemma62_biorthogonal {n : ℕ} {p : ℝ → ℝ → ℝ} {h : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {t rate x : ℝ} {y : Fin n → ℝ}
    (hh : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ j, ContinuousAt (fun r => p r (y j)) x) (hp0 : ∀ j, p x (y j) ≠ 0)
    (ha : ∀ j, HasEntranceTaylor p f a x (y j)) :
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 ((Real.exp (-rate * t) * f x ^ n * coalescenceFactorials n /
          derivativeDeterminant h x) * evaluationDeterminant h y *
        (of fun i j : Fin n => a i.val (y j)).det * ∏ j, p x (y j))) := by
  have h := tendsto_doobDeterminantDensity_of_normalized_numerator (t := t) (rate := rate)
    hh hW (tendsto_evaluationDeterminant_div_vandermonde_taylor hp hp0 ha)
  convert h using 2
  rw [div_div_eq_mul_div]
  ring

/-- Lemma 6.2, the polynomial formula when the Taylor coefficients are
monomials in the terminal coordinate times constants. -/
theorem lemma62_polynomial {n : ℕ} {p : ℝ → ℝ → ℝ} {h : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {a : ℕ → ℝ → ℝ} {b : ℕ → ℝ} {t rate x : ℝ} {y : Fin n → ℝ}
    (hh : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ j, ContinuousAt (fun r => p r (y j)) x) (hp0 : ∀ j, p x (y j) ≠ 0)
    (ha : ∀ j, HasEntranceTaylor p f a x (y j))
    (hb : ∀ m j, a m (y j) = (y j) ^ m * b m) :
    Tendsto (doobDeterminantDensity p h t rate y) (coalescingStarts n x)
      (𝓝 ((Real.exp (-rate * t) * f x ^ n * coalescenceFactorials n /
          derivativeDeterminant h x * ∏ i : Fin n, b i.val) *
        evaluationDeterminant h y * vandermonde y * ∏ j, p x (y j))) := by
  have h := lemma62_biorthogonal (t := t) (rate := rate) hh hW hp hp0 ha
  have hv : (of fun i j : Fin n => a i.val (y j)).det =
      (∏ i : Fin n, b i.val) * vandermonde y := by
    rw [show (of fun i j : Fin n => a i.val (y j)) =
        of (fun i j => b i.val * ((Matrix.vandermonde y)ᵀ) i j) by
      ext i j
      simp only [Matrix.of_apply, transpose_apply, Matrix.vandermonde_apply, hb, mul_comm]]
    rw [Matrix.det_mul_column, Matrix.det_transpose]
    rfl
  rw [hv] at h
  convert h using 2
  ring

end InterlacingDiffusions
