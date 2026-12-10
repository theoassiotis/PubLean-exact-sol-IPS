module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic

/-! Parseval for a half-time Gram density and compact-uniform convergence
of its spectral series. These arguments apply to the actual lifetime and
reflected speed densities in §3.9.1 of arXiv:1607.07182v3. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped NNReal Topology InnerProductSpace

namespace InterlacingDiffusions

/-- Parseval expands a Gram density at half-time into products of the
real pointwise coordinates of an orthonormal eigenbasis. -/
theorem hasSum_halfTimeRiesz_spectral {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : ℝ≥0 → X → H) (e : HilbertBasis ℕ ℂ H) (φ : ℕ → X → ℝ) (lam : ℕ → ℝ)
    (hEval : ∀ j (t : ℝ≥0), 0 < t → ∀ x,
      inner ℂ (Q t x) (e j) = ((Real.exp (-lam j*(t : ℝ))*φ j x : ℝ) : ℂ))
    {t : ℝ≥0} (ht : 0 < t) (x y : X) :
    HasSum (fun j => Real.exp (-lam j*(t : ℝ))*φ j x*φ j y)
      (inner ℂ (Q (t/2) x) (Q (t/2) y)).re := by
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  have hY (j : ℕ) : inner ℂ (e j) (Q s y) =
      ((Real.exp (-lam j*(s : ℝ))*φ j y : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hEval j s hs y]
    simp only [Complex.conj_ofReal]
  have hParseval := (e.hasSum_inner_mul_inner (Q s x) (Q s y)).mapL Complex.reCLM
  change HasSum _ (Complex.reCLM (inner ℂ (Q s x) (Q s y)))
  convert hParseval using 1
  ext j
  change Real.exp (-lam j*(t : ℝ))*φ j x*φ j y =
    Complex.reCLM (inner ℂ (Q s x) (e j)*inner ℂ (e j) (Q s y))
  rw [hEval j s hs x,hY j,← Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re]
  rw [mul_mul_mul_comm,← Real.exp_add]
  have htime : (s : ℝ) + (s : ℝ) = t := by
    exact_mod_cast add_halves t
  rw [← mul_add,htime,mul_assoc]

/-- Diagonal convergence controls off-diagonal Gram-series errors.
Dini's theorem on a compact diagonal gives uniform convergence on
the corresponding square. -/
theorem tendstoUniformlyOn_of_spectralGramSeries {X : Type*} [TopologicalSpace X]
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (φ : ℕ → X → ℝ)
    (hcφ : ∀ j, Continuous (φ j)) (q : X → X → ℝ)
    (hlimDiag : Continuous (fun x : X => q x x))
    (hlim : ∀ x y, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, w j*φ j x*φ j y)
      atTop (𝓝 (q x y)))
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (N : ℕ) (z : X × X) =>
        ∑ j ∈ Finset.range N, w j*φ j z.1*φ j z.2)
      (fun z : X × X => q z.1 z.2) atTop (K ×ˢ K) := by
  let term (j : ℕ) (x y : X) := w j * φ j x * φ j y
  let partialSum (N : ℕ) (x y : X) := ∑ j ∈ Finset.range N, term j x y
  have hdiag (N : ℕ) : Continuous (fun x : X => partialSum N x x) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (hcφ j)).mul (hcφ j)
  have hmono (x : X) : Monotone (fun N => partialSum N x x) := by
    intro N M hNM
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNM)
      (fun j _ _ => ?_)
    change 0 ≤ w j * φ j x * φ j x
    rw [mul_assoc]
    exact mul_nonneg (hw j) (mul_self_nonneg (φ j x))
  have hDini : TendstoUniformlyOn (fun N x => partialSum N x x)
      (fun x : X => q x x) atTop K :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto hK (fun N => (hdiag N).continuousOn)
      (fun x _ => hmono x) hlimDiag.continuousOn (fun x _ => hlim x x)
  have hterm (j : ℕ) (x y : X) :
      |term j x y| ≤ (term j x x + term j y y)/2 := by
    let u := φ j x
    let v := φ j y
    have huv : |u| * |v| ≤ (u*u + v*v)/2 := by
      nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    change |w j*u*v| ≤ (w j*u*u + w j*v*v)/2
    calc
      |w j*u*v| = w j*(|u| * |v|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hw j), mul_assoc]
      _ ≤ w j*((u*u + v*v)/2) := mul_le_mul_of_nonneg_left huv (hw j)
      _ = (w j*u*u + w j*v*v)/2 := by ring
  have hfinite {N M : ℕ} (hNM : N ≤ M) (x y : X) :
      |partialSum M x y - partialSum N x y| ≤
        ((partialSum M x x - partialSum N x x) + (partialSum M y y - partialSum N y y))/2 := by
    dsimp only [partialSum]
    rw [← Finset.sum_Ico_eq_sub (fun j => term j x y) hNM,
      ← Finset.sum_Ico_eq_sub (fun j => term j x x) hNM,
      ← Finset.sum_Ico_eq_sub (fun j => term j y y) hNM,
      ← Finset.sum_add_distrib, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j x y)
  have herr (N : ℕ) (x y : X) :
      |q x y - partialSum N x y| ≤
        ((q x x - partialSum N x x) + (q y y - partialSum N y y))/2 :=
    le_of_tendsto_of_tendsto ((hlim x y).sub_const _).abs
      ((((hlim x x).sub_const _).add ((hlim y y).sub_const _)).div_const 2)
      ((eventually_ge_atTop N).mono fun _ hNM => hfinite hNM x y)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDini ε hε] with N hN z hz
  have hx := hN z.1 hz.1
  have hy := hN z.2 hz.2
  simp only [Real.dist_eq] at hx hy ⊢
  have hx' := le_abs_self (q z.1 z.1 - partialSum N z.1 z.1)
  have hy' := le_abs_self (q z.2 z.2 - partialSum N z.2 z.2)
  exact (herr N z.1 z.2).trans_lt (by linarith)

end InterlacingDiffusions
