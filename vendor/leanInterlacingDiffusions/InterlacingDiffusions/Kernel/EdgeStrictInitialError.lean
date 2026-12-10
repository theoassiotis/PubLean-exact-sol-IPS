module

public import InterlacingDiffusions.Kernel.StrictInitialTrace
public import InterlacingDiffusions.Analysis.EdgeHigherInversePower
import Mathlib.Tactic

/-! Uniform finite-permutation elimination from scalar edge estimates.
The ordered index type may be order-dual for the upper edge. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Matrix
open scoped NNReal Topology BigOperators
namespace InterlacingDiffusions
open Analysis

theorem edgeFinite_uniform_invPowerBound {κ X : Type*} [Fintype κ]
    {K : Set ℝ} (f : κ → ℝ≥0 → X → ℝ → ℝ)
    (hf : ∀i,EdgeHigherInvPowerBound K (f i)) :
    ∃ C : ℝ,0≤C ∧ ∃ d : ℕ,∀i t,0<t → t≤1 → ∀x z,z∈K → ‖f i t x z‖≤C/(t:ℝ)^d := by
  classical
  have hi (i : κ) : EdgeHigherInvPowerBound K (fun t x z => ‖f i t x z‖) := by
    obtain ⟨C,hC,d,hb⟩ := hf i
    exact ⟨C,hC,d,fun t ht ht1 x z hz => by simpa only [norm_norm] using hb t ht ht1 x z hz⟩
  obtain ⟨C,hC,d,hb⟩ := EdgeHigherInvPowerBound.finset_sum Finset.univ
    (fun i t x z => ‖f i t x z‖) (fun i _ => hi i)
  refine ⟨C,hC,d,?_⟩
  intro i t ht ht1 x z hz
  have hs : ‖f i t x z‖≤∑j : κ,‖f j t x z‖ :=
    Finset.single_le_sum (f := fun j => ‖f j t x z‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hp := hb t ht ht1 x z hz
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at hp
  exact hs.trans hp

/-- A common scalar inverse-power envelope and arbitrarily small forbidden
entries give an actual O(t) determinant-minus-diagonal error, uniformly over
all starts with the prescribed positive gap and all ordered terminal states. -/
theorem edgeStrict_det_initial_error_of_entry_bounds
    {κ : Type*} [Fintype κ] [ordκ : LinearOrder κ] [decκ : DecidableEq κ] {K : Set ℝ}
    (S : κ → κ → ℝ≥0 → ℝ → ℝ → ℝ)
    (hInv : ∀i j,EdgeHigherInvPowerBound K (fun t (x : K) z => S i j t x.val z))
    {δ : ℝ} (hδ : 0<δ)
    (hSep : ∀ (i j : κ), ∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧
      ∀ (N : ℕ) (t : ℝ≥0), 0 < t → t ≤ 1 → ∀ (x : ℝ), x ∈ K → ∀ (y : ℝ), y ∈ K →
        ((i < j ∧ x + δ < y) ∨ (j < i ∧ y < x - δ)) → |S i j t x y| ≤ C N * (t:ℝ)^N) :
    ∃ C : ℝ,0≤C ∧ ∀t,0<t → t≤1 → ∀x y : κ → ℝ,
      (∀i,x i∈K) → (∀i,y i∈K) →
      (∀i j,i<j → 2*δ<x j-x i) → Monotone y →
      |(Matrix.of (fun i j => S i j t (x i) (y j))).det-∏i,S i i t (x i) (y i)|≤C*(t:ℝ) := by
  classical
  have hDec : decκ = ordκ.toDecidableEq := Subsingleton.elim _ _
  cases hDec
  obtain ⟨R,hR,d,hRbound⟩ := edgeFinite_uniform_invPowerBound
    (fun ij : κ×κ => fun t (x : K) z => S ij.1 ij.2 t x.val z) (fun ij => hInv ij.1 ij.2)
  choose C hC hCb using hSep
  let N := d*(Fintype.card κ-1)+1
  let B := ∑ij : κ×κ,C ij.1 ij.2 N
  have hB : 0≤B := Finset.sum_nonneg fun _ _ => hC _ _ _
  have hCB (i j : κ) : C i j N≤B :=
    Finset.single_le_sum (fun ij _ => hC ij.1 ij.2 N) (Finset.mem_univ (i,j))
  refine ⟨(Fintype.card κ).factorial*(R^(Fintype.card κ-1)*B),by positivity,?_⟩
  intro t ht ht1 x y hx hy hGap hMon
  have htR : 0<(t:ℝ) := NNReal.coe_pos.mpr ht
  have hentry (i j : κ) : |S i j t (x i) (y j)|≤R/(t:ℝ)^d := by
    simpa only [Real.norm_eq_abs] using hRbound (i,j) t ht ht1 ⟨x i,hx i⟩ (y j) (hy j)
  have hsmall (i j : κ)
      (h : (i < j ∧ x i + δ < y j) ∨ (j < i ∧ y j < x i - δ)) :
      |S i j t (x i) (y j)|≤B*(t:ℝ)^N :=
    (hCb i j N t ht ht1 (x i) (hx i) (y j) (hy j) h).trans
      (mul_le_mul_of_nonneg_right (hCB i j) (by positivity))
  have he := abs_det_sub_diagonal_le_forbidden_gap x y hMon δ hGap
    (Matrix.of (fun i j => S i j t (x i) (y j)))
    (div_nonneg hR (by positivity)) (mul_nonneg hB (by positivity)) hentry hsmall
  apply he.trans_eq
  dsimp only [N]
  rw [div_pow,← pow_mul,pow_add,pow_one]
  field_simp [htR.ne']

end InterlacingDiffusions
