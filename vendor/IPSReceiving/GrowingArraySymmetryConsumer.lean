import GrowingMarkedPairingConsumer
import ExactSolIPS.ReflectedArraySorting

open MeasureTheory Set Matrix
open scoped BigOperators Classical Matrix Topology
namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem symmetry_det_eval_perm {n : ℕ} (f : Fin n → ℝ → ℝ)
    (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (Matrix.of (fun i j => f i (y (σ j)))).det =
      (σ.sign : ℝ) * (Matrix.of (fun i j => f i (y j))).det := by
  simpa only [Matrix.submatrix, Matrix.of_apply, id_eq, zsmul_eq_mul] using
    Matrix.det_permute' σ (Matrix.of (fun i j => f i (y j)))

private theorem symmetry_link_expansion {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (c : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    growingLinkDeterminant g c x =
      ∑ j : Fin (n+1), (-1 : ℝ)^(n+j.val) * c j *
        (Matrix.of fun i k : Fin n => g (j.succAbove i) (x k)).det := by
  rw [growingLinkDeterminant, Matrix.det_succ_row _ (Fin.last n)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply, Fin.lastCases_last, Fin.val_last, Matrix.submatrix,
    Fin.succAbove_last, Fin.lastCases_castSucc]
  have h : (Matrix.of fun i k : Fin n => g (j.succAbove k) (x i)) =
      (Matrix.of fun i k : Fin n => g (j.succAbove i) (x k)).transpose := rfl
  rw [h, Matrix.det_transpose]

theorem growingLinkDeterminant_permute_start {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (c : Fin (n+1) → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    growingLinkDeterminant g c (fun i => x (σ i)) =
      (σ.sign : ℝ) * growingLinkDeterminant g c x := by
  rw [symmetry_link_expansion, symmetry_link_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [symmetry_det_eval_perm]
  ring

theorem growingLinkDeterminant_permute_end {n : ℕ} (g : Fin (n+1) → ℝ → ℝ)
    (c : Fin (n+1) → ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin (n+1))) :
    growingLinkDeterminant (fun j => g (σ j)) (fun j => c (σ j)) x =
      (σ.sign : ℝ) * growingLinkDeterminant g c x := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => Fin.lastCases (c j) (fun k => g j (x k)) i
  change (M.submatrix id σ).det = (σ.sign : ℝ) * M.det
  simpa only [zsmul_eq_mul] using Matrix.det_permute' σ M

private theorem symmetry_sign_square {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.sign : ℝ) * (σ.sign : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-- Independent permutations at every physical row size. -/
def growingHistoryPermute (σ : ∀ n, Equiv.Perm (Fin n)) :
    (n : ℕ) → GrowingHistory n → GrowingHistory n
  | 0 => id
  | n+1 => fun h => (growingHistoryPermute σ n h.1, fun i => h.2 (σ n i))

/-- All interior signatures cancel; only the terminal signature survives
in the open growing chain. -/
theorem growingHistoryDensity_permute (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ)
    (σ : ∀ n, Equiv.Perm (Fin n)) (n : ℕ) (h : GrowingHistory n) (y : Fin n → ℝ) :
    growingHistoryDensity K v n (growingHistoryPermute σ n h) (fun i => y (σ n i)) =
      ((σ n).sign : ℝ) * growingHistoryDensity K v n h y := by
  induction n with
  | zero =>
    have hs : σ 0 = 1 := Subsingleton.elim _ _
    simp [growingHistoryDensity, hs]
  | succ n ih =>
    rcases h with ⟨h,z⟩
    simp only [growingHistoryDensity, growingHistoryPermute]
    rw [ih, growingLinkDeterminant_permute_start,
      growingLinkDeterminant_permute_end (fun j u => K n u (y j)) (fun j => v n (y j)) z (σ (n+1))]
    have hs := symmetry_sign_square (σ n)
    calc
      _ = (((σ n).sign : ℝ) * ((σ n).sign : ℝ)) *
        (((σ (n+1)).sign : ℝ) * (growingHistoryDensity K v n h z *
          growingLinkDeterminant (fun j u => K n u (y j)) (fun j => v n (y j)) z)) := by ring
      _ = _ := by rw [hs]; ring

/-- Closing the chain with its terminal determinant cancels the last sign. -/
theorem growingChainDensity_permute (K : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ → ℝ)
    (σ : ∀ n, Equiv.Perm (Fin n)) (n : ℕ) (f : Fin n → ℝ → ℝ)
    (h : GrowingHistory n × (Fin n → ℝ)) :
    growingChainDensity K v n f (growingHistoryPermute σ n h.1, fun i => h.2 (σ n i)) =
      growingChainDensity K v n f h := by
  unfold growingChainDensity
  rw [growingHistoryDensity_permute, symmetry_det_eval_perm]
  have hs := symmetry_sign_square (σ n)
  calc
    _ = (((σ n).sign : ℝ) * ((σ n).sign : ℝ)) *
      (growingHistoryDensity K v n h.1 h.2 * (Matrix.of fun i j => f i (h.2 j)).det) := by ring
    _ = _ := by rw [hs]; ring

/-- Rowwise action on the actual physical triangular array sites. -/
def growingArrayRowPermute {N : ℕ} (σ : ∀ n, Equiv.Perm (Fin n))
    (A : ReflectedArray N) : ReflectedArray N :=
  fun a => A ⟨a.1, σ (a.1.val+1) a.2⟩

theorem growingArrayUnflatten_rowPermute {N : ℕ} (σ : ∀ n, Equiv.Perm (Fin n))
    (A : ReflectedArray N) :
    growingArrayUnflatten N (growingArrayRowPermute σ A) =
      growingHistoryPermute σ (N+1) (growingArrayUnflatten N A) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [growingArrayUnflatten, growingHistoryPermute]
    congr 1
    change growingArrayUnflatten n
      (growingArrayRowPermute σ (fun a : ReflectedArraySite n => A ⟨a.1.castSucc,a.2⟩)) =
      growingHistoryPermute σ (n+1)
        (growingArrayUnflatten n (fun a : ReflectedArraySite n => A ⟨a.1.castSucc,a.2⟩))
    exact ih _

/-- The literal window density is invariant under arbitrary independent
physical-row permutations; no ordering or distinctness premise is required. -/
theorem windowArrayDensity_rowPermute {N : ℕ} (J : Interval)
    (f : Fin N → ℝ → ℝ) (σ : ∀ n, Equiv.Perm (Fin n)) (A : ReflectedArray N) :
    windowArrayDensity J f (growingArrayRowPermute σ A) = windowArrayDensity J f A := by
  have hs : growingArrayRowPermute σ A ∈ Set.univ.pi (fun _ : ReflectedArraySite N => J.carrier) ↔
      A ∈ Set.univ.pi (fun _ : ReflectedArraySite N => J.carrier) := by
    simp only [Set.mem_univ_pi]
    constructor
    · intro h a
      rcases a with ⟨r,c⟩
      simpa only [growingArrayRowPermute, Equiv.apply_symm_apply] using h ⟨r,(σ (r.val+1)).symm c⟩
    · intro h a
      exact h _
  unfold windowArrayDensity
  rw [Set.indicator_apply, Set.indicator_apply]
  rw [hs]
  split_ifs
  · rw [growingArrayUnflatten_rowPermute]
    exact growingChainDensity_permute _ _ σ N f
      ((growingArrayUnflatten N A).1, (growingArrayUnflatten N A).2)
  · rfl
private def extendPhysicalRowPermutations {N : ℕ} (σ : ReflectedRowPermutations N)
    (m : ℕ) : Equiv.Perm (Fin m) :=
  if h : 0 < m ∧ m ≤ N then
    (finCongr (show m-1+1 = m by omega)).permCongr (σ ⟨m-1,by omega⟩)
  else 1

private theorem extendPhysicalRowPermutations_apply {N : ℕ}
    (σ : ReflectedRowPermutations N) (r : Fin N) (c : Fin (r.val+1)) :
    extendPhysicalRowPermutations σ (r.val+1) c = σ r c := by
  have hr : 0 < r.val+1 ∧ r.val+1 ≤ N := by have := r.isLt; omega
  simp [extendPhysicalRowPermutations, hr]

/-- Exact production sorting API: arbitrary independent permutations on the
varying-size physical rows leave the frozen density unchanged. -/
theorem windowArrayDensity_reflectedArrayPermute {N : ℕ} (J : Interval)
    (f : Fin N → ℝ → ℝ) (σ : ReflectedRowPermutations N) (A : ReflectedArray N) :
    windowArrayDensity J f (reflectedArrayPermute σ A) = windowArrayDensity J f A := by
  have he : reflectedArrayPermute σ A = growingArrayRowPermute (extendPhysicalRowPermutations σ) A := by
    funext a
    simp only [reflectedArrayPermute, growingArrayRowPermute, extendPhysicalRowPermutations_apply]
  rw [he]
  exact windowArrayDensity_rowPermute J f _ A

/-- Each source link on ordered rows is exactly the half-open
interlacing indicator, with virtual last row and no missing sign. -/
theorem growingLinkDeterminant_ordered_indicator {n : ℕ}
    (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) (hx : Monotone x) (hy : Monotone y) :
    growingLinkDeterminant (fun j u => leftIntegralKernel 1 u (y j)) (fun _ => 1) x =
      if TwoRowInterlaces x y then 1 else 0 := by
  have he : growingLinkDeterminant (fun j u => leftIntegralKernel 1 u (y j)) (fun _ => 1) x =
      (interlacingIndicatorMatrix x y).det := by
    unfold growingLinkDeterminant
    congr 1
    funext i j
    simp [Matrix.of_apply, interlacingIndicatorMatrix, leftIntegralKernel]
  rw [he]
  exact interlacingIndicatorMatrix_det x hx y hy

private theorem growingHistoryDensity_eq_rightInterlacing_of_ordered {N : ℕ}
    (A : ReflectedArray N) (hA : ReflectedArrayOrdered A) :
    growingHistoryDensity (fun _ => leftIntegralKernel 1) (fun _ _ => 1) N
      (growingArrayUnflatten N A).1 (growingArrayUnflatten N A).2 =
      rightInterlacingHistoryDensity N (rightHistoryUnflatten N A) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simp [growingHistoryDensity, growingArrayUnflatten, rightInterlacingHistoryDensity,
        growingLinkDeterminant]
      exact Fin.lastCases_last
    | succ n =>
      let B : ReflectedArray (n+1) := fun a => A ⟨a.1.castSucc,a.2⟩
      have hB : ReflectedArrayOrdered B := fun r => hA r.castSucc
      let x : Fin (n+1) → ℝ := fun j => B ⟨Fin.last n,j⟩
      let y : Fin (n+2) → ℝ := fun j => A ⟨Fin.last (n+1),j⟩
      have hx : Monotone x := hA (Fin.last n).castSucc
      have hy : Monotone y := hA (Fin.last (n+1))
      change growingHistoryDensity (fun _ => leftIntegralKernel 1) (fun _ _ => 1) (n+1)
        (growingArrayUnflatten (n+1) B).1 (growingArrayUnflatten (n+1) B).2 *
        growingLinkDeterminant (fun j u => leftIntegralKernel 1 u (y j)) (fun _ => 1) x =
        rightInterlacingHistoryDensity (n+1) (rightHistoryUnflatten (n+1) B) *
          (if TwoRowInterlaces x y then 1 else 0)
      rw [ih B hB, growingLinkDeterminant_ordered_indicator x y hx hy]

/-- On weakly ordered rows (hence also on strictly ordered rows), the frozen
window determinant product is exactly the common array determinant
density, with its literal half-open interlacing support. -/
theorem windowArrayDensity_eq_reflectedArrayDeterminantDensity_of_ordered {N : ℕ}
    (I : Interval) (f : Fin N → ℝ → ℝ) (A : ReflectedArray N)
    (hA : ReflectedArrayOrdered A) :
    windowArrayDensity I f A = reflectedArrayDeterminantDensity I f A := by
  have hd := growingHistoryDensity_eq_rightInterlacing_of_ordered A hA
  rw [rightInterlacingHistoryDensity_eq_arrayIndicator,
    rightHistoryFlatten_unflatten] at hd
  have ht : (growingArrayUnflatten N A).2 = reflectedArrayTop A := by
    cases N with
    | zero => funext i; exact i.elim0
    | succ n =>
      funext j
      simp only [growingArrayUnflatten, reflectedArrayTop, reflectedArrayRow,
        reflectedArrayEntry, Nat.add_sub_cancel]
      rw [dite_eq_left (by constructor <;> omega)]
      rfl
  unfold windowArrayDensity growingChainDensity
  rw [Set.indicator_apply]
  unfold reflectedArrayDeterminantDensity ReflectedArraySupport
  by_cases hp : ∀ a, A a ∈ I.carrier
  · rw [ite_eq_left (by simpa only [Set.mem_univ_pi] using hp)]
    rw [hd, ht]
    by_cases hi : ReflectedArrayInterlaces A <;> simp [hp,hi]
  · rw [ite_eq_right (by simpa only [Set.mem_univ_pi] using hp)]
    simp [hp]
end
end ExactSolIPS
