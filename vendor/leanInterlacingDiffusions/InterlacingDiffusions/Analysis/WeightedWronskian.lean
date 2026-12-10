module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! The recursive weighted integral system (45) and its Wronskian (46)
in arXiv:1607.07182v3, §3.10, paper. -/

@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open scoped BigOperators Topology ContDiff

namespace InterlacingDiffusions.Analysis

/-- Derivative rows and function columns, starting at derivative order zero. -/
def derivativeMatrix {n : ℕ} (f : Fin n → ℝ → ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => iteratedDeriv i.val (f j) x)

/-- Prefixing the constant function one to the primitives of a system. -/
def primitiveSystem {n : ℕ} (f : Fin n → ℝ → ℝ) (c : ℝ) : Fin (n+1) → ℝ → ℝ :=
  Fin.cases (fun _ => 1) (fun j x => ∫ s in c..x, f j s)

/-- The actual nested interval integrals in source equation (45). -/
def weightedSystem : (n : ℕ) → (Fin n → ℝ → ℝ) → ℝ → Fin n → ℝ → ℝ
  | 0, _, _ => Fin.elim0
  | n+1, w, c => fun j x => w 0 x * primitiveSystem (weightedSystem n (fun i => w i.succ) c) c j x

/-- Leibniz' rule factors a common multiplier through a lower triangular
matrix with constant diagonal equal to that multiplier. -/
theorem derivativeMatrix_mul {n : ℕ} (g : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ (n-1 : ℕ) g x) (hf : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (f j) x) :
    derivativeMatrix (fun j y => g y * f j y) x =
      (Matrix.of (fun i k : Fin n => (i.val.choose k.val : ℝ) *
        iteratedDeriv (i.val-k.val) g x)) * derivativeMatrix f x := by
  ext i j
  have hi : (i.val : ℕ∞ω) ≤ (n-1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt i.isLt
  have hp := iteratedDeriv_mul ((hf j).of_le hi) (hg.of_le hi)
  change iteratedDeriv i.val (fun y => g y * f j y) x = _
  rw [show (fun y => g y * f j y) = (f j * g) by funext y; simp [mul_comm], hp]
  simp only [Matrix.mul_apply, derivativeMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => (i.val.choose k : ℝ) *
    iteratedDeriv (i.val-k) g x * iteratedDeriv k (f j) x)]
  symm
  calc
    _ = ∑ k ∈ Finset.range n, (i.val.choose k : ℝ) * iteratedDeriv k (f j) x *
        iteratedDeriv (i.val-k) g x := by apply Finset.sum_congr rfl; intro k hk; ring
    _ = ∑ k ∈ Finset.range (i.val+1), (i.val.choose k : ℝ) * iteratedDeriv k (f j) x *
        iteratedDeriv (i.val-k) g x := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hkn hki
      have hk : i.val < k := by simp only [Finset.mem_range] at hki; omega
      simp [Nat.choose_eq_zero_of_lt hk]

/-- Common-factor identity for an actual derivative Wronskian. -/
theorem det_derivativeMatrix_mul {n : ℕ} (g : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ (n-1 : ℕ) g x) (hf : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (f j) x) :
    (derivativeMatrix (fun j y => g y * f j y) x).det =
      g x ^ n * (derivativeMatrix f x).det := by
  rw [derivativeMatrix_mul g f x hg hf, Matrix.det_mul]
  congr 1
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    simp [Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]

/-- The ordinary FTC on an open interval, for the actual oriented integral. -/
theorem hasDerivAt_weightedPrimitive {I : Set ℝ} (hI : IsOpen I) (hIc : OrdConnected I)
    {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    HasDerivAt (fun y => ∫ s in c..y, f s) (f x) x := by
  have hfx : ContinuousAt f x := hf.continuousAt (hI.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hIc.uIcc_subset hc hx)).intervalIntegrable) (ContinuousOn.stronglyMeasurableAtFilter hI hf x hx) hfx

/-- Integrating every column and prefixing one drops one derivative row. -/
theorem det_derivativeMatrix_primitiveSystem {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) I) :
    (derivativeMatrix (primitiveSystem f c) x).det = (derivativeMatrix f x).det := by
  have hd (j : Fin n) : EqOn (deriv (fun y => ∫ s in c..y, f j s)) (f j) I :=
    fun y hy => (hasDerivAt_weightedPrimitive hI hIc hc hy (hf j)).deriv
  let A := derivativeMatrix (primitiveSystem f c) x
  have hcol (i : Fin n) : A i.succ 0 = 0 := by
    simp [A,derivativeMatrix,primitiveSystem,iteratedDeriv_const]
  have hminor : A.submatrix Fin.succ Fin.succ = derivativeMatrix f x := by
    ext i j
    change iteratedDeriv (i.val+1) (fun y => ∫ s in c..y, f j s) x = iteratedDeriv i.val (f j) x
    rw [iteratedDeriv_succ']
    exact (hd j).iteratedDeriv_of_isOpen hI i.val hx
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hcol,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,
    one_mul,Fin.succAbove_zero]
  rw [hminor]
  simp [A,derivativeMatrix,primitiveSystem]

/-- A primitive gains precisely one continuous derivative on an open interval. -/
theorem contDiffOn_weightedPrimitive {m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f I) :
    ContDiffOn ℝ (m+1 : ℕ) (fun y => ∫ s in c..y, f s) I := by
  rw [show ((m+1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω)+1 by simp,
    contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun x hx => (hasDerivAt_weightedPrimitive hI hIc hc hx hf.continuousOn).differentiableAt.differentiableWithinAt,
    ?_, ?_⟩
  · intro h; simp at h
  · exact hf.congr (fun x hx => (hasDerivAt_weightedPrimitive hI hIc hc hx hf.continuousOn).deriv)

/-- The prefixed primitive system gains one continuous derivative. -/
theorem contDiffOn_primitiveSystem {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c : ℝ} (hc : c ∈ I) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ m (f j) I) :
    ∀ j, ContDiffOn ℝ (m+1 : ℕ) (primitiveSystem f c j) I := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact contDiffOn_const
  · exact contDiffOn_weightedPrimitive hI hIc hc (hf j)

/-- The source regularity orders suffice: the last weight is merely
continuous and each outer integration restores one derivative. -/
theorem weightedSystem_contDiffOn {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c : ℝ} (hc : c ∈ I) (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I) :
    ∀ j, ContDiffOn ℝ (n-1 : ℕ) (weightedSystem n w c j) I := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    have hw0 : ContDiffOn ℝ n (w 0) I := by simpa using hw 0
    have hwt : ∀ i : Fin n, ContDiffOn ℝ (n-1-i.val : ℕ) (w i.succ) I := by
      intro i
      convert hw i.succ using 1
      congr 1
      simp only [Fin.val_succ]
      omega
    have htail := ih (fun i => w i.succ) hwt
    cases n with
    | zero =>
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa [weightedSystem,primitiveSystem] using hw0
    | succ m =>
      have hp := contDiffOn_primitiveSystem hI hIc hc _ htail
      intro j
      simpa only [Nat.add_sub_cancel,weightedSystem] using hw0.mul (hp j)

/-- Exact Wronskian formula (46) for the actual nested integrals (45).
With zero-based weights the exponent is `n-i.val`. -/
theorem weightedSystem_wronskian_eq {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I) :
    (derivativeMatrix (weightedSystem n w c) x).det = ∏ i, (w i x) ^ (n-i.val) := by
  induction n with
  | zero => simp [derivativeMatrix]
  | succ n ih =>
    have hwt : ∀ i : Fin n, ContDiffOn ℝ (n-1-i.val : ℕ) (w i.succ) I := by
      intro i
      convert hw i.succ using 1
      congr 1
      simp only [Fin.val_succ]
      omega
    have htail := weightedSystem_contDiffOn hI hIc hc (fun i => w i.succ) hwt
    have hp : ∀ j, ContDiffOn ℝ n
        (primitiveSystem (weightedSystem n (fun i => w i.succ) c) c j) I := by
      cases n with
      | zero =>
        intro j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        exact contDiffOn_const
      | succ m =>
        simpa only [Nat.add_sub_cancel] using contDiffOn_primitiveSystem hI hIc hc _ htail
    have hg : ContDiffAt ℝ n (w 0) x := by
      have h := (hw 0).contDiffAt (hI.mem_nhds hx)
      simpa using h
    change (derivativeMatrix (fun j y => w 0 y *
      primitiveSystem (weightedSystem n (fun i => w i.succ) c) c j y) x).det = _
    rw [det_derivativeMatrix_mul _ _ x (by simpa using hg)
      (fun j => by simpa using (hp j).contDiffAt (hI.mem_nhds hx))]
    rw [det_derivativeMatrix_primitiveSystem hI hIc hc hx _ (fun j => (htail j).continuousOn),
      ih _ hwt, Fin.prod_univ_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    simp

/-- In particular, positive source weights give a strictly positive denominator. -/
theorem weightedSystem_wronskian_pos {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x) :
    0 < (derivativeMatrix (weightedSystem n w c) x).det := by
  rw [weightedSystem_wronskian_eq hI hIc hc hx w hw]
  exact Finset.prod_pos (fun i _ => pow_pos (hwpos i) _)

/-- The denominator in the source confluent determinant cannot vanish. -/
theorem weightedSystem_wronskian_ne_zero {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : OrdConnected I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I)
    (w : Fin n → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ (n-1-i.val : ℕ) (w i) I)
    (hwpos : ∀ i, 0 < w i x) :
    (Matrix.of (fun i j : Fin n => iteratedDeriv i.val (weightedSystem n w c j) x)).det ≠ 0 :=
  ne_of_gt (weightedSystem_wronskian_pos hI hIc hc hx w hw hwpos)

end InterlacingDiffusions.Analysis
