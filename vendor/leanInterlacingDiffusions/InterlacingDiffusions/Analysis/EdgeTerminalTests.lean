module

public import InterlacingDiffusions.Analysis.BlockProductTests
public import InterlacingDiffusions.Analysis.EdgeHigherGeneratorBounds

/-! Terminal product tests supported inside a separated chamber box allow
derivatives to be moved to the test before removing spatial stops. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff BigOperators

namespace InterlacingDiffusions.Analysis

private theorem tsupport_iteratedDeriv_subset {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Transfer an arbitrary finite number of terminal derivatives onto a
smooth test supported away from both endpoints of its coordinate box. -/
theorem setIntegral_mul_iteratedTerminalDeriv_eq
    {l u : ℝ} (hlu : l ≤ u) {I : Set ℝ} (hI : IsOpen I) (hbox : Icc l u ⊆ I)
    {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupport : tsupport f ⊆ Ioo l u)
    (hq : ContDiffOn ℝ ∞ q I) (n : ℕ) :
    (∫ x in Icc l u, f x * iteratedDeriv n q x) =
      (-1 : ℝ)^n * ∫ x in Icc l u, iteratedDeriv n f x * q x := by
  have hfder (m : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((hf.of_le (show (m : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiable_iteratedDeriv' m x).hasDerivAt
  have hSmooth (m : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv m q) I := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hq
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ((contDiffOn_infty_iff_deriv_of_isOpen hI).mp ih).2
  have hqder (m : ℕ) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (iteratedDeriv m q) (iteratedDeriv (m+1) q x) x := by
    have ho := (hSmooth m).contDiffAt (hI.mem_nhds hx)
    rw [iteratedDeriv_succ]
    exact (ho.differentiableAt (by simp)).hasDerivAt
  have hB (m : ℕ) :
      iteratedDeriv m f l = 0 ∧ iteratedDeriv m f u = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport
      (fun h => lt_irrefl l (hSupport (tsupport_iteratedDeriv_subset m h)).1),
      image_eq_zero_of_notMem_tsupport
      (fun h => lt_irrefl u (hSupport (tsupport_iteratedDeriv_subset m h)).2)⟩
  suffices h : ∀ m : ℕ,
      (∫ x in Icc l u, iteratedDeriv m f x * iteratedDeriv n q x) =
        (-1 : ℝ)^n * ∫ x in Icc l u, iteratedDeriv (m+n) f x * q x by
    simpa using h 0
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    rw [setIntegral_mul_terminalDeriv_eq_neg hlu (iteratedDeriv m f) (iteratedDeriv (m+1) f)
      (iteratedDeriv n q) (iteratedDeriv (n+1) q) (fun x _ => hfder m x)
      (fun x hx => hqder n x (hbox hx))
      (hf.continuous_iteratedDeriv (m+1) (by simp)).continuousOn
      ((edgeHigher_continuousOn_iteratedDeriv hI hq (n+1)).mono hbox) (hB m).1 (hB m).2,
      ih (m+1),show m+1+n = m+(n+1) by omega, pow_succ, mul_neg_one, neg_mul]

/-- The weighted nonpositive-order column is bounded by the norm of the
test derivative and the nonnegative scalar mass on the terminal box. -/
theorem norm_setIntegral_mul_iteratedTerminalDeriv_le
    {l u : ℝ} (hlu : l ≤ u) {I : Set ℝ} (hI : IsOpen I) (hbox : Icc l u ⊆ I)
    {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupport : tsupport f ⊆ Ioo l u)
    (hq : ContDiffOn ℝ ∞ q I) (hn : ∀ x ∈ Icc l u, 0 ≤ q x)
    (n : ℕ) {M : ℝ} (hM : ∀ x ∈ Icc l u, ‖iteratedDeriv n f x‖ ≤ M) :
    ‖∫ x in Icc l u, f x * iteratedDeriv n q x‖ ≤ M * ∫ x in Icc l u, q x := by
  rw [setIntegral_mul_iteratedTerminalDeriv_eq hlu hI hbox hf hSupport hq n,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hi := (hq.continuousOn.mono hbox).integrableOn_compact (μ := volume) isCompact_Icc
  convert norm_setIntegral_mul_le_mul_absMass (iteratedDeriv n f) q hM hi using 2
  exact (setIntegral_congr_fun measurableSet_Icc (fun x hx => abs_of_nonneg (hn x hx))).symm

end InterlacingDiffusions.Analysis
