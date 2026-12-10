module

public import InterlacingDiffusions.Analysis.EdgeHigherInversePower
import Mathlib.Tactic

/-! A one-dimensional elliptic bootstrap for actual generator chains.
The zeroth and first spatial estimates are explicit inputs; all higher
inverse-power estimates are consequences of the displayed classical ODE. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped NNReal Topology ContDiff
namespace InterlacingDiffusions.Analysis

lemma edgeHigher_continuousOn_iteratedDeriv {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (n : ℕ) : ContinuousOn (iteratedDeriv n f) I := by
  have hc := hf.continuousOn_iteratedDerivWithin (m := n) (by simp) hI.uniqueDiffOn
  exact hc.congr fun x hx => (iteratedDerivWithin_of_isOpen hI hx).symm

/-- Smooth coefficient ODE chains propagate polynomial inverse-time bounds
to every finite spatial derivative. The parameter may encode actual bounded
terminal points or any other uniform family. -/
theorem edgeHigher_generator_chain_invPowerBound {X : Type*} {I K : Set ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K⊆I)
    (α β : ℝ → ℝ) (hα : ContDiffOn ℝ ∞ α I) (hβ : ContDiffOn ℝ ∞ β I)
    (u : ℕ → ℝ≥0 → X → ℝ → ℝ)
    (hu : ∀j t,0<t → ∀x,ContDiffOn ℝ ∞ (u j t x) I)
    (hODE : ∀j t,0<t → ∀x,EqOn (deriv (deriv (u j t x)))
      (fun z => α z*u (j+1) t x z+β z*deriv (u j t x) z) I)
    (hzero : ∀j,EdgeHigherInvPowerBound K (u j))
    (hone : ∀j,EdgeHigherInvPowerBound K (fun t x z => deriv (u j t x) z)) :
    ∀n j,EdgeHigherInvPowerBound K (fun t x z => iteratedDeriv n (u j t x) z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro j
      rcases n with _|_|n
      · simpa only [iteratedDeriv_zero] using hzero j
      · simpa only [Nat.zero_add,iteratedDeriv_one] using hone j
      have hαsum : EdgeHigherInvPowerBound K (fun t x z =>
          ∑i∈Finset.range (n+1),(n.choose i:ℝ)*iteratedDeriv i α z*
            iteratedDeriv (n-i) (u (j+1) t x) z) := by
        apply EdgeHigherInvPowerBound.finset_sum
        intro i hi
        have hc : ContinuousOn (fun z => (n.choose i:ℝ)*iteratedDeriv i α z) K :=
          continuousOn_const.mul ((edgeHigher_continuousOn_iteratedDeriv hI hα i).mono hKI)
        exact (EdgeHigherInvPowerBound.of_continuousOn hK _ hc).mul
          (ih (n-i) (by omega) (j+1))
      have hβsum : EdgeHigherInvPowerBound K (fun t x z =>
          ∑i∈Finset.range (n+1),(n.choose i:ℝ)*iteratedDeriv i β z*
            iteratedDeriv (n-i) (deriv (u j t x)) z) := by
        apply EdgeHigherInvPowerBound.finset_sum
        intro i hi
        have hc : ContinuousOn (fun z => (n.choose i:ℝ)*iteratedDeriv i β z) K :=
          continuousOn_const.mul ((edgeHigher_continuousOn_iteratedDeriv hI hβ i).mono hKI)
        apply (EdgeHigherInvPowerBound.of_continuousOn hK _ hc).mul
        simpa only [iteratedDeriv_succ'] using ih (n-i+1) (by omega) j
      apply (hαsum.add hβsum).congr
      intro t ht ht1 x z hz
      have hu1 := hu (j+1) t ht x
      have hu0 := hu j t ht x
      have hud : ContDiffOn ℝ ∞ (deriv (u j t x)) I :=
        (contDiffOn_infty_iff_deriv_of_isOpen hI).mp hu0 |>.2
      have hαn : ContDiffAt ℝ n α z := (hα.contDiffAt (hI.mem_nhds (hKI hz))).of_le (by simp)
      have hβn : ContDiffAt ℝ n β z := (hβ.contDiffAt (hI.mem_nhds (hKI hz))).of_le (by simp)
      have hun : ContDiffAt ℝ n (u (j+1) t x) z := (hu1.contDiffAt (hI.mem_nhds (hKI hz))).of_le (by simp)
      have hudn : ContDiffAt ℝ n (deriv (u j t x)) z := (hud.contDiffAt (hI.mem_nhds (hKI hz))).of_le (by simp)
      have he := ((hODE j t ht x).iteratedDeriv_of_isOpen hI n) (hKI hz)
      rw [show n+2=n+1+1 by omega,iteratedDeriv_succ',iteratedDeriv_succ']
      rw [he,iteratedDeriv_fun_add (hαn.mul hun) (hβn.mul hudn),
        iteratedDeriv_fun_mul hαn hun,iteratedDeriv_fun_mul hβn hudn]

end InterlacingDiffusions.Analysis
