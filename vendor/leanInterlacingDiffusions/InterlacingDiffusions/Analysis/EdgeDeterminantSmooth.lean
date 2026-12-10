module

public import InterlacingDiffusions.Analysis.EdgeDeterminantBoundary
import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! Local mixed differentiation of the scalar edge entry. The order of
joint differentiability needed for index (−d) is exactly (d+1). -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Function Set
open scoped ContDiff

namespace InterlacingDiffusions

private theorem hasDerivAt_edgePartial_start {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun r => f (r,y)) (fderiv ℝ f (x,y) (1,0)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem hasDerivAt_edgePartial_terminal {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun r => f (x,r)) (fderiv ℝ f (x,y) (0,1)) y :=
  hf.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private theorem contDiffOn_edgePartial_start {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J)) :
    ContDiffOn ℝ n (fun z => deriv (fun r => f (r,z.2)) z.1) (I ×ˢ J) := by
  have hO := hI.prod hJ
  have hd : ContDiffOn ℝ n (fderiv ℝ f) (I ×ˢ J) :=
    hf.fderiv_of_isOpen hO (by exact_mod_cast (le_rfl : n + 1 ≤ n + 1))
  apply (hd.clm_apply (contDiffOn_const (c := ((1,0) : ℝ × ℝ)))).congr
  intro z hz
  have hAt := hf.contDiffAt (hO.mem_nhds hz)
  exact (hasDerivAt_edgePartial_start (hAt.differentiableAt (by positivity))).deriv

private theorem contDiffOn_edgePartial_terminal {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J)) :
    ContDiffOn ℝ n (fun z => deriv (fun r => f (z.1,r)) z.2) (I ×ˢ J) := by
  have hO := hI.prod hJ
  have hd : ContDiffOn ℝ n (fderiv ℝ f) (I ×ˢ J) :=
    hf.fderiv_of_isOpen hO (by exact_mod_cast (le_rfl : n + 1 ≤ n + 1))
  apply (hd.clm_apply (contDiffOn_const (c := ((0,1) : ℝ × ℝ)))).congr
  intro z hz
  have hAt := hf.contDiffAt (hO.mem_nhds hz)
  exact (hasDerivAt_edgePartial_terminal (hAt.differentiableAt (by positivity))).deriv

private theorem contDiffOn_edgeIteratedTerminal {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {f : ℝ → ℝ → ℝ} (d n : ℕ) (hf : ContDiffOn ℝ (n + d : ℕ) (uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ n (uncurry (fun x => iteratedDeriv d (f x))) (I ×ˢ J) := by
  induction d generalizing n with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using hf
  | succ d ih =>
      have hd := ih (n + 1) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact hf)
      change ContDiffOn ℝ n (fun z : ℝ × ℝ => iteratedDeriv (d + 1) (f z.1) z.2) (I ×ˢ J)
      simp only [iteratedDeriv_succ]
      exact contDiffOn_edgePartial_terminal hI hJ hd

/-- A joint (d+1)-times continuously differentiable scalar density permits
the source derivative to pass (d) terminal derivatives. The proof reuses the
finite-rectangle mixed derivative argument at each order. -/
theorem hasDerivAt_edgeIteratedTerminal_of_contDiffOn
    {I J : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I) (hJ : IsOpen J)
    {f : ℝ → ℝ → ℝ} (d : ℕ) (hf : ContDiffOn ℝ (d + 1 : ℕ) (uncurry f) (I ×ˢ J))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    HasDerivAt (fun r => iteratedDeriv d (f r) y)
      (iteratedDeriv d (fun z => deriv (fun r => f r z) x) y) x := by
  induction d generalizing x y with
  | zero =>
      simp only [iteratedDeriv_zero]
      have hxy : (x,y) ∈ I ×ˢ J := ⟨hx,hy⟩
      have hd := ((hf.contDiffAt ((hI.prod hJ).mem_nhds hxy)).differentiableAt
        (by positivity))
      exact (hasDerivAt_edgePartial_start hd).differentiableAt.hasDerivAt
  | succ d ih =>
      let g (r z : ℝ) := iteratedDeriv d (f r) z
      let dg (r z : ℝ) := iteratedDeriv d (fun w => deriv (fun s => f s w) r) z
      have hg : ContDiffOn ℝ (2 : ℕ) (uncurry g) (I ×ˢ J) :=
        contDiffOn_edgeIteratedTerminal hI hJ d 2
          (by rw [show 2 + d = d + 1 + 1 by omega]; exact hf)
      have hstart : ContDiffOn ℝ (1 + d : ℕ)
          (uncurry (fun r z => deriv (fun s => f s z) r)) (I ×ˢ J) :=
        contDiffOn_edgePartial_start hI hJ (f := uncurry f) (n := 1 + d)
          (by rw [show 1 + d + 1 = d + 1 + 1 by omega]; exact hf)
      have hdg : ContDiffOn ℝ (1 : ℕ) (uncurry dg) (I ×ˢ J) :=
        contDiffOn_edgeIteratedTerminal hI hJ d 1 hstart
      have hsmall : ContDiffOn ℝ (d + 1 : ℕ) (uncurry f) (I ×ˢ J) :=
        hf.of_le (by exact_mod_cast (Nat.le_succ (d + 1)))
      have hgdiff : ∀ z ∈ J, ∀ r ∈ I, HasDerivAt (g r)
          (iteratedDeriv (d+1) (f r) z) z := by
        intro z hz r hr
        have hrz : (r,z) ∈ I ×ˢ J := ⟨hr,hz⟩
        have hd := ((hg.contDiffAt ((hI.prod hJ).mem_nhds hrz)).differentiableAt
          (by positivity))
        have hd' : DifferentiableAt ℝ (g r) z :=
          (hasDerivAt_edgePartial_terminal hd).differentiableAt
        simpa only [iteratedDeriv_succ, g] using hd'.hasDerivAt
      have hdgdiff : ∀ z ∈ J, ∀ r ∈ I, HasDerivAt (dg r)
          (iteratedDeriv (d+1) (fun w => deriv (fun s => f s w) r) z) z := by
        intro z hz r hr
        have hrz : (r,z) ∈ I ×ˢ J := ⟨hr,hz⟩
        have hd := ((hdg.contDiffAt ((hI.prod hJ).mem_nhds hrz)).differentiableAt
          (by positivity))
        have hd' : DifferentiableAt ℝ (dg r) z :=
          (hasDerivAt_edgePartial_terminal hd).differentiableAt
        simpa only [iteratedDeriv_succ, dg] using hd'.hasDerivAt
      exact Analysis.hasDerivAt_time_of_space_derivative hI hIC hJ
        (p := g) (pt := dg) (px := fun r z => iteratedDeriv (d + 1) (f r) z)
        (ptx := fun r z => iteratedDeriv (d + 1) (fun w => deriv (fun s => f s w) r) z)
        (fun r hr z hz => ih hsmall hr hz) (fun r hr z hz => hgdiff z hz r hr)
        (fun r hr z hz => hdgdiff z hz r hr) hdg.continuousOn
        ((contDiffOn_edgeIteratedTerminal hI hJ (d + 1) 0
          (by simpa only [Nat.zero_add, Nat.add_comm] using hstart)).continuousOn) hx hy

end InterlacingDiffusions
