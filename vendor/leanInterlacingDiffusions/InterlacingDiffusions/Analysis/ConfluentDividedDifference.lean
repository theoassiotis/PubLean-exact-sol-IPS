module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! The real confluent barycentric divided difference used in Appendix6.2 of
arXiv:1607.07182v3, source. The normalization is the actual
k-th derivative divided by k!, including the zeroth-order case. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology BigOperators ContDiff
namespace InterlacingDiffusions

/-- The literal barycentric divided difference on k+1 real nodes. -/
def barycentricDividedDifference {k : ℕ} (z : Fin (k+1) → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j, g (z j) / ∏ l ∈ Finset.univ.erase j, (z j-z l)

lemma barycentricDividedDifference_zero (z : Fin 1 → ℝ) (g : ℝ → ℝ) :
    barycentricDividedDifference z g = g (z 0) := by
  simp [barycentricDividedDifference]

lemma continuousAt_iteratedDeriv_of_contDiffAt {k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ k g x) : ContinuousAt (iteratedDeriv k g) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hg.continuousAt_iteratedFDeriv le_rfl)

lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun x => Polynomial.deriv _ (x := x)

/-- Repeated Rolle on any k+1 strictly increasing zeroes inside a fixed closed
interval. The continuity hypotheses are exactly those needed at each stage. -/
lemma exists_iteratedDeriv_eq_zero_of_nodes (k : ℕ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j, j ≤ k → ContinuousOn (iteratedDeriv j f) (Icc a b))
    (z : Fin (k+1) → ℝ) (hz : StrictMono z)
    (hzI : ∀ i, z i ∈ Icc a b) (hzero : ∀ i, f (z i) = 0) :
    ∃ c ∈ Icc a b, iteratedDeriv k f c = 0 := by
  induction k generalizing f with
  | zero => exact ⟨z 0,hzI 0,by simpa using hzero 0⟩
  | succ k ih =>
    have hR : ∀ i : Fin (k+1), ∃ c, c ∈ Ioo (z i.castSucc) (z i.succ) ∧ deriv f c = 0 := by
      intro i
      have hsub : Icc (z i.castSucc) (z i.succ) ⊆ Icc a b := by
        intro u hu
        exact ⟨(hzI i.castSucc).1.trans hu.1,hu.2.trans (hzI i.succ).2⟩
      obtain ⟨c,hc,he⟩ := exists_deriv_eq_zero (hz (Fin.castSucc_lt_succ (i := i)))
        ((by simpa using hf 0 (by omega) : ContinuousOn f (Icc a b)).mono hsub)
        ((hzero i.castSucc).trans (hzero i.succ).symm)
      exact ⟨c,hc,he⟩
    choose c hc he using hR
    have hcmono : StrictMono c := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        exact hij
      exact (hc i).2.trans_le ((hz.monotone hle).trans (hc j).1.le)
    have hcI : ∀ i, c i ∈ Icc a b := fun i =>
      ⟨(hzI i.castSucc).1.trans (hc i).1.le,(hc i).2.le.trans (hzI i.succ).2⟩
    have hdf : ∀ j, j ≤ k → ContinuousOn (iteratedDeriv j (deriv f)) (Icc a b) := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hf (j+1) (by omega)
    obtain ⟨u,hu,heq⟩ := ih hdf c hcmono hcI he
    exact ⟨u,hu,by simpa only [iteratedDeriv_succ'] using heq⟩

lemma iteratedDeriv_lagrange_interpolate {k : ℕ} (z : Fin (k+1) → ℝ)
    (g : ℝ → ℝ) (hz : Function.Injective z) (c : ℝ) :
    iteratedDeriv k (fun x => (Lagrange.interpolate Finset.univ z (g ∘ z)).eval x) c =
      (k.factorial : ℝ) * barycentricDividedDifference z g := by
  rw [iteratedDeriv_polynomial_eval]
  have hh := Lagrange.iterate_derivative_interpolate (s := Finset.univ) (v := z) (r := g ∘ z)
    hz.injOn (k := k) (by simp)
  have he := congrArg (Polynomial.eval c) hh
  simpa [barycentricDividedDifference,Polynomial.eval_finsetSum] using he

/-- The exact generalized real mean-value theorem for the barycentric formula.
Only C^k on an open neighborhood of the containing interval is used. -/
lemma exists_barycentricDividedDifference_eq_iteratedDeriv {k : ℕ}
    {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ k g U)
    {a b : ℝ} (hI : Icc a b ⊆ U) (z : Fin (k+1) → ℝ) (hz : StrictMono z)
    (hzI : ∀ i, z i ∈ Icc a b) :
    ∃ c ∈ Icc a b, barycentricDividedDifference z g = iteratedDeriv k g c / (k.factorial : ℝ) := by
  let P := Lagrange.interpolate Finset.univ z (g ∘ z)
  have hP : ContDiff ℝ k (fun x => P.eval x) := by
    convert! P.contDiff_aeval k using 1
  have hreg : ∀ j, j ≤ k → ContinuousOn (iteratedDeriv j (fun x => g x-P.eval x)) (Icc a b) := by
    intro j hj u hu
    have hh : ContDiffAt ℝ j (fun x => g x-P.eval x) u :=
      ((hg u (hI hu)).contDiffAt (hU.mem_nhds (hI hu))).of_le (by exact_mod_cast hj) |>.sub
        (hP.of_le (by exact_mod_cast hj)).contDiffAt
    exact (continuousAt_iteratedDeriv_of_contDiffAt hh).continuousWithinAt
  have hzero : ∀ i, g (z i)-P.eval (z i) = 0 := by
    intro i
    have hh := Lagrange.eval_interpolate_at_node (r := g ∘ z) hz.injective.injOn (Finset.mem_univ i)
    exact sub_eq_zero.mpr hh.symm
  obtain ⟨c,hc,he⟩ := exists_iteratedDeriv_eq_zero_of_nodes k hreg z hz hzI hzero
  have hcU := hI hc
  rw [iteratedDeriv_fun_sub ((hg c hcU).contDiffAt (hU.mem_nhds hcU)) hP.contDiffAt] at he
  rw [iteratedDeriv_lagrange_interpolate z g hz.injective c] at he
  refine ⟨c,hc,?_⟩
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply (eq_div_iff hfact).mpr
  linarith

/-- Confluence along the strict chamber under the actual local C^k assumption.
The factorial is retained, including k=0. -/
lemma tendsto_barycentricDividedDifference {k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ k g x) :
    Tendsto (fun z : Fin (k+1) → ℝ => barycentricDividedDifference z g)
      (𝓝[{z | StrictMono z}] (fun _ => x))
      (𝓝 (iteratedDeriv k g x / (k.factorial : ℝ))) := by
  obtain ⟨U,hU,hxU,hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ x),univ_inter] at hgU
  obtain ⟨dU,hdU,hballU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hcont : ContinuousAt (fun c => iteratedDeriv k g c / (k.factorial : ℝ)) x :=
    (continuousAt_iteratedDeriv_of_contDiffAt hg).div_const _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hdbound⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let r := min dU d / 2
  have hr : 0 < r := div_pos (lt_min hdU hd) (by norm_num)
  have hrdU : r < dU := by dsimp [r]; linarith [min_le_left dU d]
  have hrd : r < d := by dsimp [r]; linarith [min_le_right dU d]
  have hnodes : ∀ᶠ z : Fin (k+1) → ℝ in 𝓝 (fun _ => x), ∀ i, z i ∈ Metric.ball x r := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (Metric.ball_mem_nhds x hr)
  filter_upwards [hnodes.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with z hz hstrict
  have hmetric : ∀ c ∈ Icc (x-r) (x+r), dist c x ≤ r := by
    intro c hc
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hIU : Icc (x-r) (x+r) ⊆ U := by
    intro c hc
    exact hballU (show c ∈ Metric.ball x dU from (hmetric c hc).trans_lt hrdU)
  have hzI : ∀ i, z i ∈ Icc (x-r) (x+r) := by
    intro i
    have hh := hz i
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨c,hc,he⟩ := exists_barycentricDividedDifference_eq_iteratedDeriv hU hgU hIU z hstrict hzI
  rw [he]
  exact hdbound ((hmetric c hc).trans_lt hrd)

/-- Filter-composition form for a row transform or a family of approaching
strictly ordered node configurations. -/
lemma tendsto_barycentricDividedDifference_of_tendsto {α : Type*} {l : Filter α}
    {k : ℕ} {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ k g x)
    (z : α → Fin (k+1) → ℝ) (hz : Tendsto z l (𝓝 (fun _ => x)))
    (hstrict : ∀ᶠ a in l, StrictMono (z a)) :
    Tendsto (fun a => barycentricDividedDifference (z a) g) l
      (𝓝 (iteratedDeriv k g x / (k.factorial : ℝ))) :=
  (tendsto_barycentricDividedDifference hg).comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hstrict⟩)

lemma tendsto_barycentricDividedDifference_of_contDiffOn {k : ℕ} {g : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ k g U) {x : ℝ} (hx : x ∈ U) :
    Tendsto (fun z : Fin (k+1) → ℝ => barycentricDividedDifference z g)
      (𝓝[{z | StrictMono z}] (fun _ => x))
      (𝓝 (iteratedDeriv k g x / (k.factorial : ℝ))) :=
  tendsto_barycentricDividedDifference ((hg x hx).contDiffAt (hU.mem_nhds hx))

end InterlacingDiffusions
