module

public import ExactSolIPS.NewtonBiorthogonality
public import ExactSolIPS.QPolynomial
public import ExactSolIPS.ReflectedBiorthogonality
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real Newton divided-difference mean values

The finite interpolation coefficient is identified exactly. Repeated Rolle on
the difference from the interpolating polynomial yields the derivative/factorial
mean value, without a complex analytic extension or a common enclosing disc.
-/

@[expose] public section

open MeasureTheory Polynomial Set Filter
open scoped BigOperators Topology ContDiff

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Repeated Rolle for an ordered finite set of zeros inside an open real
interval. The zeroth-order statement is included. -/
theorem exists_iteratedDeriv_zero_of_ordered_zeros
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    (n : ℕ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hNodes : ∀ j, x j ∈ S)
    (hZero : ∀ j, f (x j) = 0) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0,⟨le_rfl,le_rfl⟩,hZero 0⟩
  | succ n ih =>
    have hRolle (j : Fin (n+1)) : ∃ z ∈ Ioo (x j.castSucc) (x j.succ), deriv f z = 0 := by
      apply exists_deriv_eq_zero (hx (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
      · exact hf.continuousOn.mono (hConvex.ordConnected.out (hNodes j.castSucc) (hNodes j.succ))
      · rw [hZero j.castSucc,hZero j.succ]
    choose y hy using hRolle
    have hyStrict : StrictMono y := by
      intro j k hjk
      have hidx : j.succ ≤ k.castSucc := by exact Nat.succ_le_of_lt hjk
      exact (hy j).1.2.trans_le ((hx.monotone hidx).trans (hy k).1.1.le)
    have hyNodes : ∀ j, y j ∈ S := by
      intro j
      exact hConvex.ordConnected.out (hNodes j.castSucc) (hNodes j.succ) (Ioo_subset_Icc_self (hy j).1)
    have hyZero : ∀ j, deriv f (y j) = 0 := fun j => (hy j).2
    obtain ⟨ξ,hξ,hDeriv⟩ := ih (deriv f) (hf.deriv_of_isOpen hOpen (by simp))
      y hyStrict hyNodes hyZero
    refine ⟨ξ,⟨?_,?_⟩,?_⟩
    · exact (hy 0).1.1.le.trans hξ.1
    · exact hξ.2.trans (hy (Fin.last n)).1.2.le
    · simpa only [iteratedDeriv_succ'] using hDeriv

/-- The top coefficient of the genuine Lagrange interpolant is exactly the
full-prefix ordinary Newton evaluation. -/
theorem coeff_lagrangeInterpolate_eq_newtonPrefix {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Function.Injective x) (f : ℝ → ℝ) :
    (Lagrange.interpolate Finset.univ x (fun j => f (x j))).coeff n =
      newtonPrefixEvaluation x (Fin.last n) f := by
  classical
  let P := Lagrange.interpolate Finset.univ x (fun j => f (x j))
  have hDegree := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x) (r := fun j => f (x j)) hx.injOn
  have h := Lagrange.coeff_eq_sum hx.injOn hDegree
  simp only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at h
  simp_rw [Lagrange.eval_interpolate_at_node (r := fun j => f (x j)) hx.injOn (Finset.mem_univ _)] at h
  have hs : Finset.univ.filter (fun k : Fin (n+1) => k ≤ Fin.last n) = Finset.univ := by
    ext k
    simp [Fin.le_last]
  have he (j : Fin (n+1)) : Finset.univ.filter
      (fun k : Fin (n+1) => k ≤ Fin.last n ∧ k ≠ j) = Finset.univ.erase j := by
    ext k
    simp [Fin.le_last,ne_comm]
  simpa only [newtonPrefixEvaluation,hs,he] using h

/-- The n-th derivative of the interpolant is its Newton coefficient times n!. -/
theorem iteratedDeriv_lagrangeInterpolate_eq_newtonPrefix {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Function.Injective x) (f : ℝ → ℝ) (z : ℝ) :
    iteratedDeriv n (fun u => (Lagrange.interpolate Finset.univ x (fun j => f (x j))).eval u) z =
      (n.factorial : ℝ) * newtonPrefixEvaluation x (Fin.last n) f := by
  classical
  rw [iteratedDeriv_polynomial_eval]
  have h := Lagrange.iterate_derivative_interpolate (s := Finset.univ) (v := x)
    (r := fun j => f (x j)) hx.injOn (k := n) (by simp)
  have he (j : Fin (n+1)) : Finset.univ.filter
      (fun k : Fin (n+1) => k ≤ Fin.last n ∧ k ≠ j) = Finset.univ.erase j := by
    ext k
    simp [Fin.le_last,ne_comm]
  have hs : Finset.univ.filter (fun k : Fin (n+1) => k ≤ Fin.last n) = Finset.univ := by
    ext k
    simp [Fin.le_last]
  rw [h]
  simp [newtonPrefixEvaluation,hs,he,eval_finsetSum]

/-- The scalar real Newton mean-value formula, including n=0. Smoothness on
an open real interval containing the nodes suffices; no holomorphic extension
or common disc is required. -/
theorem newtonPrefixEvaluation_meanValue_full
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    {n : ℕ} (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hNodes : ∀ j, x j ∈ S) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)),
      newtonPrefixEvaluation x (Fin.last n) f = iteratedDeriv n f ξ / (n.factorial : ℝ) := by
  classical
  let P := Lagrange.interpolate Finset.univ x (fun j => f (x j))
  have hP : ContDiff ℝ ∞ (fun u => P.eval u) := by simpa using P.contDiff_aeval (𝕜 := ℝ) ∞
  have hZero (j : Fin (n+1)) : (f (x j) - P.eval (x j)) = 0 := by
    dsimp only [P]
    rw [Lagrange.eval_interpolate_at_node (r := fun j => f (x j)) hx.injective.injOn (Finset.mem_univ _),sub_self]
  obtain ⟨ξ,hξ,hDeriv⟩ := exists_iteratedDeriv_zero_of_ordered_zeros hOpen hConvex n
    (fun u => f u-P.eval u) (hf.sub hP.contDiffOn) x hx hNodes hZero
  have hξS : ξ ∈ S := hConvex.ordConnected.out (hNodes 0) (hNodes (Fin.last n)) hξ
  have hfAt : ContDiffAt ℝ n f ξ := (hf.contDiffAt (hOpen.mem_nhds hξS)).of_le (by simp)
  have hPAt : ContDiffAt ℝ n (fun u => P.eval u) ξ := hP.contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_sub hfAt hPAt] at hDeriv
  have hInterp := iteratedDeriv_lagrangeInterpolate_eq_newtonPrefix x hx.injective f ξ
  change iteratedDeriv n (fun u => P.eval u) ξ = _ at hInterp
  rw [hInterp] at hDeriv
  refine ⟨ξ,hξ,?_⟩
  have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (eq_div_iff hFact).mpr
  linarith

/-- A derivative bound on the node span bounds the exact Newton row, with
its complete factorial normalization. -/
theorem abs_newtonPrefixEvaluation_le_of_iteratedDeriv_bound
    {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    {n : ℕ} (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (hNodes : ∀ j, x j ∈ S)
    (B : ℝ) (hBound : ∀ z ∈ Icc (x 0) (x (Fin.last n)), |iteratedDeriv n f z| ≤ B) :
    |newtonPrefixEvaluation x (Fin.last n) f| ≤ B / (n.factorial : ℝ) := by
  obtain ⟨ξ,hξ,hEq⟩ := newtonPrefixEvaluation_meanValue_full hOpen hConvex f hf x hx hNodes
  have hAbs : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hEq,abs_div,hAbs]
  exact div_le_div_of_nonneg_right (hBound ξ hξ) (Nat.cast_nonneg _)

/-- Repeated first-coordinate derivatives, expressed by the actual Fréchet
derivative on the two-variable density domain. -/
def firstCoordinateDerivative (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | n+1 => fun z => fderiv ℝ (firstCoordinateDerivative F n) z (1,0)

/-- Joint scalar smoothness controls all first-coordinate derivatives jointly,
so compact bounds may be uniform also in the arrival coordinate. -/
theorem contDiffOn_firstCoordinateDerivative {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F S) (n : ℕ) :
    ContDiffOn ℝ ∞ (firstCoordinateDerivative F n) S := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact (ih.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const

/-- The actual first-coordinate derivative is the ordinary iterated derivative
of the scalar initial-variable slice on an open product domain. -/
theorem firstCoordinateDerivative_eq_iteratedDeriv
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) (n : ℕ)
    (x y : ℝ) (hx : x ∈ U) (hy : y ∈ V) :
    firstCoordinateDerivative F n (x,y) = iteratedDeriv n (fun u => F (u,y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hSmooth := contDiffOn_firstCoordinateDerivative (hU.prod hV) F hF n
    have hDiff : DifferentiableAt ℝ (firstCoordinateDerivative F n) (x,y) :=
      (hSmooth.contDiffAt ((hU.prod hV).mem_nhds ⟨hx,hy⟩)).differentiableAt (by simp)
    have hGerm : (fun u => firstCoordinateDerivative F n (u,y)) =ᶠ[𝓝 x]
        iteratedDeriv n (fun u => F (u,y)) := by
      filter_upwards [hU.mem_nhds hx] with u hu
      exact ih u hu
    rw [firstCoordinateDerivative,iteratedDeriv_succ]
    calc
      _ = deriv (fun u => firstCoordinateDerivative F n (u,y)) x := by
        have hInner : HasDerivAt (fun u : ℝ => (u,y)) (1,0) x := by
          simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have hChain := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u,y)) x hDiff.hasFDerivAt hInner
        exact hChain.deriv.symm
      _ = _ := hGerm.deriv_eq

/-- The physical open interval is convex, also for infinite endpoints. -/
theorem Interval.convex_carrier (I : Interval) : Convex ℝ I.carrier := by
  apply (convex_iff_ordConnected).mpr
  constructor
  intro u hu v hv z hz
  exact ⟨hu.1.trans_le (by exact_mod_cast hz.1),
    (show (z : EReal) ≤ (v : EReal) by exact_mod_cast hz.2).trans_lt hv.2⟩

/-- Positive-time scalar Newton rows satisfy the genuine real derivative mean
value under the scalar smoothness assumptions. -/
theorem ScalarTransitions.newtonDensity_meanValue
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (x : Fin (n+1) → ℝ)
    (hx : StrictMono x) (hNodes : ∀ j, x j ∈ I.carrier) (y : ℝ) (hy : y ∈ I.carrier) :
    ∃ ξ ∈ Icc (x 0) (x (Fin.last n)),
      newtonDividedDifferenceDensity p.density t x (Fin.last n) y =
        iteratedDeriv n (fun u => p.density t u y) ξ / (n.factorial : ℝ) := by
  have hSlice : ContDiffOn ℝ ∞ (fun u => p.density t u y) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun u hu => ⟨hu,hy⟩)
  exact newtonPrefixEvaluation_meanValue_full I.isOpen_carrier I.convex_carrier
    (fun u => p.density t u y) hSlice x hx hNodes

/-- Exact scalar Newton density rows have a uniform bound on compact initial
and arrival intervals inside I, using only the positive-time smoothness.
No common holomorphic disc or a confluent convergence assumption is needed. -/
theorem ScalarTransitions.exists_uniform_newtonDensity_bound
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (a b c d : ℝ)
    (hInitial : Icc a b ⊆ I.carrier) (hArrival : Icc c d ⊆ I.carrier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Fin (n+1) → ℝ), StrictMono x →
      (∀ j, x j ∈ Icc a b) → ∀ y ∈ Icc c d,
      |newtonDividedDifferenceDensity p.density t x (Fin.last n) y| ≤ B := by
  let F : ℝ × ℝ → ℝ := fun z => p.density t z.1 z.2
  have hSmooth := contDiffOn_firstCoordinateDerivative
    (I.isOpen_carrier.prod I.isOpen_carrier) F (p.smooth t ht) n
  have hSubset : Icc a b ×ˢ Icc c d ⊆ I.carrier ×ˢ I.carrier := Set.prod_mono hInitial hArrival
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hSmooth.continuousOn.abs.mono hSubset)
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  refine ⟨B₀ / (n.factorial : ℝ),div_nonneg hB₀ (Nat.cast_nonneg _),?_⟩
  intro x hx hNodes y hy
  have hSlice : ContDiffOn ℝ ∞ (fun u => p.density t u y) I.carrier :=
    (p.smooth t ht).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun u hu => ⟨hu,hArrival hy⟩)
  apply abs_newtonPrefixEvaluation_le_of_iteratedDeriv_bound I.isOpen_carrier I.convex_carrier
    (fun u => p.density t u y) hSlice x hx (fun j => hInitial (hNodes j)) B₀
  intro z hz
  have hzK : z ∈ Icc a b := ⟨(hNodes 0).1.trans hz.1,hz.2.trans (hNodes (Fin.last n)).2⟩
  rw [← firstCoordinateDerivative_eq_iteratedDeriv I.isOpen_carrier I.isOpen_carrier F
    (p.smooth t ht) n z y (hInitial hzK) (hArrival hy)]
  exact (hB (mem_image_of_mem _ ⟨hzK,hy⟩)).trans (le_max_left B 0)

end
end ExactSolIPS
