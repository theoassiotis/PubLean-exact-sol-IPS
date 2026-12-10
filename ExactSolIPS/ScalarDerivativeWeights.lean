module

public import ExactSolIPS.ScalarDerivativeDomination
public import ExactSolIPS.EntranceFeller
public import ExactSolIPS.PolynomialGrowth
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

open Filter MeasureTheory Set Polynomial
open scoped Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Any positive continuous reference minor on the strict chamber is positive
on a translated reference tuple with no coordinate in the original tuple. -/
theorem exists_disjoint_positive_reference {I : Interval} {n : ℕ} {w : Fin n → ℝ}
    (hw : strictChamber I w) {F : (Fin n → ℝ) → ℝ} (hF : ContinuousAt F w) (hp : 0 < F w) :
    ∃ v : Fin n → ℝ, strictChamber I v ∧ 0 < F v ∧ ∀ i j, w i ≠ v j := by
  let V := fun δ : ℝ => fun j : Fin n => w j + δ
  have hV : Tendsto V (𝓝[>] 0) (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hcont : Continuous (fun d : ℝ => w i + d) := by fun_prop
    have ht := hcont.tendsto 0
    change Tendsto (fun d : ℝ => w i+d) (𝓝 0) (𝓝 (w i+0)) at ht
    rw [add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hsep : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, w i ≠ V δ j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : w i = w j
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
      change 0 < δ at hδ
      dsimp [V]
      linarith
    · exact (((tendsto_pi_nhds.mp hV j).eventually_ne (Ne.symm hij)).mono fun _ h => h.symm)
  have hphys := hV.eventually ((isOpen_strictChamber I n).mem_nhds hw)
  have hpos := (hF.tendsto.comp hV).eventually (lt_mem_nhds hp)
  obtain ⟨δ,h₁,h₂,h₃⟩ := (hphys.and (hpos.and hsep)).exists
  exact ⟨V δ,h₁,h₂,h₃⟩

/-- Two disjoint finite anchor tuples produce a pointwise polynomial
partition of one by the Euclidean Bézout relation; division near roots
and all quantitative separation estimates are thereby unnecessary. -/
theorem disjoint_anchor_bezout {n m : ℕ} (w : Fin n → ℝ) (v : Fin m → ℝ)
    (h : ∀ i j, w i ≠ v j) :
    ∃ A B : ℝ[X], ∀ z : ℝ,
      A.eval z * (∏ i, (z-w i)) + B.eval z * (∏ j, (z-v j)) = 1 := by
  have hc : IsCoprime (∏ i, (X - C (w i))) (∏ j, (X - C (v j))) :=
    IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ =>
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (h i j)).isUnit
  obtain ⟨A,B,hAB⟩ := hc
  refine ⟨A,B,fun z => ?_⟩
  simpa only [eval_add,eval_mul,eval_prod, eval_sub,eval_X,eval_C,eval_one]
    using congrArg (Polynomial.eval z) hAB

/-- Uniform bounds for all polynomial multiples of a row times either
reference polynomial imply the full compact-uniform polynomial row bound. -/
theorem compact_row_bounds_of_disjoint_anchors {n m : ℕ} {J s : Set ℝ} {g : ℝ → ℝ → ℝ}
    (w : Fin n → ℝ) (v : Fin m → ℝ) (h : ∀ i j, w i ≠ v j)
    (hW : ∀ P : ℂ[X], ∃ K : ℝ, ∀ x ∈ J,
      IntegrableOn (fun z : ℝ => (g x z*(∏ i, (z-w i)) : ℝ) * P.eval (z : ℂ)) s volume ∧
      (∫ z in s, ‖((g x z*(∏ i, (z-w i)) : ℝ) : ℂ) * P.eval (z : ℂ)‖) ≤ K)
    (hV : ∀ P : ℂ[X], ∃ K : ℝ, ∀ x ∈ J,
      IntegrableOn (fun z : ℝ => (g x z*(∏ j, (z-v j)) : ℝ) * P.eval (z : ℂ)) s volume ∧
      (∫ z in s, ‖((g x z*(∏ j, (z-v j)) : ℝ) : ℂ) * P.eval (z : ℂ)‖) ≤ K)
    (P : ℂ[X]) :
    ∃ K : ℝ, ∀ x ∈ J, IntegrableOn (fun z : ℝ => (g x z : ℂ)*P.eval (z : ℂ)) s volume ∧
      (∫ z in s, ‖(g x z : ℂ)*P.eval (z : ℂ)‖) ≤ K := by
  obtain ⟨A,B,hAB⟩ := disjoint_anchor_bezout w v h
  obtain ⟨a,ha⟩ := hW (A.map (algebraMap ℝ ℂ)*P)
  obtain ⟨b,hb⟩ := hV (B.map (algebraMap ℝ ℂ)*P)
  refine ⟨a+b,fun x hx => ?_⟩
  obtain ⟨hi,h₁⟩ := ha x hx
  obtain ⟨hj,h₂⟩ := hb x hx
  let F := fun z : ℝ => ((g x z*(∏ i, (z-w i)) : ℝ) : ℂ) * (A.map (algebraMap ℝ ℂ)*P).eval (z : ℂ)
  let G := fun z : ℝ => ((g x z*(∏ j, (z-v j)) : ℝ) : ℂ) * (B.map (algebraMap ℝ ℂ)*P).eval (z : ℂ)
  have he : (fun z : ℝ => (g x z : ℂ)*P.eval (z : ℂ)) = fun z => F z + G z := by
    funext z
    have hh := congrArg Complex.ofReal (hAB z)
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one] at hh
    simp only [F,G,eval_mul,eval_map_real_complex,Complex.ofReal_mul]
    linear_combination -(g x z : ℂ)*P.eval (z : ℂ)*hh
  rw [he]
  refine ⟨hi.add hj,?_⟩
  simp_rw [show ∀ z, (g x z : ℂ)*P.eval (z : ℂ) = F z + G z from congrFun he]
  calc (∫ z in s, ‖F z+G z‖) ≤ ∫ z in s, ‖F z‖+‖G z‖ :=
      integral_mono (hi.add hj).norm (hi.norm.add hj.norm) (fun _ => norm_add_le _ _)
    _ ≤ a+b := by rw [integral_add hi.norm hj.norm]; exact add_le_add h₁ h₂


/-- Compact-uniform real bounds for the positive even polynomials
`(1 + y²)^d` bound every complex polynomial test on the same rows. -/
theorem compact_polynomial_row_bound_of_even {J s : Set ℝ} {g : ℝ → ℝ → ℝ}
    (h : ∀ d : ℕ, ∃ K : ℝ, ∀ x ∈ J,
      IntegrableOn (fun y => (1+y^2)^d * g x y) s volume ∧
      (∫ y in s, ‖(1+y^2)^d * g x y‖) ≤ K)
    (P : ℂ[X]) :
    ∃ K : ℝ, ∀ x ∈ J, IntegrableOn (fun y : ℝ => (g x y : ℂ)*P.eval (y : ℂ)) s volume ∧
      (∫ y in s, ‖(g x y : ℂ)*P.eval (y : ℂ)‖) ≤ K := by
  let d := P.natDegree
  let A : ℝ := ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨b,hb⟩ := h d
  obtain ⟨_,h₀⟩ := h 0
  refine ⟨A*b,fun x hx => ?_⟩
  obtain ⟨hi,hb'⟩ := hb x hx
  have hg : IntegrableOn (g x) s volume := by simpa using (h₀ x hx).1
  let f := fun y : ℝ => (g x y : ℂ)*P.eval (y : ℂ)
  let H := fun y : ℝ => A * ‖(1+y^2)^d * g x y‖
  have hMeas : AEStronglyMeasurable f (volume.restrict s) :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (P.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  have hDom (y : ℝ) : ‖f y‖ ≤ H y := by
    have hP := polynomial_norm_eval_le_lyapunov P d (by dsimp [d]; omega) y
    change ‖(g x y : ℂ)*P.eval (y : ℂ)‖ ≤ A*‖(1+y^2)^d*g x y‖
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hP (norm_nonneg (g x y))
  have hH : IntegrableOn H s volume := hi.norm.const_mul A
  have hf : IntegrableOn f s volume := hH.mono' hMeas (.of_forall hDom)
  refine ⟨hf,(integral_mono hf.norm hH hDom).trans ?_⟩
  simp only [H,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb' hA

/-- The two estimates produced by the confluent minor, each with a nonnegative
even polynomial multiplier, recover all complex polynomial tests of the
unweighted row on the same compact set of starts. -/
theorem compact_row_bounds_of_disjoint_even_anchors {n m : ℕ} {J s : Set ℝ}
    {g : ℝ → ℝ → ℝ} (w : Fin n → ℝ) (v : Fin m → ℝ) (h : ∀ i j, w i ≠ v j)
    (hW : ∀ d : ℕ, ∃ K : ℝ, ∀ x ∈ J,
      IntegrableOn (fun y : ℝ => ((1+y^2)^d * ∏ i, (y-w i)) * g x y) s volume ∧
      (∫ y in s, ‖((1+y^2)^d * ∏ i, (y-w i)) * g x y‖) ≤ K)
    (hV : ∀ d : ℕ, ∃ K : ℝ, ∀ x ∈ J,
      IntegrableOn (fun y : ℝ => ((1+y^2)^d * ∏ j, (y-v j)) * g x y) s volume ∧
      (∫ y in s, ‖((1+y^2)^d * ∏ j, (y-v j)) * g x y‖) ≤ K)
    (P : ℂ[X]) :
    ∃ K : ℝ, ∀ x ∈ J, IntegrableOn (fun y : ℝ => (g x y : ℂ)*P.eval (y : ℂ)) s volume ∧
      (∫ y in s, ‖(g x y : ℂ)*P.eval (y : ℂ)‖) ≤ K := by
  apply compact_row_bounds_of_disjoint_anchors w v h _ _ P
  · apply compact_polynomial_row_bound_of_even
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hW
  · apply compact_polynomial_row_bound_of_even
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hV

end
end ExactSolIPS
