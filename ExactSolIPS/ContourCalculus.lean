module

public import ExactSolIPS.NewtonContour
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace ExactSolIPS

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def contourKnot (γ : Contour) (n : ℕ) : ℝ :=
  γ.knots ⟨min n γ.pieces, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem contourKnot_eq (γ : Contour) (n : ℕ) (hn : n ≤ γ.pieces) :
    contourKnot γ n = γ.knots ⟨n,Nat.lt_succ_of_le hn⟩ := by
  simp only [contourKnot, min_eq_left hn]

private theorem contourKnot_zero (γ : Contour) : contourKnot γ 0 = 0 := by
  rw [contourKnot_eq γ 0 (Nat.zero_le _)]
  exact γ.startsAtZero

private theorem contourKnot_last (γ : Contour) : contourKnot γ γ.pieces = 1 := by
  rw [contourKnot_eq γ γ.pieces le_rfl]
  exact γ.endsAtOne

private theorem contourKnot_interval (γ : Contour) (k : ℕ) (hk : k < γ.pieces) :
    contourKnot γ k < contourKnot γ (k+1) ∧
      Icc (contourKnot γ k) (contourKnot γ (k+1)) ⊆ Icc 0 1 ∧
      ContDiffOn ℝ 1 γ.path (Icc (contourKnot γ k) (contourKnot γ (k+1))) := by
  let i : Fin γ.pieces := ⟨k,hk⟩
  have h₁ : contourKnot γ k = γ.knots i.castSucc := contourKnot_eq γ k hk.le
  have h₂ : contourKnot γ (k+1) = γ.knots i.succ := contourKnot_eq γ (k+1) hk
  rw [h₁, h₂]
  refine ⟨γ.orderedKnots (Fin.castSucc_lt_succ (i := i)), ?_, γ.differentiablePieces i⟩
  intro u hu
  exact ⟨by rw [← γ.startsAtZero]; exact (γ.orderedKnots.monotone (Fin.zero_le _)).trans hu.1,
    by rw [← γ.endsAtOne]; exact hu.2.trans (γ.orderedKnots.monotone (Fin.le_last _))⟩

private theorem contourIntegrable_on_piece (γ : Contour) (F : ℂ → ℂ)
    (hF : ContinuousOn F (γ.path '' Icc 0 1)) (k : ℕ) (hk : k < γ.pieces) :
    IntervalIntegrable (fun u => deriv γ.path u * F (γ.path u)) volume
      (contourKnot γ k) (contourKnot γ (k+1)) := by
  obtain ⟨hlt,hsub,hSmooth⟩ := contourKnot_interval γ k hk
  let D := Icc (contourKnot γ k) (contourKnot γ (k+1))
  have hd : ContinuousOn (derivWithin γ.path D) D :=
    hSmooth.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hprod : ContinuousOn (fun u => derivWithin γ.path D u * F (γ.path u)) D :=
    hd.mul (hF.comp (γ.continuous.mono hsub) (fun u hu => mem_image_of_mem _ (hsub hu)))
  apply (hprod.intervalIntegrable_of_Icc hlt.le).congr_uIoo
  intro u hu
  rw [uIoo_of_le hlt.le] at hu
  change derivWithin γ.path (Icc (contourKnot γ k) (contourKnot γ (k+1))) u * F (γ.path u) =
    deriv γ.path u * F (γ.path u)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]

/-- Every continuous function on the image of a source contour has a genuine
absolutely integrable parametrized integrand. Knots have measure zero. -/
theorem contourIntegrable_of_continuousOn (γ : Contour) (F : ℂ → ℂ)
    (hF : ContinuousOn F (γ.path '' Icc 0 1)) : ContourIntegrable γ F := by
  have h := IntervalIntegrable.trans_iterate (a := contourKnot γ)
    (n := γ.pieces) (contourIntegrable_on_piece γ F hF)
  simpa only [ContourIntegrable, contourKnot_zero, contourKnot_last] using h

/-- A global complex primitive on the curve evaluates the actual contour
integral at the endpoints. The proof uses the real chain rule on every piece. -/
theorem contourIntegral_eq_sub_of_primitive (γ : Contour) (F G : ℂ → ℂ)
    (hF : ContinuousOn F (γ.path '' Icc 0 1))
    (hG : ∀ z ∈ γ.path '' Icc 0 1, HasDerivAt G (F z) z) :
    contourIntegral γ F = G (γ.path 1) - G (γ.path 0) := by
  have hpiece (k : ℕ) (hk : k < γ.pieces) :=
    contourIntegrable_on_piece γ F hF k hk
  have hstep (k : ℕ) (hk : k < γ.pieces) :
      (∫ u in contourKnot γ k..contourKnot γ (k+1), deriv γ.path u * F (γ.path u)) =
        G (γ.path (contourKnot γ (k+1))) - G (γ.path (contourKnot γ k)) := by
    obtain ⟨hl,hs,hSmooth⟩ := contourKnot_interval γ k hk
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun u => G (γ.path u)) (f' := fun u => deriv γ.path u * F (γ.path u)) hl.le
    · have hGc : ContinuousOn G (γ.path '' Icc 0 1) := fun z hz =>
        (hG z hz).continuousAt.continuousWithinAt
      exact hGc.comp (γ.continuous.mono hs) (fun u hu => mem_image_of_mem _ (hs hu))
    · intro u hu
      have hu' : u ∈ Icc (contourKnot γ k) (contourKnot γ (k+1)) := ⟨hu.1.le,hu.2.le⟩
      have hp := ((hSmooth.differentiableOn_one u hu').differentiableAt
        (Icc_mem_nhds hu.1 hu.2)).hasDerivAt
      exact (hG _ (mem_image_of_mem _ (hs hu'))).scomp u hp
    · exact hpiece k hk
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (a := contourKnot γ) hpiece
  rw [contourKnot_zero, contourKnot_last] at hSum
  unfold contourIntegral
  rw [← hSum]
  simp_rw [Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.mp hk)]
  simpa only [contourKnot_last, contourKnot_zero] using
    (Finset.sum_range_sub (fun k => G (γ.path (contourKnot γ k))) γ.pieces)

theorem contourIntegral_eq_zero_of_primitive (γ : Contour) (F G : ℂ → ℂ)
    (hF : ContinuousOn F (γ.path '' Icc 0 1))
    (hG : ∀ z ∈ γ.path '' Icc 0 1, HasDerivAt G (F z) z) :
    contourIntegral γ F = 0 := by
  rw [contourIntegral_eq_sub_of_primitive γ F G hF hG, γ.closed, sub_self]

/-- A holomorphic remainder on an enclosing open disc integrates to zero
along the actual piecewise smooth closed curve. -/
theorem contourIntegral_eq_zero_of_differentiableOn_ball (γ : Contour) (F : ℂ → ℂ)
    {c : ℂ} {R : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball c R))
    (hγ : MapsTo γ.path (Icc 0 1) (Metric.ball c R)) : contourIntegral γ F = 0 := by
  obtain ⟨G,hG⟩ := hF.isExactOn_ball
  have hs : γ.path '' Icc 0 1 ⊆ Metric.ball c R := image_subset_iff.mpr hγ
  exact contourIntegral_eq_zero_of_primitive γ F G (hF.continuousOn.mono hs)
    (fun z hz => hG z (hs hz))

private theorem continuousOn_contour_pole (γ : Contour) (q : ℂ)
    (hq : q ∉ γ.path '' Icc 0 1) (m : ℤ) :
    ContinuousOn (fun z => (z-q)^m) (γ.path '' Icc 0 1) := by
  intro z hz
  have hne : z - q ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ hz)
  exact (((hasDerivAt_zpow m (z-q) (Or.inl hne)).comp z
    ((hasDerivAt_id z).sub_const q)).continuousAt).continuousWithinAt

/-- Every pole power of order at least two has zero contour integral.
The primitive is the preceding integer power divided by its exponent. -/
theorem contourIntegral_higherPole_eq_zero (γ : Contour) (q : ℂ)
    (hq : q ∉ γ.path '' Icc 0 1) (m : ℤ) (hm : m ≠ 0) :
    contourIntegral γ (fun z => (z-q)^(m-1)) = 0 := by
  apply contourIntegral_eq_zero_of_primitive γ _ (fun z => (z-q)^m / (m : ℂ))
    (continuousOn_contour_pole γ q hq (m-1))
  intro z hz
  have hne : z - q ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ hz)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hd := ((hasDerivAt_zpow m (z-q) (Or.inl hne)).comp z
    ((hasDerivAt_id z).sub_const q)).div_const (m : ℂ)
  simpa only [Function.comp_apply, id_eq, mul_one, mul_comm (m : ℂ),
    mul_div_cancel_right₀ _ hmC] using hd

/-- Finite principal parts contribute exactly their simple-pole coefficients
weighted by winding. Repeated-location terms cause no exceptional case. -/
theorem contourIntegral_finitePrincipalParts {α : Type*} (γ : Contour)
    (s : Finset α) (q c : α → ℂ) (n : α → ℕ)
    (hq : ∀ i ∈ s, q i ∉ γ.path '' Icc 0 1) :
    contourIntegral γ (fun z => ∑ i ∈ s, (z-q i)^(-(n i : ℤ)-1) * c i) =
      ∑ i ∈ s, (if n i = 0 then winding γ (q i) * contourNormalization else 0) * c i := by
  rw [contourIntegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [contourIntegral_mul_const]
    by_cases h : n i = 0
    · have hden : contourNormalization ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      simp only [h, ite_true, Nat.cast_zero, neg_zero, zero_sub, zpow_neg, zpow_one, winding,
        div_mul_cancel₀ _ hden]
    · have hn : -(n i : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast h)
      rw [contourIntegral_higherPole_eq_zero γ (q i) (hq i hi) _ hn, ite_eq_right h]
  · intro i hi
    apply contourIntegrable_of_continuousOn γ
    exact (continuousOn_contour_pole γ (q i) (hq i hi) _).mul continuousOn_const

/-- The literal Newton prefix-pole integrands are absolutely integrable
on every admissible contour, with arbitrary multiplicities of the nodes. -/
theorem contourIntegrable_prefix_of_admissible
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (pC : DensityExtension p) (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : y ∈ I.carrier)
    (x : Fin N → ℝ) (γ : Contour) (hγ : AdmissibleContour x (pC.region t y) γ) (i : Fin N) :
    ContourIntegrable γ (fun z => pC.density t z y / newtonPrefixDenominator x i z) := by
  apply contourIntegrable_of_continuousOn γ
  apply ((pC.analytic t ht y hy).2.continuousOn.mono (image_subset_iff.mpr hγ.1)).div
  · unfold newtonPrefixDenominator
    fun_prop
  · intro z hz
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      sub_ne_zero.mpr (fun h => (hγ.2.2.1 j).1 (h ▸ hz))

end
end ExactSolIPS
