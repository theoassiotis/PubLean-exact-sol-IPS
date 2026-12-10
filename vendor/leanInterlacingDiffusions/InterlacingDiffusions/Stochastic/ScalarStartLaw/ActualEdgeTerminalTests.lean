module

public import InterlacingDiffusions.Analysis.EdgeTerminalTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgePrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarHigherSource

/-! The actual weighted edge columns have polynomial bounds uniform over
all interior starts and any bounded range of positive elapsed times. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => (fun t x y : ℝ =>
  actualLifetimeRegularDensity F R hNull hc hk (Real.toNNReal t) x y)

include hNull hc hk in
private theorem actualDensity_integral_le_one {t : ℝ} (ht : 0 < t) (x : I) :
    (∫ z, p t x.val z) ≤ 1 := by
  obtain ⟨hP,hPos,_,_⟩ := actualLifetimeRegularDensity_properties F R hNull hc hk
    (Real.toNNReal_pos.mpr ht)
  have hMass := F.kernel_mass_le_one R (x,t.toNNReal)
  rw [(hP x).2,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hP x).1 (ae_of_all _ (hPos x))] at hMass
  exact ENNReal.ofReal_le_one.mp hMass

set_option maxHeartbeats 850000 in
/-- A weighted nonpositive edge column is uniformly bounded after moving
the derivatives to the test. A weighted positive column grows at most as
its explicit Lyapunov moment. Neither bound requires a compact start
chart nor a positive lower bound on elapsed time. -/
theorem exists_actualEdgeScalar_column_bound
    (a₂ a₁ a₀ b₁ b₀ : ℝ)
    (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
    (hb : ∀ z ∈ I, b z = b₁*z+b₀)
    (upper : Bool) (m : ℤ) (T : ℝ≥0)
    {l u : ℝ} (hlu : l ≤ u) (hBox : Icc l u ⊆ I)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hSupport : tsupport f ⊆ Ioo l u) :
    ∃ C ≥ 0, ∀ t x : ℝ, 0 < t → t.toNNReal ≤ T → x ∈ I →
      ‖∫ y in Icc l u, f y * edgeScalarEntryBySide upper I p m t x y‖ ≤
        C * edgeEvenMomentTest (m-1).toNat x := by
  by_cases hm : 0 < m
  · let d := (m-1).toNat
    have hIndex : (d : ℤ)+1 = m := by dsimp [d]; omega
    let M := max |l| |u|
    have hM : 0 ≤ M := (abs_nonneg l).trans (le_max_left _ _)
    have hY (y : ℝ) (hy : y ∈ Icc l u) : |y| ≤ M := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left |l| |u|)).trans ((neg_abs_le l).trans hy.1),
        hy.2.trans ((le_abs_self u).trans (le_max_right _ _))⟩
    obtain ⟨C₁,hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    let C₀ := max C₁ 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    obtain ⟨A,B₀,hA,hB₀,hGa,hGb⟩ := exists_edge_growth_of_quadratic_affine a₂ a₁ a₀ b₁ b₀ ha hb
    let D := (M+1)^d * Real.exp (edgeEvenMomentCoeff A B₀ d*T)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨(C₀*D)*volume.real (Icc l u),by positivity,?_⟩
    intro t x ht hT hx
    have hBnd (y : ℝ) (hy : y ∈ Icc l u) :
        ‖edgeScalarEntryBySide upper I p m t x y‖ ≤ D * edgeEvenMomentTest d x := by
      rw [← hIndex,actualEdgePositiveScalarEntry_eq_action F R hNull hc hk upper d ht hx y]
      have h := F.norm_edgeScalarAction_le_on_bounded R hA hB₀ hGa hGb
        (measurable_edgePositiveScalarPayoff upper R.isOpen.measurableSet d y)
        d (show 0 ≤ (M+1)^d by positivity)
        (norm_edgePositiveScalarPayoff_le upper I d hM (hY y hy))
        (abs_nonneg x) T hT (le_refl |x|)
      have he : |x|^(2*(d+1)) = x^(2*(d+1)) := by
        rw [← abs_pow,abs_of_nonneg ((even_two_mul (d+1)).pow_nonneg x)]
      rw [he] at h
      exact h.trans_eq (by unfold D edgeEvenMomentTest; ring)
    have hPoint (y : ℝ) (hy : y ∈ Icc l u) :
        ‖f y * edgeScalarEntryBySide upper I p m t x y‖ ≤
          (C₀*D) * edgeEvenMomentTest d x := by
      rw [norm_mul,mul_assoc C₀]
      exact mul_le_mul ((hC₁ y hy).trans (le_max_left _ _)) (hBnd y hy) (norm_nonneg _) hC₀
    exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hPoint).trans_eq (by ring)
  · let n := (-m).toNat
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv n (by simp)).continuousOn
    let C := max M 0
    have hC : 0 ≤ C := le_max_right _ _
    refine ⟨C,hC,?_⟩
    intro t x ht _ hx
    have hAs : ContDiffOn ℝ ∞ a I :=
      (show ContDiff ℝ ∞ (fun z : ℝ => a₂*z^2+a₁*z+a₀) by fun_prop).contDiffOn.congr ha
    have hBs : ContDiffOn ℝ ∞ b I :=
      (show ContDiff ℝ ∞ (fun z : ℝ => b₁*z+b₀) by fun_prop).contDiffOn.congr hb
    have hq := actualLifetimeRegularDensity_contDiffOn_terminal_of_smooth F R hNull hc hk hAs hBs
      (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩
    have hP := actualLifetimeRegularDensity_properties F R hNull hc hk (Real.toNNReal_pos.mpr ht)
    have hPos : ∀ z, 0 ≤ p t x z := hP.2.1 ⟨x,hx⟩
    have hEntry : edgeScalarEntryBySide upper I p m t x = iteratedDeriv n (p t x) := by
      cases upper <;> funext y <;> simp [edgeScalarEntryBySide,edgeLowerScalarEntry,edgeUpperScalarEntry,hm,n]
    rw [hEntry]
    have h := norm_setIntegral_mul_iteratedTerminalDeriv_le hlu R.isOpen hBox hf hSupport hq
      (fun z _ => hPos z) n (M := C) (fun z hz => (hM z hz).trans (le_max_left _ _))
    have hMass := (setIntegral_le_integral (s := Icc l u) (hP.1 ⟨x,hx⟩).1
      (ae_of_all _ hPos)).trans (actualDensity_integral_le_one F R hNull hc hk ht ⟨x,hx⟩)
    have hTest : 1 ≤ edgeEvenMomentTest (m-1).toNat x := by
      unfold edgeEvenMomentTest
      linarith only [(even_two_mul ((m-1).toNat+1)).pow_nonneg x]
    exact h.trans (mul_le_mul_of_nonneg_left (hMass.trans hTest) hC)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
