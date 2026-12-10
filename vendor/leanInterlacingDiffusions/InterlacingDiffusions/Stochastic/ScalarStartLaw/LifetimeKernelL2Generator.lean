module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2
public import Mathlib.Analysis.Complex.RealDeriv
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakDerivative
import Mathlib.Tactic

/-! The weak interior generator identity for the actual L² semigroup derivative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The two real components of the exact weak test of a reversible
complex L² operator. -/
theorem inner_speedKernelL2Operator_real_test
    (μ : Measure ℝ) [SFinite μ] (κ : Kernel ℝ ℝ) [IsFiniteKernel κ]
    (hMass : ∀ x, κ x univ ≤ 1) (hRev : Measure.map Prod.swap (μ ⊗ₘ κ) = μ ⊗ₘ κ)
    (j : ℝ → ℝ) (hj : Measurable j) (hji : Integrable j μ)
    (J f : Lp ℂ 2 μ) (hJ : (fun x => J x) =ᵐ[μ] fun x => (j x : ℂ))
    (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun x => f x) =ᵐ[μ] g) :
    inner ℂ J (kernelL2Operator μ κ hMass hRev f) =
      (∫ x, j x * (∫ y, (g y).re ∂κ x) ∂μ : ℝ) +
        (∫ x, j x * (∫ y, (g y).im ∂κ x) ∂μ : ℝ) * Complex.I := by
  let V (x : ℝ) := (j x : ℂ) * (∫ y, g y ∂κ x)
  let S := kernelL2Operator μ κ hMass hRev
  have hA : (fun x => S f x) =ᵐ[μ] fun x => ∫ y, g y ∂κ x :=
    (kernelL2Operator_apply_ae μ κ hMass hRev f).trans
      (ae_kernel_action_congr μ κ hRev
        (Lp.stronglyMeasurable f).measurable hg hfg)
  have he : inner ℂ J (S f) = ∫ x, V x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ,hA] with x hJx hAx
    rw [hJx,hAx,RCLike.inner_apply']
    change (star (j x : ℂ)) * (∫ y, g y ∂κ x) = V x
    simp [V]
  have hgi (x : ℝ) : Integrable g (κ x) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hG)
  have hVi : Integrable V μ := by
    refine (hji.norm.mul_const C).mono'
      ((Complex.continuous_ofReal.measurable.comp hj).mul
        hg.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable ?_
    apply ae_of_all _
    intro x
    change ‖(j x : ℂ)*(∫ y, g y ∂κ x)‖ ≤ ‖j x‖*C
    rw [norm_mul,Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hμ : (κ x).real univ ≤ 1 := by
      simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hMass x)
    exact (norm_integral_le_of_norm_le_const (μ := κ x) (ae_of_all _ hG)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ hC)
  have hRe (x : ℝ) : (V x).re = j x * (∫ y, (g y).re ∂κ x) := by
    have hi : (∫ y, (g y).re ∂κ x) = (∫ y, g y ∂κ x).re := integral_re (hgi x)
    rw [hi]
    simp [V,Complex.mul_re]
  have hIm (x : ℝ) : (V x).im = j x * (∫ y, (g y).im ∂κ x) := by
    have hi : (∫ y, (g y).im ∂κ x) = (∫ y, g y ∂κ x).im := integral_im (hgi x)
    rw [hi]
    simp [V,Complex.mul_im]
  change inner ℂ J (S f) = _
  rw [he]
  have h := (integral_re_add_im hVi).symm
  change (∫ x, V x ∂μ) = (∫ x, (V x).re ∂μ : ℝ) + (∫ x, (V x).im ∂μ : ℝ) * Complex.I at h
  simp_rw [hRe,hIm] at h
  exact h

section ActualScalar

open InterlacingDiffusions
open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

private theorem inner_actualLifetimeL2Operator_real_test
    (j : ℝ → ℝ) (hj : Measurable j) (hji : Integrable j (scalarSpeedMeasure a b I c k))
    (J f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hJ : (fun x => J x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (j x : ℂ))
    (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] g) (t : ℝ≥0) :
    let μ := scalarSpeedMeasure a b I c k
    let κ := F.realTimeKernel R t
    inner ℂ J (actualLifetimeL2Operator F R hnull hc hk t f) =
      (∫ x, j x * (∫ y, (g y).re ∂κ x) ∂μ : ℝ) +
        (∫ x, j x * (∫ y, (g y).im ∂κ x) ∂μ : ℝ) * Complex.I :=
  inner_speedKernelL2Operator_real_test _ (F.realTimeKernel R t)
    (fun x => F.realStartKernel_mass_le_one R (x,t)) (F.speedPairMeasure_swap R hnull hc hk t)
    j hj hji J f hJ g hg C hC hG hfg

/-- For the actual L² semigroup the positive-time operator derivative
satisfies the weak backward generator identity on every L² input. -/
theorem actualLifetimeL2Operator_weak_generator
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I)
    (J L : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (hJ : (fun x => J x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (j x : ℂ))
    (hL : (fun x => L x) =ᵐ[scalarSpeedMeasure a b I c k]
      fun x => (scalarDiffusionGenerator a b j x : ℂ))
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) {t : ℝ} (ht : 0 < t) :
    let S (s : ℝ) := actualLifetimeL2Operator F R hnull hc hk s.toNNReal
    inner ℂ J ((deriv S t) f) = inner ℂ L (S t f) := by
  let μ := scalarSpeedMeasure a b I c k
  let H := Lp ℂ 2 μ
  let S (s : ℝ) := actualLifetimeL2Operator F R hnull hc hk s.toNNReal
  let D := deriv S t
  let Lj := scalarDiffusionGenerator a b j
  have hji := integrable_scalarSpeedMeasure_compactSupport R hc hk hj.continuous hK hKI
  obtain ⟨hLc,hLK,hLS⟩ := scalarGenerator_continuous_compactSupport R hj hK hKI
  have hLi := integrable_scalarSpeedMeasure_compactSupport R hc hk hLc hLK (hLS.trans hKI)
  let CSet := {f : H | ∃ g : ℝ → ℂ, (fun x => f x) =ᵐ[μ] g ∧
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ I}
  let Equal := {f : H | inner ℂ J (D f) = inner ℂ L (S t f)}
  have hClosed : IsClosed Equal := isClosed_eq
    ((innerSL ℂ J).continuous.comp D.continuous)
    ((innerSL ℂ L).continuous.comp (S t).continuous)
  have hEq : CSet ⊆ Equal := by
    rintro v ⟨g,hvg,hg,hK',_⟩
    obtain ⟨B,hB⟩ := hK'.exists_bound_of_continuousOn hg.continuousOn
    let C := max B 0
    have hC : 0 ≤ C := le_max_right _ _
    have hG (x : ℝ) : ‖g x‖ ≤ C := by
      by_cases hx : x ∈ tsupport g
      · exact (hB x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact hC
    have hRe := F.weak_heat_hasDerivAt R hnull hc hk j hj hK hKI
      (fun y => (g y).re) (Complex.continuous_re.measurable.comp hg.measurable) C hC
      (fun y => (Complex.abs_re_le_norm _).trans (hG y)) ht
    have hIm := F.weak_heat_hasDerivAt R hnull hc hk j hj hK hKI
      (fun y => (g y).im) (Complex.continuous_im.measurable.comp hg.measurable) C hC
      (fun y => (Complex.abs_im_le_norm _).trans (hG y)) ht
    have hd : HasDerivAt (fun s => inner ℂ J (S s v)) (inner ℂ L (S t v)) t := by
      rw [inner_actualLifetimeL2Operator_real_test F R hnull hc hk Lj hLc.measurable hLi
        L v hL g hg.measurable C hC hG hvg t.toNNReal]
      apply ((hRe.ofReal_comp).add (hIm.ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
      exact Eventually.of_forall fun s =>
        (inner_actualLifetimeL2Operator_real_test F R hnull hc hk j hj.continuous.measurable hji
          J v hJ g hg.measurable C hC hG hvg s.toNNReal)
    let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
    let innerJ : H →L[ℝ] ℂ := (innerSL ℂ J).restrictScalars ℝ
    have hOp := actualLifetimeL2Operator_hasDerivAt F R hnull hc hk ht
    have hd' : HasDerivAt (fun s => inner ℂ J (S s v)) (inner ℂ J (D v)) t :=
      (innerJ.comp ev).hasFDerivAt.comp_hasDerivAt t hOp
    exact hd'.unique hd
  have hDense : Dense CSet := speedL2_dense_continuous_compact R hc hk
  exact (hClosed.closure_subset_iff.mpr hEq) (hDense f)


include R hc hk in
theorem compact_real_memLp_complexified
    (j : ℝ → ℝ) (hj : Continuous j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I) :
    MemLp (fun x => (j x : ℂ)) 2 (scalarSpeedMeasure a b I c k) := by
  have hSupport : tsupport (fun x => (j x)^2) ⊆ tsupport j := by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [hz])
  have hQ : Integrable (fun x => (j x)^2) (scalarSpeedMeasure a b I c k) :=
    integrable_scalarSpeedMeasure_compactSupport R hc hk (hj.pow 2)
      (hK.of_isClosed_subset (isClosed_tsupport _) hSupport) (hSupport.trans hKI)
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp hj).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hQ

/-- The compact real generator test and its image come from actual L²
classes under (R), and satisfy the weak equation for arbitrary L² input. -/
theorem exists_actualLifetimeL2Operator_weak_generator
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I) :
    let μ := scalarSpeedMeasure a b I c k
    let S (s : ℝ) := actualLifetimeL2Operator F R hnull hc hk s.toNNReal
    ∃ J L : Lp ℂ 2 μ,
      ((fun x => J x) =ᵐ[μ] fun x => (j x : ℂ)) ∧
      ((fun x => L x) =ᵐ[μ] fun x => (scalarDiffusionGenerator a b j x : ℂ)) ∧
      ∀ f : Lp ℂ 2 μ, ∀ t > 0, inner ℂ J ((deriv S t) f) = inner ℂ L (S t f) := by
  have hJ := compact_real_memLp_complexified R hc hk j hj.continuous hK hKI
  obtain ⟨hC,hLK,hS⟩ := scalarGenerator_continuous_compactSupport R hj hK hKI
  have hL := compact_real_memLp_complexified R hc hk (scalarDiffusionGenerator a b j)
    hC hLK (hS.trans hKI)
  exact ⟨hJ.toLp _,hL.toLp _,hJ.coeFn_toLp,hL.coeFn_toLp,
    fun f t ht => actualLifetimeL2Operator_weak_generator F R hnull hc hk j hj hK hKI
      _ _ hJ.coeFn_toLp hL.coeFn_toLp f ht⟩

end ActualScalar
end InterlacingDiffusions.Stochastic.ScalarStartLaw
