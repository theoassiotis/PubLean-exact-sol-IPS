module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelL2Generator

/-! The positive-time operator derivative of the genuine one-wall law
has the original weak generator on compact interior tests. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)

set_option quotPrecheck false
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "μ" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 μ
local notation "mass" => fun t x => F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (x,t)
local notation "rev" => F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc hk
local notation "S" => (fun (s : ℝ) => F.l2Operator hNull R D L hb hρ hnoise hc hk s.toNNReal)

theorem l2Operator_weak_generator
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I)
    (J Lj : H) (hJ : (fun x => J x) =ᵐ[μ] fun x => (j x : ℂ))
    (hLj : (fun x => Lj x) =ᵐ[μ] fun x => (scalarDiffusionGenerator a b j x : ℂ))
    (f : H) {t : ℝ} (ht : 0 < t) :
    inner ℂ J ((deriv S t) f) = inner ℂ Lj (S t f) := by
  let G := scalarDiffusionGenerator a b j
  have hjI := integrable_scalarSpeedMeasure_compactSupport R hc hk hj.continuous hK hKI
  obtain ⟨hG,hGK,hGS⟩ := scalarGenerator_continuous_compactSupport R hj hK hKI
  have hGI := integrable_scalarSpeedMeasure_compactSupport R hc hk hG hGK (hGS.trans hKI)
  let Dom := {v : H | ∃ g : ℝ → ℂ, (fun x => v x) =ᵐ[μ] g ∧
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ I}
  let EqSet := {v : H | inner ℂ J ((deriv S t) v) = inner ℂ Lj (S t v)}
  have hClosed : IsClosed EqSet := isClosed_eq
    ((innerSL ℂ J).continuous.comp (deriv S t).continuous)
    ((innerSL ℂ Lj).continuous.comp (S t).continuous)
  have hEq : Dom ⊆ EqSet := by
    rintro v ⟨g,hvg,hg,hgK,_⟩
    obtain ⟨B,hB⟩ := hgK.exists_bound_of_continuousOn hg.continuousOn
    let C := max B 0
    have hC : 0 ≤ C := le_max_right _ _
    have hGB (x : ℝ) : ‖g x‖ ≤ C := by
      by_cases hx : x ∈ tsupport g
      · exact (hB x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact hC
    let W (s : ℝ) := inner ℂ Lj (S s v)
    let initial : ℂ := (∫ x, j x * (g x).re ∂μ : ℝ) +
      (∫ x, j x * (g x).im ∂μ : ℝ) * Complex.I
    have hW : Continuous W := by
      apply (innerSL ℂ Lj).continuous.comp
      exact (F.l2Operator_stronglyContinuous hNull R D L hb hρ hnoise hc hk v).comp continuous_real_toNNReal
    have weak (u : ℝ≥0) (p : ℝ → ℝ) (hp : Measurable p) (hpB : ∀ x, ‖p x‖ ≤ C) :
        (∫ x, j x * (∫ y, p y ∂κ u x) ∂μ) =
          (∫ x, j x * p x ∂μ) +
          ∫ s in Ioc (0 : ℝ) (u : ℝ), ∫ x, G x * (∫ y, p y ∂κ s.toNNReal x) ∂μ := by
      have hr := reversible_speed_weak_heat_integral R hc hk (F.realStartKernel hNull R D L hb hρ hnoise)
        (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise) rev
        j hj hK hKI p hp C hC hpB u
        (fun x => F.integral_realTimeKernel_dynkin hNull R D L hb hρ hnoise x j hj hK hKI u)
      exact sub_eq_iff_eq_add'.mp hr
    have hpairJ (s : ℝ) :=
      inner_speedKernelL2Operator_real_test μ (κ s.toNNReal) (mass s.toNNReal) (rev s.toNNReal)
        j hj.continuous.measurable hjI J v hJ g hg.measurable C hC hGB hvg
    have hpairG (s : ℝ) :=
      inner_speedKernelL2Operator_real_test μ (κ s.toNNReal) (mass s.toNNReal) (rev s.toNNReal)
        G hG.measurable hGI Lj v hLj g hg.measurable C hC hGB hvg
    have hWre (s : ℝ) : (W s).re = ∫ x, G x * (∫ y, (g y).re ∂κ s.toNNReal x) ∂μ := by
      change (inner ℂ Lj (S s v)).re = _
      rw [show inner ℂ Lj (S s v) = _ from hpairG s]
      simp [Complex.add_re,Complex.mul_re]
    have hWim (s : ℝ) : (W s).im = ∫ x, G x * (∫ y, (g y).im ∂κ s.toNNReal x) ∂μ := by
      change (inner ℂ Lj (S s v)).im = _
      rw [show inner ℂ Lj (S s v) = _ from hpairG s]
      simp [Complex.add_im,Complex.mul_im]
    have hPrimitive : ∀ᶠ s : ℝ in 𝓝 t,
        inner ℂ J (S s v) = initial + ∫ r in 0..s, W r := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hRe := weak s.toNNReal (fun x => (g x).re)
        (Complex.continuous_re.measurable.comp hg.measurable)
        (fun x => (Complex.abs_re_le_norm _).trans (hGB x))
      have hIm := weak s.toNNReal (fun x => (g x).im)
        (Complex.continuous_im.measurable.comp hg.measurable)
        (fun x => (Complex.abs_im_le_norm _).trans (hGB x))
      rw [Real.coe_toNNReal s hs.le] at hRe hIm
      have hWI : IntegrableOn W (Ioc (0:ℝ) s) :=
        (hW.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hInt := (integral_re_add_im hWI).symm
      change (∫ r in Ioc (0:ℝ) s, W r) =
        (∫ r in Ioc (0:ℝ) s, (W r).re : ℝ) +
          (∫ r in Ioc (0:ℝ) s, (W r).im : ℝ) * Complex.I at hInt
      simp_rw [hWre,hWim] at hInt
      rw [show inner ℂ J (S s v) = _ from hpairJ s,hRe,hIm,
        intervalIntegral.integral_of_le hs.le,hInt]
      simp only [initial,Complex.ofReal_add]
      ring
    have hd0 := (intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 t)
      hW.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).const_add initial
    have hd := hd0.congr_of_eventuallyEq hPrimitive
    let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
    let iJ : H →L[ℝ] ℂ := (innerSL ℂ J).restrictScalars ℝ
    have hOp := F.l2Operator_hasDerivAt hNull R D L hb hρ hnoise hc hk ht
    have hd' : HasDerivAt (fun s => inner ℂ J (S s v)) (inner ℂ J ((deriv S t) v)) t :=
      (iJ.comp ev).hasFDerivAt.comp_hasDerivAt t hOp
    exact hd'.unique hd
  have hDense : Dense Dom := speedL2_dense_continuous_compact R hc hk
  exact (hClosed.closure_subset_iff.mpr hEq) (hDense f)

theorem exists_l2Operator_weak_generator
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I) :
    ∃ J Lj : H, ((fun x => J x) =ᵐ[μ] fun x => (j x : ℂ)) ∧
      ((fun x => Lj x) =ᵐ[μ] fun x => (scalarDiffusionGenerator a b j x : ℂ)) ∧
      ∀ f : H, ∀ t > 0, inner ℂ J ((deriv S t) f) = inner ℂ Lj (S t f) := by
  have hJ := compact_real_memLp_complexified R hc hk j hj.continuous hK hKI
  obtain ⟨hC,hLK,hS⟩ := scalarGenerator_continuous_compactSupport R hj hK hKI
  have hL := compact_real_memLp_complexified R hc hk (scalarDiffusionGenerator a b j)
    hC hLK (hS.trans hKI)
  exact ⟨hJ.toLp _,hL.toLp _,hJ.coeFn_toLp,hL.coeFn_toLp,
    fun f t ht => F.l2Operator_weak_generator hNull R D L hb hρ hnoise hc hk
      j hj hK hKI _ _ hJ.coeFn_toLp hL.coeFn_toLp f ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
