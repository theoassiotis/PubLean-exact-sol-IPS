module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelEvaluationBounds
import Mathlib.Tactic

/-! Actual L² evaluation from compact nonnegative kernel-test estimates.
The extension retains integrability of the actual row integrals and uses
absolute continuity to respect the L² equivalence classes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Only compact nonnegative real tests are assumed. No evaluation map or
bound for general L² vectors is a field of this hypothesis. -/
structure CompactNonnegativeL2Bounds (ν : Measure ℝ) (κ : Kernel ℝ ℝ)
    (I J : Set ℝ) (M : ℝ) : Prop where
  test : ∀ (K : Set ℝ), IsCompact K → K ⊆ I →
    ∀ (f : Lp ℂ 2 ν) (g : ℝ → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
    ∀ C : ℝ, (∀ y, ‖g y‖ ≤ C) → (∀ y ∉ K, g y = 0) →
    ((fun y => f y) =ᵐ[ν] fun y => (g y : ℂ)) →
    (∀ x ∈ J, |∫ y, g y ∂κ x| ≤ M * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        |(∫ y, g y ∂κ z) - ∫ y, g y ∂κ x| ≤ M * ‖f‖ * ‖z-x‖

private theorem exists_Lp_representative_norm_le {ν : Measure ℝ} (f : Lp ℂ 2 ν)
    {g : ℝ → ℂ} (hg : Measurable g) (hDom : ∀ᵐ y ∂ν, ‖g y‖ ≤ ‖f y‖) :
    ∃ f₀ : Lp ℂ 2 ν, (fun y => f₀ y) =ᵐ[ν] g ∧ ‖f₀‖ ≤ ‖f‖ := by
  have hLp : MemLp g 2 ν := (Lp.memLp f).mono hg.aestronglyMeasurable hDom
  refine ⟨hLp.toLp g,hLp.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_ae hg.aestronglyMeasurable hDom)

private theorem integrable_bounded_row {κ : Kernel ℝ ℝ} {J : Set ℝ}
    (hfinite : ∀ x ∈ J, IsFiniteMeasure (κ x)) {V : Type*}
    [NormedAddCommGroup V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {g : ℝ → V} (hg : Measurable g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    {x : ℝ} (hx : x ∈ J) : Integrable g (κ x) := by
  let _ := hfinite x hx
  exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

-- The monotone norm truncation argument is the generic version of the
-- integrability step in LifetimeKernelEvaluationBounds.
private theorem integrable_of_truncated_norm_bounds {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : StronglyMeasurable f) {D : ℝ}
    (hD : ∀ n : ℕ, Integrable (fun y => min ‖f y‖ n) μ ∧
      (∫ y, min ‖f y‖ n ∂μ) ≤ D) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hEq (y : ℝ) : ENNReal.ofReal ‖f y‖ = ⨆ n : ℕ, ENNReal.ofReal (min ‖f y‖ n) := by
    apply le_antisymm ?_ (iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    obtain ⟨n,hn⟩ := exists_nat_ge ‖f y‖
    exact (le_iSup (fun n : ℕ => ENNReal.ofReal (min ‖f y‖ n)) n).trans_eq'
      (by rw [min_eq_left hn])
  simp_rw [hEq]
  rw [lintegral_iSup (f := fun (n : ℕ) y => ENNReal.ofReal (min ‖f y‖ (n : ℝ)))
    (fun _ => ENNReal.measurable_ofReal.comp (hf.norm.measurable.min measurable_const))]
  · refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := D))
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hD n).1]
    · exact ENNReal.ofReal_le_ofReal (hD n).2
    · exact ae_of_all _ fun _ => le_min (norm_nonneg _) (Nat.cast_nonneg _)
  · intro n m hnm y
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm))

variable {ν : Measure ℝ} {κ : Kernel ℝ ℝ} {I J : Set ℝ} {c M : ℝ}
  (E : ScalarInteriorExhaustion I c) (hν : ν Iᶜ = 0)
  (hfinite : ∀ x ∈ J, IsFiniteMeasure (κ x))
  (hAC : ∀ x ∈ J, κ x ≪ ν) (hM : 0 ≤ M)
  (H : CompactNonnegativeL2Bounds ν κ I J M)

include E hν hfinite hAC hM H

/-- Compact exhaustion removes the support restriction on bounded positive tests. -/
theorem restrictedKernel_nonnegative_bounded_bounds (f : Lp ℂ 2 ν) (g : ℝ → ℝ)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y) (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun y => f y) =ᵐ[ν] fun y => (g y : ℂ)) :
    (∀ x ∈ J, |∫ y, g y ∂κ x| ≤ M * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        |(∫ y, g y ∂κ z) - ∫ y, g y ∂κ x| ≤ M * ‖f‖ * ‖z-x‖ := by
  let K (n : ℕ) := Icc (E.lower n) (E.upper n)
  let gₙ (n : ℕ) := (K n).indicator g
  have hgₙ (n : ℕ) : Measurable (gₙ n) := hg.indicator measurableSet_Icc
  have hDom (n : ℕ) (y : ℝ) : ‖gₙ n y‖ ≤ ‖g y‖ := norm_indicator_le_norm_self _ _
  have hLp (n : ℕ) : ∃ fₙ : Lp ℂ 2 ν,
      ((fun y => fₙ y) =ᵐ[ν] fun y => (gₙ n y : ℂ)) ∧ ‖fₙ‖ ≤ ‖f‖ := by
    apply exists_Lp_representative_norm_le f (Complex.continuous_ofReal.measurable.comp (hgₙ n))
    filter_upwards [hfg] with y hy
    dsimp only [Function.comp_def]
    rw [hy,Complex.norm_real,Complex.norm_real]
    exact hDom n y
  choose fₙ hRep hNorm using hLp
  have hBounds (n : ℕ) := H.test (K n) isCompact_Icc (E.inside n)
    (fₙ n) (gₙ n) (hgₙ n) (fun y => by
      dsimp [gₙ]; by_cases hy : y ∈ K n <;> simp [hy,hg₀]) C
    (fun y => (hDom n y).trans (hG y)) (fun y hy => indicator_of_notMem hy g) (hRep n)
  have hPoint {x : ℝ} (hx : x ∈ J) :
      Tendsto (fun n => ∫ y, gₙ n y ∂κ x) atTop (𝓝 (∫ y, g y ∂κ x)) := by
    let _ := hfinite x hx
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => C)
    · exact fun n => (hgₙ n).aestronglyMeasurable
    · exact integrable_const C
    · exact fun n => ae_of_all _ fun y => (hDom n y).trans (hG y)
    · filter_upwards [ae_iff.mpr ((hAC x hx) hν)] with y hy
      obtain ⟨n,hn⟩ := E.covers y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      have hyK : y ∈ K m := ⟨(E.lower_antitone hm).trans hn.1.le,
        hn.2.le.trans (E.upper_monotone hm)⟩
      exact (indicator_of_mem hyK g).symm
  refine ⟨fun x hx => ?_,fun x hx z hz => ?_⟩
  · apply le_of_tendsto (hPoint hx).abs
    exact Eventually.of_forall fun n => ((hBounds n).1 x hx).trans
      (mul_le_mul_of_nonneg_left (hNorm n) hM)
  · apply le_of_tendsto ((hPoint hz).sub (hPoint hx)).abs
    exact Eventually.of_forall fun n => ((hBounds n).2 x hx z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNorm n) hM) (norm_nonneg _))

/-- Signed bounded tests cost at most two positive-test bounds. -/
theorem restrictedKernel_real_bounded_bounds (f : Lp ℂ 2 ν) (g : ℝ → ℝ)
    (hg : Measurable g) (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun y => f y) =ᵐ[ν] fun y => (g y : ℂ)) :
    (∀ x ∈ J, |∫ y, g y ∂κ x| ≤ (2*M) * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        |(∫ y, g y ∂κ z) - ∫ y, g y ∂κ x| ≤ (2*M) * ‖f‖ * ‖z-x‖ := by
  let gPos := fun y => max (g y) 0
  let gNeg := fun y => max (-g y) 0
  have hp : Measurable gPos := hg.max measurable_const
  have hn : Measurable gNeg := hg.neg.max measurable_const
  have hpart (r : ℝ) : |max r 0| ≤ |r| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hpd (y : ℝ) : ‖gPos y‖ ≤ ‖g y‖ := hpart (g y)
  have hnd (y : ℝ) : ‖gNeg y‖ ≤ ‖g y‖ := by
    simpa only [gNeg,Real.norm_eq_abs,abs_neg] using hpart (-g y)
  have hBounds (q : ℝ → ℝ) (hq : Measurable q) (hq₀ : ∀ y, 0 ≤ q y)
      (hqd : ∀ y, ‖q y‖ ≤ ‖g y‖) :
      (∀ x ∈ J, |∫ y, q y ∂κ x| ≤ M * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        |(∫ y, q y ∂κ z) - ∫ y, q y ∂κ x| ≤ M * ‖f‖ * ‖z-x‖ := by
    obtain ⟨f₀,hRep,hNorm⟩ := exists_Lp_representative_norm_le f
      (Complex.continuous_ofReal.measurable.comp hq) (by
        filter_upwards [hfg] with y hy
        dsimp only [Function.comp_def]
        rw [hy,Complex.norm_real,Complex.norm_real]
        exact hqd y)
    have hb := restrictedKernel_nonnegative_bounded_bounds E hν hfinite hAC hM H
      f₀ q hq hq₀ C (fun y => (hqd y).trans (hG y)) hRep
    exact ⟨fun x hx => (hb.1 x hx).trans (mul_le_mul_of_nonneg_left hNorm hM),
      fun x hx z hz => (hb.2 x hx z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hM) (norm_nonneg _))⟩
  have hpb := hBounds gPos hp (fun _ => le_max_right _ _) hpd
  have hnb := hBounds gNeg hn (fun _ => le_max_right _ _) hnd
  have hEq (x : ℝ) (hx : x ∈ J) : (∫ y, g y ∂κ x) =
      (∫ y, gPos y ∂κ x) - ∫ y, gNeg y ∂κ x := by
    rw [← integral_sub (integrable_bounded_row hfinite hp (fun y => (hpd y).trans (hG y)) hx)
      (integrable_bounded_row hfinite hn (fun y => (hnd y).trans (hG y)) hx)]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    dsimp [gPos,gNeg]
    rcases le_total 0 (g y) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
  refine ⟨fun x hx => ?_,fun x hx z hz => ?_⟩
  · rw [hEq x hx]
    calc
      _ ≤ |∫ y, gPos y ∂κ x| + |∫ y, gNeg y ∂κ x| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (∫ y, gPos y ∂κ x) (-(∫ y, gNeg y ∂κ x))
      _ ≤ M*‖f‖+M*‖f‖ := add_le_add (hpb.1 x hx) (hnb.1 x hx)
      _ = _ := by ring
  · rw [hEq z hz,hEq x hx]
    have he : (∫ y, gPos y ∂κ z)-(∫ y, gNeg y ∂κ z)-
        ((∫ y, gPos y ∂κ x)-(∫ y, gNeg y ∂κ x)) =
        ((∫ y, gPos y ∂κ z)-(∫ y, gPos y ∂κ x))-
          ((∫ y, gNeg y ∂κ z)-(∫ y, gNeg y ∂κ x)) := by ring
    rw [he]
    calc
      _ ≤ |(∫ y, gPos y ∂κ z)-(∫ y, gPos y ∂κ x)|+
          |(∫ y, gNeg y ∂κ z)-(∫ y, gNeg y ∂κ x)| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          ((∫ y, gPos y ∂κ z)-(∫ y, gPos y ∂κ x)) (-((∫ y, gNeg y ∂κ z)-(∫ y, gNeg y ∂κ x)))
      _ ≤ M*‖f‖*‖z-x‖+M*‖f‖*‖z-x‖ := add_le_add (hpb.2 x hx z hz) (hnb.2 x hx z hz)
      _ = _ := by ring

/-- Complex bounded tests follow from their two signed real components. -/
theorem restrictedKernel_complex_bounded_bounds (f : Lp ℂ 2 ν) (g : ℝ → ℂ)
    (hg : Measurable g) (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun y => f y) =ᵐ[ν] g) :
    (∀ x ∈ J, ‖∫ y, g y ∂κ x‖ ≤ (4*M) * ‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        ‖(∫ y, g y ∂κ z) - ∫ y, g y ∂κ x‖ ≤ (4*M) * ‖f‖ * ‖z-x‖ := by
  let A (x : ℝ) := ∫ y, g y ∂κ x
  have hI (x : ℝ) (hx : x ∈ J) : Integrable g (κ x) := integrable_bounded_row hfinite hg hG hx
  have hReal (T : ℂ →L[ℝ] ℝ) (hT : ∀ z, ‖T z‖ ≤ ‖z‖) :
      (∀ x ∈ J, ‖T (A x)‖ ≤ (2*M)*‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J, ‖T (A z)-T (A x)‖ ≤ (2*M)*‖f‖*‖z-x‖ := by
    let U := Complex.ofRealCLM.comp T
    let f₀ := U.compLp f
    let g₀ := T ∘ g
    have hU : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one fun z => by
      simpa only [U,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,one_mul] using hT z
    have hf₀ : ‖f₀‖ ≤ ‖f‖ := (U.norm_compLp_le f).trans
      (by simpa using mul_le_mul_of_nonneg_right hU (norm_nonneg f))
    have hRep : (fun y => f₀ y) =ᵐ[ν] fun y => (g₀ y : ℂ) :=
      (U.coeFn_compLp' f).trans (hfg.mono fun y hy => congrArg U hy)
    have hG₀ (y : ℝ) : ‖g₀ y‖ ≤ C := (hT (g y)).trans (hG y)
    have hEq (x : ℝ) (hx : x ∈ J) : T (A x) = ∫ y, g₀ y ∂κ x :=
      (T.integral_comp_comm (hI x hx)).symm
    have hAll := restrictedKernel_real_bounded_bounds E hν hfinite hAC hM H
      f₀ g₀ (T.continuous.measurable.comp hg) C hG₀ hRep
    refine ⟨fun x hx => ?_,fun x hx z hz => ?_⟩
    · rw [hEq x hx,Real.norm_eq_abs]
      exact (hAll.1 x hx).trans (mul_le_mul_of_nonneg_left hf₀ (by positivity))
    · rw [hEq x hx,hEq z hz,Real.norm_eq_abs]
      exact (hAll.2 x hx z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf₀ (by positivity)) (norm_nonneg _))
  have hRe := hReal Complex.reCLM Complex.abs_re_le_norm
  have hIm := hReal Complex.imCLM Complex.abs_im_le_norm
  refine ⟨fun x hx => ?_,fun x hx z hz => ?_⟩
  · calc
      ‖A x‖ ≤ ‖(A x).re‖+‖(A x).im‖ := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (2*M)*‖f‖+(2*M)*‖f‖ := add_le_add (hRe.1 x hx) (hIm.1 x hx)
      _ = _ := by ring
  · calc
      ‖A z-A x‖ ≤ ‖(A z).re-(A x).re‖+‖(A z).im-(A x).im‖ := by
        simpa only [Complex.sub_re,Complex.sub_im,Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (A z-A x)
      _ ≤ (2*M)*‖f‖*‖z-x‖+(2*M)*‖f‖*‖z-x‖ := add_le_add (hRe.2 x hx z hz) (hIm.2 x hx z hz)
      _ = _ := by ring

/-- Every actual row integral of an L² representative is integrable. -/
theorem restrictedKernel_L2_integrable (x : ℝ) (hx : x ∈ J) (f : Lp ℂ 2 ν) :
    Integrable f (κ x) := by
  apply integrable_of_truncated_norm_bounds (Lp.stronglyMeasurable f) (D := M*‖f‖)
  intro n
  let g (y : ℝ) := min ‖f y‖ (n : ℝ)
  have hg : Measurable g := (Lp.stronglyMeasurable f).measurable.norm.min measurable_const
  have hg₀ (y : ℝ) : 0 ≤ g y := le_min (norm_nonneg _) (Nat.cast_nonneg _)
  have hG (y : ℝ) : ‖g y‖ ≤ (n : ℝ) := by
    rw [Real.norm_of_nonneg (hg₀ y)]
    exact min_le_right _ _
  obtain ⟨f₀,hRep,hNorm⟩ := exists_Lp_representative_norm_le f
    (Complex.continuous_ofReal.measurable.comp hg) (ae_of_all _ fun y => by
      dsimp only [Function.comp_def]
      rw [Complex.norm_real,Real.norm_of_nonneg (hg₀ y)]
      exact min_le_left _ _)
  have hb := (restrictedKernel_nonnegative_bounded_bounds E hν hfinite hAC hM H
    f₀ g hg hg₀ n hG hRep).1 x hx
  refine ⟨integrable_bounded_row hfinite hg hG hx,?_⟩
  have hNonneg : 0 ≤ ∫ y, g y ∂κ x := integral_nonneg hg₀
  rw [abs_of_nonneg hNonneg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hNorm hM)

theorem restrictedKernel_L2_integrable_of_ae_eq (x : ℝ) (hx : x ∈ J)
    (f : Lp ℂ 2 ν) (g : ℝ → ℂ) (hfg : (fun y => f y) =ᵐ[ν] g) :
    Integrable g (κ x) :=
  (restrictedKernel_L2_integrable E hν hfinite hAC hM H x hx f).congr
    (hfg.filter_mono (hAC x hx).ae_le)

/-- The compact-test estimates extend to every complex L² vector, with a
fixed factor four and actual integrable row integrals. -/
theorem restrictedKernel_L2_bounds (f : Lp ℂ 2 ν) :
    (∀ x ∈ J, Integrable f (κ x) ∧ ‖∫ y, f y ∂κ x‖ ≤ (4*M)*‖f‖) ∧
      ∀ x ∈ J, ∀ z ∈ J,
        ‖(∫ y, f y ∂κ z) - ∫ y, f y ∂κ x‖ ≤ (4*M)*‖f‖*‖z-x‖ := by
  let g (n : ℕ) := ({y : ℝ | ‖f y‖ ≤ n}).indicator (fun y => f y)
  have hSet (n : ℕ) : MeasurableSet {y : ℝ | ‖f y‖ ≤ n} :=
    measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const
  have hg (n : ℕ) : Measurable (g n) := (Lp.stronglyMeasurable f).measurable.indicator (hSet n)
  have hDom (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ ‖f y‖ := norm_indicator_le_norm_self _ _
  have hG (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ (n : ℝ) := by
    by_cases hy : y ∈ {y : ℝ | ‖f y‖ ≤ n}
    · simpa only [g,indicator_of_mem hy] using (show ‖f y‖ ≤ n from hy)
    · simp only [g,indicator_of_notMem hy,norm_zero,Nat.cast_nonneg]
  have hLp (n : ℕ) : ∃ fₙ : Lp ℂ 2 ν, ((fun y => fₙ y) =ᵐ[ν] g n) ∧ ‖fₙ‖ ≤ ‖f‖ :=
    exists_Lp_representative_norm_le f (hg n) (ae_of_all _ (hDom n))
  choose fₙ hRep hNorm using hLp
  have hBounds (n : ℕ) := restrictedKernel_complex_bounded_bounds E hν hfinite hAC hM H
    (fₙ n) (g n) (hg n) n (hG n) (hRep n)
  have hInt (x : ℝ) (hx : x ∈ J) : Integrable f (κ x) :=
    restrictedKernel_L2_integrable E hν hfinite hAC hM H x hx f
  have hP (x : ℝ) (hx : x ∈ J) :
      Tendsto (fun n => ∫ y, g n y ∂κ x) atTop (𝓝 (∫ y, f y ∂κ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
    · exact fun n => (hg n).aestronglyMeasurable
    · exact (hInt x hx).norm
    · exact fun n => ae_of_all _ (hDom n)
    · apply ae_of_all
      intro y
      obtain ⟨n,hn⟩ := exists_nat_ge ‖f y‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (indicator_of_mem (show y ∈ {y : ℝ | ‖f y‖ ≤ m} from
        hn.trans (Nat.cast_le.mpr hm)) _).symm
  refine ⟨fun x hx => ⟨hInt x hx,?_⟩,fun x hx z hz => ?_⟩
  · apply le_of_tendsto (hP x hx).norm
    exact Eventually.of_forall fun n => ((hBounds n).1 x hx).trans
      (mul_le_mul_of_nonneg_left (hNorm n) (by positivity))
  · apply le_of_tendsto ((hP z hz).sub (hP x hx)).norm
    exact Eventually.of_forall fun n => ((hBounds n).2 x hx z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hNorm n) (by positivity)) (norm_nonneg _))

/-- The actual kernel integral, extended to all speed-L² classes on the
selected start set. -/
def restrictedKernelL2Evaluation (x : J) : Lp ℂ 2 ν →L[ℂ] ℂ := by
  have hi (f : Lp ℂ 2 ν) : Integrable f (κ x.val) :=
    restrictedKernel_L2_integrable E hν hfinite hAC hM H x.val x.property f
  let A : Lp ℂ 2 ν →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, f y ∂κ x.val
      map_add' := fun f g => by
        rw [← integral_add (hi f) (hi g)]
        apply integral_congr_ae
        exact (Lp.coeFn_add f g).filter_mono (hAC x.val x.property).ae_le
      map_smul' := fun z f => by
        rw [RingHom.id_apply,← integral_smul]
        apply integral_congr_ae
        exact (Lp.coeFn_smul z f).filter_mono (hAC x.val x.property).ae_le }
  exact A.mkContinuous (4*M) fun f =>
    ((restrictedKernel_L2_bounds E hν hfinite hAC hM H f).1 x.val x.property).2

theorem restrictedKernelL2Evaluation_apply (x : J) (f : Lp ℂ 2 ν) :
    restrictedKernelL2Evaluation E hν hfinite hAC hM H x f = ∫ y, f y ∂κ x.val := rfl

theorem restrictedKernelL2Evaluation_apply_of_ae_eq (x : J) (f : Lp ℂ 2 ν) (g : ℝ → ℂ)
    (hfg : (fun y => f y) =ᵐ[ν] g) :
    restrictedKernelL2Evaluation E hν hfinite hAC hM H x f = ∫ y, g y ∂κ x.val :=
  integral_congr_ae (hfg.filter_mono (hAC x.val x.property).ae_le)

theorem restrictedKernelL2Evaluation_norm_le (x : J) :
    ‖restrictedKernelL2Evaluation E hν hfinite hAC hM H x‖ ≤ 4*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact ((restrictedKernel_L2_bounds E hν hfinite hAC hM H f).1 x.val x.property).2

theorem restrictedKernelL2Evaluation_sub_norm_le (x z : J) :
    ‖restrictedKernelL2Evaluation E hν hfinite hAC hM H z -
      restrictedKernelL2Evaluation E hν hfinite hAC hM H x‖ ≤ (4*M)*‖z.val-x.val‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg _))
  intro f
  rw [mul_right_comm]
  exact (restrictedKernel_L2_bounds E hν hfinite hAC hM H f).2 x.val x.property z.val z.property

theorem restrictedKernelL2Evaluation_lipschitz :
    LipschitzWith ⟨4*M,by positivity⟩ (restrictedKernelL2Evaluation E hν hfinite hAC hM H) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x z
  rw [dist_eq_norm]
  change ‖restrictedKernelL2Evaluation E hν hfinite hAC hM H x -
    restrictedKernelL2Evaluation E hν hfinite hAC hM H z‖ ≤ (4*M)*dist x z
  simpa only [Subtype.dist_eq,Real.dist_eq,Real.norm_eq_abs] using
    restrictedKernelL2Evaluation_sub_norm_le E hν hfinite hAC hM H z x

theorem restrictedKernelL2Evaluation_continuous :
    Continuous (restrictedKernelL2Evaluation E hν hfinite hAC hM H) :=
  (restrictedKernelL2Evaluation_lipschitz E hν hfinite hAC hM H).continuous

end InterlacingDiffusions.Stochastic.ScalarStartLaw
