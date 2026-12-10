module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ComplexKernelGraphBounds
import Mathlib.Tactic

/-! Evaluation of the actual killed scalar row extends to every speed-L²
class, with integrable fibres at every interior start. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem integrable_of_truncated_norm_integral_le
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {f : X → V} (hf : StronglyMeasurable f) {D : ℝ}
    (hD : ∀ n : ℕ, Integrable (fun y => min ‖f y‖ n) μ ∧
      (∫ y, min ‖f y‖ n ∂μ) ≤ D) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hEq (y : X) : ENNReal.ofReal ‖f y‖ = ⨆ n : ℕ, ENNReal.ofReal (min ‖f y‖ n) := by
    apply le_antisymm ?_ (iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    obtain ⟨n,hn⟩ := exists_nat_ge ‖f y‖
    exact (le_iSup (fun n : ℕ => ENNReal.ofReal (min ‖f y‖ n)) n).trans_eq' (by rw [min_eq_left hn])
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

theorem exists_Icc_in_open_with_inner_points {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ l p q r : ℝ, l < p ∧ p < q ∧ q < r ∧ Icc l r ⊆ I ∧ x ∈ Ioo l r := by
  obtain ⟨l₀,r₀,hx₀,hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hx)
  obtain ⟨l,hl₀,hlx⟩ := exists_between hx₀.1
  obtain ⟨r,hxr,hr₀⟩ := exists_between hx₀.2
  obtain ⟨p,hlp,hpx⟩ := exists_between hlx
  exact ⟨l,p,x,r,hlp,hpx,hxr,fun _ hy => hSub ⟨hl₀.trans_le hy.1,hy.2.trans_lt hr₀⟩,⟨hlx,hxr⟩⟩

include hNull hc hk in
theorem actual_scalar_L2_local_evaluation_bounds
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I)
    :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ t : ℝ≥0, 0 < t → ∀ f : Lp ℂ 2 ν,
      let M := C+D/(t : ℝ)
      let A (x : ℝ) := ∫ y, f y ∂F.realTimeKernel R t x
      (∀ x ∈ Icc l r, Integrable f (F.realTimeKernel R t x) ∧ ‖A x‖ ≤ M*‖f‖) ∧
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖A y-A x‖ ≤ M*‖f‖*‖y-x‖ := by
  let ν := scalarSpeedMeasure a b I c k
  obtain ⟨C,D,hC,hD,hBounds⟩ := actual_scalar_complex_fixed_test_local_bounds F R hNull hc hk hlp hpq hqr hJ
  refine ⟨C,D,hC,hD,fun t ht f => ?_⟩
  let M := C+D/(t : ℝ)
  have hM : 0 ≤ M := add_nonneg hC (div_nonneg hD t.coe_nonneg)
  have hAll := hBounds t ht
  have hfm := (Lp.stronglyMeasurable f).measurable
  have hInt (x : ℝ) (hx : x ∈ Icc l r) : Integrable f (F.realTimeKernel R t x) := by
    apply integrable_of_truncated_norm_integral_le (Lp.stronglyMeasurable f) (D := M*‖f‖)
    intro n
    let g (y : ℝ) : ℝ := min ‖f y‖ n
    have hg : Measurable g := hfm.norm.min measurable_const
    have hg₀ (y : ℝ) : 0 ≤ g y := le_min (norm_nonneg _) (Nat.cast_nonneg _)
    have hG (y : ℝ) : ‖g y‖ ≤ (n : ℝ) := by
      rw [Real.norm_of_nonneg (hg₀ y)]
      exact min_le_right _ _
    have hDom : ∀ y, ‖(g y : ℂ)‖ ≤ ‖f y‖ := fun y => by
      rw [Complex.norm_real,Real.norm_of_nonneg (hg₀ y)]
      exact min_le_left _ _
    let G := fun y => (g y : ℂ)
    have hGm : Measurable G := Complex.continuous_ofReal.measurable.comp hg
    have hLp : MemLp G 2 ν :=
      (Lp.memLp f).mono hGm.aestronglyMeasurable (ae_of_all _ hDom)
    let f₀ := hLp.toLp G
    have hf₀ : ‖f₀‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_ae hGm.aestronglyMeasurable (ae_of_all _ hDom))
    have hGB (y : ℝ) : ‖G y‖ ≤ n := (Complex.norm_real (g y)).le.trans (hG y)
    have hB := (hAll f₀ G hGm n hGB hLp.coeFn_toLp).1 x hx
    refine ⟨integrable_realTimeKernel_of_bounded F R hg hG t x,?_⟩
    have hNonneg : 0 ≤ ∫ y, g y ∂F.realTimeKernel R t x := integral_nonneg hg₀
    change (∫ y, g y ∂F.realTimeKernel R t x) ≤ _
    rw [show (∫ y, g y ∂F.realTimeKernel R t x) = ‖∫ y, G y ∂F.realTimeKernel R t x‖ by
      rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg hNonneg]]
    exact hB.trans (mul_le_mul_of_nonneg_left hf₀ hM)
  let g (n : ℕ) := ({y : ℝ | ‖f y‖ ≤ n}).indicator (fun y => f y)
  have hSet (n : ℕ) : MeasurableSet {y : ℝ | ‖f y‖ ≤ n} :=
    measurableSet_le hfm.norm measurable_const
  have hg (n : ℕ) : Measurable (g n) := hfm.indicator (hSet n)
  have hDom (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ ‖f y‖ := by
    by_cases hy : y ∈ {y : ℝ | ‖f y‖ ≤ n}
    · simp only [g,indicator_of_mem hy,le_rfl]
    · simp only [g,indicator_of_notMem hy,norm_zero,norm_nonneg]
  have hG (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ n := by
    by_cases hy : y ∈ {y : ℝ | ‖f y‖ ≤ n}
    · simpa only [g,indicator_of_mem hy] using (show ‖f y‖ ≤ n from hy)
    · simp only [g,indicator_of_notMem hy,norm_zero,Nat.cast_nonneg]
  have hLp (n : ℕ) : MemLp (g n) 2 ν :=
    (Lp.memLp f).mono (hg n).aestronglyMeasurable (ae_of_all _ (hDom n))
  let f₀ (n : ℕ) := (hLp n).toLp (g n)
  have hf₀ (n : ℕ) : ‖f₀ n‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_ae (hg n).aestronglyMeasurable (ae_of_all _ (hDom n)))
  have hP (x : ℝ) (hx : x ∈ Icc l r) :
      Tendsto (fun n => ∫ y, g n y ∂F.realTimeKernel R t x) atTop
        (𝓝 (∫ y, f y ∂F.realTimeKernel R t x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    · exact Eventually.of_forall fun n => (hg n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ (hDom n)
    · exact (hInt x hx).norm
    · apply ae_of_all
      intro y
      obtain ⟨n,hn⟩ := exists_nat_ge ‖f y‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (indicator_of_mem (show y ∈ {y : ℝ | ‖f y‖ ≤ m} from hn.trans (Nat.cast_le.mpr hm)) _).symm
  refine ⟨fun x hx => ⟨hInt x hx,?_⟩,fun x hx y hy => ?_⟩
  · apply le_of_tendsto (hP x hx).norm
    exact Eventually.of_forall fun n => ((hAll (f₀ n) (g n) (hg n) n (hG n)
      (hLp n).coeFn_toLp).1 x hx).trans (mul_le_mul_of_nonneg_left (hf₀ n) hM)
  · apply le_of_tendsto ((hP y hy).sub (hP x hx)).norm
    exact Eventually.of_forall fun n => ((hAll (f₀ n) (g n) (hg n) n (hG n)
      (hLp n).coeFn_toLp).2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf₀ n) hM) (norm_nonneg _))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
