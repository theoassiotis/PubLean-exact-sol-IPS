module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgePolynomialAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity

/-! Joint positive-time continuity for the actual action on a family of
polynomial terminal tests whose possible moving jump is at the threshold. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

include hNull hc hk in
private theorem continuousOn_edgeScalarAction_param_clip
    (g : ℝ → ℝ → ℝ) (hg : ∀ y, Measurable (g y))
    (hCont : ∀ y z, z ≠ y → ContinuousAt (fun u => g u z) y) (n : ℕ) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
      F.edgeScalarAction R (edgePayoffClip n (g p.2)) p.1.1 p.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ) := by
  let D := (Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set ℝ)
  let Y (p : D) := p.val.2
  let Z (p : D) : I × ℝ≥0 := (⟨p.val.1.2,p.prop.1.2⟩,p.val.1.1.toNNReal)
  let V (p : D) := edgePayoffClip n (g (Y p))
  let C : ℝ := (n : ℝ)+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hY : Continuous Y := continuous_snd.comp continuous_subtype_val
  have hZ : Continuous Z := by
    apply Continuous.prodMk
    · exact (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        (fun p => p.prop.1.2)
    · exact continuous_real_toNNReal.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hL (p : D) : F.realTimeKernel R p.val.1.1.toNNReal p.val.1.2 = F.kernel R (Z p) :=
    F.realStartKernel_apply_of_mem R (p.val.1.2,p.val.1.1.toNNReal) p.prop.1.2
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun q : D => ∫ z, V q z ∂F.realTimeKernel R q.val.1.1.toNNReal q.val.1.2)
    (𝓝 p) (𝓝 (∫ z, V p z ∂F.realTimeKernel R p.val.1.1.toNNReal p.val.1.2))
  simp only [hL]
  let μ := F.kernel R (Z p)
  have hMass : IsFiniteMeasure μ := ⟨(F.kernel_mass_le_one R (Z p)).trans_lt ENNReal.one_lt_top⟩
  have ht : 0 < (Z p).2 := Real.toNNReal_pos.mpr p.prop.1.1
  have hNullPoint : μ {Y p} = 0 := by
    have hp := ((actualLifetimeRegularDensity_properties F R hNull hc hk ht).1 (Z p).1).2
    rw [show μ = _ from hp]
    exact (withDensity_absolutelyContinuous volume _) (measure_singleton (Y p))
  have hfrozen : Tendsto (fun q : D => ∫ z, V q z ∂μ) (𝓝 p) (𝓝 (∫ z, V p z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun q => (measurable_edgePayoffClip n (hg (Y q))).aestronglyMeasurable
    · exact Eventually.of_forall fun q => ae_of_all _ (norm_edgePayoffClip_le n (g (Y q)))
    · exact integrable_const C
    · have hae : ∀ᵐ z ∂μ, z ∉ ({Y p} : Set ℝ) := ae_iff.mpr (by
        simpa only [not_not,Set.ofPred_mem_eq] using hNullPoint)
      filter_upwards [hae] with z hz
      have hv := (hCont (Y p) z (fun h => hz (mem_singleton_iff.mpr h))).comp hY.continuousAt
      exact (continuousAt_const.max (continuousAt_const.min hv))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hTV := (hZ.continuousAt (x := p)).tendsto.eventually
    (F.kernel_uniform_test_continuity_startTime R hNull (Z p).1 ht (ε/2/C)
      (div_pos (half_pos hε) hC))
  filter_upwards [hTV, Metric.tendsto_nhds.mp hfrozen (ε/2) (half_pos hε)] with q hq hFrozen
  have hqB (z : ℝ) : ‖V q z/C‖ ≤ 1 := by
    rw [norm_div,Real.norm_of_nonneg hC.le,div_le_one hC]
    exact norm_edgePayoffClip_le n (g (Y q)) z
  have he := hq (fun z => V q z/C) ((measurable_edgePayoffClip n (hg (Y q))).div_const _) hqB
  simp only [integral_div,← sub_div,norm_div,Real.norm_of_nonneg hC.le] at he
  have hErr := (div_lt_div_iff_of_pos_right hC).mp he
  have hTriangle := dist_triangle (∫ z, V q z ∂F.kernel R (Z q)) (∫ z, V q z ∂μ) (∫ z, V p z ∂μ)
  rw [dist_eq_norm] at hTriangle
  have hε' := add_lt_add (by simpa only [dist_eq_norm, μ] using hErr) hFrozen
  exact hTriangle.trans_lt (hε'.trans_eq (by ring))

include hNull hc hk in
/-- Uniform clipping, total variation continuity, and the absence of atoms
give joint continuity in time, interior start, and real threshold. -/
theorem continuousOn_edgeScalarAction_param
    {A B₀ : ℝ} (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (ha : ∀ z ∈ I, a z ≤ A*(1+z^2)) (hb : ∀ z ∈ I, |b z| ≤ B₀*(1+|z|))
    (g : ℝ → ℝ → ℝ) (hg : ∀ y, Measurable (g y))
    (hCont : ∀ y z, z ≠ y → ContinuousAt (fun u => g u z) y) (d : ℕ)
    (hG : ∀ M ≥ 0, ∃ C ≥ 0, ∀ y, |y| ≤ M → ∀ z, ‖g y z‖ ≤ C * edgeEvenMomentTest d z) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F.edgeScalarAction R (g p.2) p.1.1 p.1.2)
      ((Ioi (0 : ℝ) ×ˢ I) ×ˢ univ) := by
  let D := (Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set ℝ)
  let U (n : ℕ) (p : (ℝ × ℝ) × ℝ) :=
    F.edgeScalarAction R (edgePayoffClip n (g p.2)) p.1.1 p.1.2
  let u (p : (ℝ × ℝ) × ℝ) := F.edgeScalarAction R (g p.2) p.1.1 p.1.2
  have hD : IsOpen D := (isOpen_Ioi.prod R.isOpen).prod isOpen_univ
  apply (show TendstoLocallyUniformlyOn U u atTop D from ?_).continuousOn
    (Frequently.of_forall fun n => F.continuousOn_edgeScalarAction_param_clip R hNull hc hk g hg hCont n)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr
  intro K _ hK
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  obtain ⟨C,hC,hBound⟩ := hG M₀ hM₀
  let T := M₀.toNNReal
  let H := 2*C^2*(1+M₀^(2*((2*d+1)+1)))*Real.exp (edgeEvenMomentCoeff A B₀ (2*d+1)*T)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (H/ε)
  refine eventually_atTop.mpr ⟨N,fun n hn p hp => ?_⟩
  have hpB : ‖p‖ ≤ M₀ := (hM p hp).trans (le_max_left _ _)
  have hy : |p.2| ≤ M₀ := (norm_snd_le p).trans hpB
  have hx : |p.1.2| ≤ M₀ := (norm_snd_le p.1).trans ((norm_fst_le p).trans hpB)
  have ht : p.1.1.toNNReal ≤ T := Real.toNNReal_mono
    ((le_abs_self _).trans ((norm_fst_le p.1).trans ((norm_fst_le p).trans hpB)))
  rw [dist_eq_norm,norm_sub_rev]
  apply (F.norm_edgeScalarAction_clip_sub_le R hA hB₀ ha hb (hg p.2) d hC (hBound p.2 hy)
    hM₀ T ht hx n).trans_lt
  change H/((n:ℝ)+1) < ε
  rw [div_lt_iff₀ (by positivity)]
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith only [he,hn',hε,mul_nonneg hε.le (sub_nonneg.mpr hn')]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
