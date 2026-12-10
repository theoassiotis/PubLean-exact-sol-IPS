module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarLocalGraphEstimate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KernelL2Slope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NormalizedScalarGraph
import Mathlib.Tactic

/-! Local point and increment estimates for the unaveraged actual scalar
semigroup on bounded tests, with constants in the initial L² norm. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem real_memLp_and_norm_of_complex_rep {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (f : Lp ℂ 2 ν) (u : X → ℝ)
    (hRep : (fun x => f x) =ᵐ[ν] fun x => (u x : ℂ)) :
    MemLp u 2 ν ∧ (eLpNorm u 2 ν).toReal = ‖f‖ := by
  have hU : AEStronglyMeasurable u ν := by
    have hm := (Lp.aestronglyMeasurable f).congr hRep
    exact (Complex.continuous_re.comp_aestronglyMeasurable hm).congr
      (ae_of_all _ fun _ => Complex.ofReal_re _)
  have hEq : (fun x => ‖f x‖) =ᵐ[ν] fun x => ‖u x‖ :=
    hRep.mono fun x hx => by
      change f x = (u x : ℂ) at hx
      change ‖f x‖ = ‖u x‖
      rw [hx, Complex.norm_real]
  exact ⟨(Lp.memLp f).congr_norm hU hEq, by
    rw [← eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f) hU hEq, ← Lp.norm_def]⟩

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

include hNull hc hk in
theorem actual_timeAverage_generator_norm
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (g x : ℂ))
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    let ν := scalarSpeedMeasure a b I c k
    let S := fun r : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r.toNNReal
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let U (x : ℝ) := (∫ r in Ioc t (t+h), A r x) / h
    let Q := (h⁻¹ : ℂ) • (S (t+h) f - S t f)
    let L := scalarDiffusionGenerator a b U
    MemLp L 2 ν ∧ (eLpNorm L 2 ν).toReal = ‖Q‖ := by
  let ν := scalarSpeedMeasure a b I c k
  let S := fun r : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r.toNNReal
  let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  let U (x : ℝ) := (∫ r in Ioc t (t+h), A r x) / h
  let Q := (h⁻¹ : ℂ) • (S (t+h) f - S t f)
  let L := scalarDiffusionGenerator a b U
  apply real_memLp_and_norm_of_complex_rep Q L
  have hE := (normalized_actualTimeAverage_generator F R hNull hc hk g hg C hC hG ht hh).2
  have hRow := actual_scalar_timeSlope_coeFn_ae F R (fun N _ hN => hNull N hN)
    hc hk f g hg hfg t h
  filter_upwards [hRow, (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R) :
      ∀ᵐ x ∂scalarSpeedMeasure a b I c k, x ∈ I)] with x hx hI
  exact hx.trans (congrArg Complex.ofReal (hE hI)).symm

private theorem tendsto_nnreal_coe_zero_right :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using ((NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0))))
  · have hPos : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    exact hPos.mono (fun _ h => NNReal.coe_pos.mpr h)

include hNull hc in
private theorem actual_scalar_normalized_timeAverage_pointwise_unit
    (g : ℝ → ℝ) (hg : Measurable g) (hG : ∀ y, ‖g y‖ ≤ 1)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ I) :
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let U (h x : ℝ) := (∫ r in Ioc (t : ℝ) ((t : ℝ)+h), A r x) / h
    Tendsto (fun h : ℝ≥0 => U h x) (𝓝[>] (0 : ℝ≥0)) (𝓝 (A t x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := F.kernel_uniform_test_smoothed_tendsto R (fun N _ h => hNull N h)
    hc (⟨x,hx⟩ : I) ht ε hε
  filter_upwards [h] with h' hh'
  have hK (r : ℝ≥0) : F.realTimeKernel R r x = F.kernel R (⟨x,hx⟩,r) :=
    F.realStartKernel_apply_of_mem R (x,r) hx
  simpa only [dist_eq_norm, Real.toNNReal_coe, hK] using hh' g hg hG

include hNull hc in
theorem actual_scalar_normalized_timeAverage_pointwise
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ I) :
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let U (h x : ℝ) := (∫ r in Ioc (t : ℝ) ((t : ℝ)+h), A r x) / h
    Tendsto (fun h : ℝ≥0 => U h x) (𝓝[>] (0 : ℝ≥0)) (𝓝 (A t x)) := by
  let D := max C 1
  let g₀ := fun y => g y/D
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hG₀ (y : ℝ) : ‖g₀ y‖ ≤ 1 := by
    change ‖g y / D‖ ≤ 1
    rw [norm_div, Real.norm_of_nonneg hD.le]
    exact (div_le_one hD).mpr ((hG y).trans (le_max_left _ _))
  have h := (actual_scalar_normalized_timeAverage_pointwise_unit F R hNull hc g₀
    (hg.div_const D) hG₀ ht hx).const_mul D
  have hInt (r : ℝ) : (∫ y, g₀ y ∂F.realTimeKernel R r.toNNReal x) =
      (∫ y, g y ∂F.realTimeKernel R r.toNNReal x)/D := integral_div D g
  simp_rw [hInt, integral_div] at h
  have hMul (u w : ℝ) : D * (u / D / w) = u / w := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']
  have hMul' (u : ℝ) : D * (u / D) = u := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']
  simpa only [hMul,hMul'] using h

include hNull hc hk in
theorem actual_scalar_normalized_timeAverage_norms
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] fun x => (g x : ℂ))
    {t : ℝ≥0} (ht : 0 < t) :
    let ν := scalarSpeedMeasure a b I c k
    let S := fun r : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r.toNNReal
    let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    let U (h x : ℝ) := (∫ r in Ioc (t : ℝ) ((t : ℝ)+h), A r x) / h
    let L (h : ℝ) := scalarDiffusionGenerator a b (U h)
    (∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), MemLp (U h) 2 ν ∧ MemLp (L h) 2 ν) ∧
    Tendsto (fun h : ℝ≥0 => (eLpNorm (U h) 2 ν).toReal) (𝓝[>] (0 : ℝ≥0)) (𝓝 ‖S t f‖) ∧
    Tendsto (fun h : ℝ≥0 => (eLpNorm (L h) 2 ν).toReal) (𝓝[>] (0 : ℝ≥0)) (𝓝 ‖(deriv S t) f‖) := by
  let ν := scalarSpeedMeasure a b I c k
  let S := fun r : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r.toNNReal
  let A (r x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  let U (h x : ℝ) := (∫ r in Ioc (t : ℝ) ((t : ℝ)+h), A r x) / h
  let L (h : ℝ) := scalarDiffusionGenerator a b (U h)
  let Q (h : ℝ) := (h⁻¹ : ℂ) • (S ((t : ℝ)+h) f - S t f)
  let G := 𝓝[>] (0 : ℝ≥0)
  have hPos : ∀ᶠ h : ℝ≥0 in G, 0 < h := self_mem_nhdsWithin
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hV : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ≥0 in G,
      MemLp (U h - A t) 2 ν ∧ (eLpNorm (U h - A t) 2 ν).toReal < ε := by
    intro ε hε
    obtain ⟨δ,hδ,hApprox⟩ := actual_scalar_timeAverage_tendsto_L2 F R (fun N _ hN => hNull N hN)
      hc hk f g hg C hC hG hfg (t : ℝ) ε hε
    have hNear : ∀ᶠ h : ℝ≥0 in G, (h : ℝ) < δ :=
      tendsto_nnreal_coe_zero_right.eventually
        (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
    filter_upwards [hPos,hNear] with h hh hhδ
    exact hApprox h (NNReal.coe_pos.mpr hh) hhδ
  have hA : MemLp (A t) 2 ν ∧ (eLpNorm (A t) 2 ν).toReal = ‖S t f‖ := by
    apply real_memLp_and_norm_of_complex_rep
    simpa only [S,A,Real.toNNReal_coe] using
      actualLifetimeL2Operator_real_test_ae F R (fun N _ hN => hNull N hN) hc hk f g hg hfg t
  have hU_mem (h : ℝ) (hV : MemLp (U h - A t) 2 ν) : MemLp (U h) 2 ν := by
    simpa using hV.add hA.1
  have hL : ∀ᶠ h : ℝ≥0 in G, MemLp (L h) 2 ν ∧ (eLpNorm (L h) 2 ν).toReal = ‖Q h‖ := by
    filter_upwards [hPos] with h hh
    exact actual_timeAverage_generator_norm F R hNull hc hk f g hg C hC hG hfg htR (NNReal.coe_pos.mpr hh)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hV 1 zero_lt_one,hL] with h hv hl
    exact ⟨hU_mem _ hv.1,hl.1⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hV ε hε] with h hv
    have hu := hU_mem _ hv.1
    have hDist : ‖hu.toLp (U h) - hA.1.toLp (A t)‖ =
        (eLpNorm (U h - A t) 2 ν).toReal := by
      rw [← MemLp.toLp_sub hu hA.1, Lp.norm_toLp]
    rw [← hA.2, ← Lp.norm_toLp (U h) hu, ← Lp.norm_toLp (A t) hA.1]
    exact (dist_norm_norm_le _ _).trans_lt (hDist ▸ hv.2)
  · have hQ : Tendsto (fun h : ℝ≥0 => Q h) G (𝓝 ((deriv S t) f)) :=
      (actual_scalar_timeSlope_tendsto_L2 F R (fun N _ hN => hNull N hN) hc hk f htR).comp
        tendsto_nnreal_coe_zero_right
    exact hQ.norm.congr' (hL.mono fun _ hx => hx.2.symm)

include hNull hc hk in
theorem actual_scalar_fixed_test_local_bounds
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I)
    :
    let ν := scalarSpeedMeasure a b I c k
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ t : ℝ≥0, 0 < t →
      ∀ (f : Lp ℂ 2 ν) (g : ℝ → ℝ),
      Measurable g → ∀ Cg : ℝ, 0 ≤ Cg → (∀ y, ‖g y‖ ≤ Cg) →
      ((fun x => f x) =ᵐ[ν] fun x => (g x : ℂ)) →
      let M := C+D/(t : ℝ)
      let A (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R t x
      (∀ x ∈ Icc l r, ‖A x‖ ≤ M*‖f‖) ∧
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, ‖A y-A x‖ ≤ M*‖f‖*‖y-x‖ := by
  let ν := scalarSpeedMeasure a b I c k
  let S := fun r : ℝ => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk r.toNNReal
  obtain ⟨C,D,hC,hD,hEst⟩ := scalar_local_speed_L2_graph_estimate R hc hk hlp hpq hqr hJ
  refine ⟨C,D,hC,hD,fun t ht f g hg Cg hCg hG hfg => ?_⟩
  let M := C+D/(t : ℝ)
  let A (u x : ℝ) := ∫ y, g y ∂F.realTimeKernel R u.toNNReal x
  let U (h x : ℝ) := (∫ u in Ioc (t : ℝ) ((t : ℝ)+h), A u x)/h
  let L (h : ℝ) := scalarDiffusionGenerator a b (U h)
  let G := 𝓝[>] (0 : ℝ≥0)
  let bound (h : ℝ≥0) := C*(eLpNorm (U h) 2 ν).toReal+D*(eLpNorm (L h) 2 ν).toReal
  let lim := C*‖S t f‖+D*‖(deriv S t) f‖
  have hLim : lim ≤ M*‖f‖ := by
    have hS : ‖S t‖ ≤ 1 := by
      simpa only [S,Real.toNNReal_coe] using actualLifetimeL2Operator_opNorm_le F R (fun N _ hN => hNull N hN) hc hk t
    have hf : ‖S t f‖ ≤ ‖f‖ :=
      ((S t).le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hS (norm_nonneg f))
    calc
      lim ≤ C*‖f‖+D*(‖deriv S t‖*‖f‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hf hC)
          (mul_le_mul_of_nonneg_left ((deriv S t).le_opNorm f) hD)
      _ ≤ C*‖f‖+D*((1/(t : ℝ))*‖f‖) := by
        have hDNorm : ‖deriv S t‖ ≤ 1/(t : ℝ) :=
          actualLifetimeL2Operator_deriv_norm_le_one_div F R (fun N _ hN => hNull N hN) hc hk
            (NNReal.coe_pos.mpr ht)
        gcongr
      _ = M*‖f‖ := by dsimp [M]; ring
  obtain ⟨hMem,hN,hL⟩ := actual_scalar_normalized_timeAverage_norms F R hNull hc hk f g hg Cg hCg hG hfg ht
  have hBT : Tendsto bound G (𝓝 lim) := (hN.const_mul C).add (hL.const_mul D)
  have hSmooth : ∀ᶠ h : ℝ≥0 in G, ContDiffOn ℝ 2 (U h) I := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with h hh
    exact (normalized_actualTimeAverage_generator F R hNull hc hk g hg Cg hCg hG
      (NNReal.coe_pos.mpr ht) (NNReal.coe_pos.mpr hh)).1
  have hBound : ∀ᶠ h : ℝ≥0 in G, ∀ x ∈ Icc l r,
      ‖U h x‖+‖deriv (U h) x‖ ≤ bound h := by
    filter_upwards [hMem,hSmooth] with h hm hs
    exact hEst _ hs hm.1 hm.2
  have hPoint (x : ℝ) (hx : x ∈ Icc l r) :
      Tendsto (fun h : ℝ≥0 => U h x) G (𝓝 (A t x)) :=
    actual_scalar_normalized_timeAverage_pointwise F R hNull hc g hg Cg hG ht (hJ hx)
  have hFinal (x : ℝ) : A t x = ∫ y, g y ∂F.realTimeKernel R t x := by
    simp only [A,Real.toNNReal_coe]
  simp_rw [← hFinal]
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine (le_of_tendsto_of_tendsto (hPoint x hx).norm hBT ?_).trans hLim
    exact hBound.mono fun _ hh => (le_add_of_nonneg_right (norm_nonneg _)).trans (hh x hx)
  · refine (le_of_tendsto_of_tendsto ((hPoint y hy).sub (hPoint x hx)).norm
      (hBT.mul_const ‖y-x‖) ?_).trans (mul_le_mul_of_nonneg_right hLim (norm_nonneg _))
    filter_upwards [hBound,hSmooth] with h hb hs
    apply (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => ((hs.contDiffAt (R.isOpen.mem_nhds (hJ hz))).differentiableAt (by norm_num)))
      (fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb z hz)) hx hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
