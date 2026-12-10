module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelL2
public import InterlacingDiffusions.Analysis.PositiveSemigroupDerivative
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeUniformTimeLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakHeat
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAtomless
import Mathlib.Tactic

/-! The actual reversible killed scalar semigroup on complex L² of the speed measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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

include hnull in
theorem actual_realTimeKernel_add (s t : ℝ≥0) :
    F.realTimeKernel R (s+t) = F.realTimeKernel R t ∘ₖ F.realTimeKernel R s := by
  ext1 x
  rw [Kernel.comp_apply]
  change F.realStartKernel R (x,s+t) =
    (F.realStartKernel R (x,s)).bind (fun z => F.realStartKernel R (z,t))
  by_cases hx : x ∈ I
  · have he (r : ℝ≥0) :
        F.realStartKernel R (x,r) = F.kernel R (⟨x,hx⟩,r) :=
      extendStartKernel_apply_of_mem R.isOpen.measurableSet _ (x,r) hx
    rw [he (s+t),he s]
    exact F.chapman_kolmogorov R hnull ⟨x,hx⟩ s t
  · rw [F.realStartKernel_apply_of_notMem R (x,s+t) hx,
      F.realStartKernel_apply_of_notMem R (x,s) hx]
    simp

def actualLifetimeL2Operator (t : ℝ≥0) :
    Lp ℂ 2 (scalarSpeedMeasure a b I c k) →L[ℂ] Lp ℂ 2 (scalarSpeedMeasure a b I c k) :=
  kernelL2Operator _ (F.realTimeKernel R t)
    (fun x => F.realStartKernel_mass_le_one R (x,t))
    (F.speedPairMeasure_swap R hnull hc hk t)

theorem actualLifetimeL2Operator_apply_ae
    (t : ℝ≥0) (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    actualLifetimeL2Operator F R hnull hc hk t f =ᵐ[scalarSpeedMeasure a b I c k]
      fun x => ∫ y, f y ∂F.realTimeKernel R t x :=
  kernelL2Operator_apply_ae _ _ _ _ f

theorem actualLifetimeL2Operator_opNorm_le (t : ℝ≥0) :
    ‖actualLifetimeL2Operator F R hnull hc hk t‖ ≤ 1 :=
  kernelL2Operator_opNorm_le _ _ _ _

theorem actualLifetimeL2Operator_zero :
    actualLifetimeL2Operator F R hnull hc hk 0 = 1 := by
  apply kernelL2Operator_eq_id_of_ae_dirac
  filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)] with x hx
  change x ∈ I at hx
  change F.realStartKernel R (x,0) = Measure.dirac x
  rw [show F.realStartKernel R (x,0) = F.kernel R (⟨x,hx⟩,0) from
    extendStartKernel_apply_of_mem R.isOpen.measurableSet _ (x,0) hx, F.kernel_zero]

theorem actualLifetimeL2Operator_add (s t : ℝ≥0) :
    actualLifetimeL2Operator F R hnull hc hk (s+t) =
      actualLifetimeL2Operator F R hnull hc hk s * actualLifetimeL2Operator F R hnull hc hk t :=
  kernelL2Operator_comp _ _ _ _ _ _ _ _ _ _ (actual_realTimeKernel_add F R hnull s t)

theorem actualLifetimeL2Operator_selfAdjoint (t : ℝ≥0) :
    IsSelfAdjoint (actualLifetimeL2Operator F R hnull hc hk t) :=
  kernelL2Operator_isSelfAdjoint _ _ _ _

theorem actualLifetimeL2Operator_nonneg (t : ℝ≥0) :
    0 ≤ actualLifetimeL2Operator F R hnull hc hk t :=
  Analysis.positiveSemigroup_of_selfAdjoint _ (actualLifetimeL2Operator_add F R hnull hc hk)
    (actualLifetimeL2Operator_selfAdjoint F R hnull hc hk) t


include R hc hk in
theorem speedL2_dense_continuous_compact :
    let ν := scalarSpeedMeasure a b I c k
    Dense {f : Lp ℂ 2 ν | ∃ g : ℝ → ℂ, (fun x => f x) =ᵐ[ν] g ∧
      Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ I} := by
  let ν := scalarSpeedMeasure a b I c k
  let e : I → ℝ := Subtype.val
  let μ := ν.comap e
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe R.isOpen.measurableSet
  have hMap : μ.map e = ν := by
    rw [show μ.map e = ν.restrict I from map_comap_subtype_coe R.isOpen.measurableSet ν]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R))
  have hLocal : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨l,u,_,hJ,hJI⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (R.isOpen.mem_nhds x.property)
    refine ⟨e ⁻¹' Icc l u, continuous_subtype_val.continuousAt.preimage_mem_nhds hJ, ?_⟩
    rw [← Measure.map_apply he.measurable measurableSet_Icc,hMap]
    exact scalarSpeedMeasure_lt_top_of_compact R hc hk isCompact_Icc hJI
  let : LocallyCompactSpace I := R.isOpen.locallyCompactSpace
  let : IsLocallyFiniteMeasure μ := hLocal
  change Dense {f : Lp ℂ 2 ν | ∃ g : ℝ → ℂ, (fun x => f x) =ᵐ[ν] g ∧
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ I}
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  have hf : MemLp (fun x => f (e x)) 2 μ :=
    he.memLp_map_measure_iff.mp (hMap.symm ▸ Lp.memLp f)
  obtain ⟨g,hK,hDist,hG,hg⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε.ne'
  let G := e.extend g 0
  have hExt : G ∘ e = g := Function.extend_comp (f := e) he.injective g 0
  have hCG : Continuous G := HasCompactSupport.continuous_extend_zero R.isOpen hG hK
  have hKG : HasCompactSupport G := hK.extend_zero continuous_subtype_val
  have hKGI : tsupport G ⊆ I :=
    (hK.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
  have hM : MemLp G 2 ν := by
    rw [← hMap,he.memLp_map_measure_iff,hExt]
    exact hg
  refine ⟨hM.toLp G,⟨G,hM.coeFn_toLp,hCG,hKG,hKGI⟩,?_⟩
  rw [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]
  rw [← congrArg (fun μ' => eLpNorm ((f : ℝ → ℂ)-G) 2 μ') hMap,he.eLpNorm_map_measure]
  change eLpNorm (fun x => f (e x)-G (e x)) 2 μ ≤ ε
  have hGe (x : I) : G (e x) = g x := congrFun hExt x
  have hFun : (fun x => f (e x)-G (e x)) = (fun x => f (e x))-g := by
    funext x
    change f (e x)-G (e x) = f (e x)-g x
    rw [hGe]
  rw [hFun]
  exact hDist

private theorem continuousAt_complex_kernel_test
    (κ : ℝ≥0 → Kernel ℝ ℝ) [∀ t, IsFiniteKernel (κ t)]
    (hMass : ∀ t x, κ t x univ ≤ 1) (x : ℝ) (t₀ : ℝ≥0)
    (hReal : ∀ g : ℝ →ᵇ ℝ, ContinuousAt (fun t => ∫ y, g y ∂κ t x) t₀)
    (g : ℝ → ℂ) (hg : Continuous g) (C : ℝ) (hG : ∀ x, ‖g x‖ ≤ C) :
    ContinuousAt (fun t : ℝ≥0 => ∫ y, g y ∂κ t x) t₀ := by
  have hRe (y : ℝ) : ‖(g y).re‖ ≤ C := (Complex.abs_re_le_norm _).trans (hG y)
  have hIm (y : ℝ) : ‖(g y).im‖ ≤ C := (Complex.abs_im_le_norm _).trans (hG y)
  let r : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => (g y).re,Complex.continuous_re.comp hg⟩ (2*C) (fun y z => by
      change dist (g y).re (g z).re ≤ 2*C
      rw [dist_eq_norm]
      linarith only [norm_sub_le (g y).re (g z).re,hRe y,hRe z])
  let i : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => (g y).im,Complex.continuous_im.comp hg⟩ (2*C) (fun y z => by
      change dist (g y).im (g z).im ≤ 2*C
      rw [dist_eq_norm]
      linarith only [norm_sub_le (g y).im (g z).im,hIm y,hIm z])
  have hR := hReal r
  have hI := hReal i
  have he (t : ℝ≥0) : (∫ z, g z ∂κ t x) =
      (∫ z, r z ∂κ t x : ℝ) + (∫ z, i z ∂κ t x : ℝ) * Complex.I := by
    let μ := κ t x
    let : IsFiniteMeasure μ :=
      ⟨(hMass t x).trans_lt ENNReal.one_lt_top⟩
    have hi : Integrable g μ :=
      (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hG)
    change (∫ z, g z ∂μ) = (∫ z, (g z).re ∂μ : ℝ) + (∫ z, (g z).im ∂μ : ℝ) * Complex.I
    exact (integral_re_add_im hi).symm
  simp_rw [he]
  exact (Complex.continuous_ofReal.continuousAt.comp hR).add
    ((Complex.continuous_ofReal.continuousAt.comp hI).mul continuousAt_const)


include R hc hk in
private theorem speedKernelL2Operator_tendsto_zero_of_compact
    (κ : ℝ≥0 → Kernel ℝ ℝ) [∀ t, IsFiniteKernel (κ t)]
    (hMass : ∀ t x, κ t x univ ≤ 1)
    (hRev : ∀ t, Measure.map Prod.swap (scalarSpeedMeasure a b I c k ⊗ₘ κ t) =
      scalarSpeedMeasure a b I c k ⊗ₘ κ t)
    (hDirac : ∀ x ∈ I, κ 0 x = Measure.dirac x)
    (hTest : ∀ x ∈ I, ∀ g : ℝ →ᵇ ℝ, ContinuousAt (fun t => ∫ y, g y ∂κ t x) 0)
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℂ) (hfg : (fun x => f x) =ᵐ[scalarSpeedMeasure a b I c k] g)
    (hg : Continuous g) (hK : HasCompactSupport g) (hKI : tsupport g ⊆ I) :
    Tendsto (fun t : ℝ≥0 => kernelL2Operator (scalarSpeedMeasure a b I c k) (κ t) (hMass t) (hRev t) f)
      (𝓝 0) (𝓝 f) := by
  let ν := scalarSpeedMeasure a b I c k
  let S (t : ℝ≥0) := kernelL2Operator ν (κ t) (hMass t) (hRev t)
  let A (t : ℝ≥0) (x : ℝ) := ∫ y, g y ∂κ t x
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hG (x : ℝ) : ‖g x‖ ≤ C := by
    by_cases hx : x ∈ tsupport g
    · exact (hD x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact hC
  have hA (t : ℝ≥0) : (fun x => S t f x) =ᵐ[ν] A t := by
    apply (kernelL2Operator_apply_ae ν (κ t) (hMass t) (hRev t) f).trans
    exact ae_kernel_action_congr ν _ (hRev t)
      (Lp.stronglyMeasurable f).measurable hg.measurable hfg
  have hAb (t : ℝ≥0) (x : ℝ) : ‖A t x‖ ≤ C := by
    let μ := κ t x
    have hμ : μ univ ≤ 1 := hMass t x
    let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    exact (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hG)).trans (by
      have hMeasure : μ.real univ ≤ 1 := by
        simpa only [measureReal_def,ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top hμ
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMeasure hC)
  have hPoint : ∀ᵐ x ∂ν, Tendsto (fun t => A t x) (𝓝 0) (𝓝 (g x)) := by
    filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)] with x hx
    change x ∈ I at hx
    have he : A 0 x = g x := by simp [A,hDirac x hx,integral_dirac]
    rw [← he]
    exact continuousAt_complex_kernel_test κ hMass x 0 (hTest x hx) g hg C hG
  have hgN : Integrable (fun x => ‖g x‖) ν := by
    apply integrable_scalarSpeedMeasure_compactSupport R hc hk hg.norm hK.norm
    apply (closure_mono ?_).trans hKI
    intro x hx hz
    exact hx (by simp [hz])
  have hInner (t : ℝ≥0) :
      inner ℂ (S t f) f = ∫ x, inner ℂ (A t x) (g x) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA t,hfg] with x h1 h2
    rw [h1,h2]
  have hInit : inner ℂ f f = ∫ x, inner ℂ (g x) (g x) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfg] with x h1
    rw [h1]
  have hLimit : Tendsto (fun t => inner ℂ (S t f) f) (𝓝 0) (𝓝 (inner ℂ f f)) := by
    simp_rw [hInner,hInit]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => C*‖g x‖)
    · exact Eventually.of_forall fun t =>
        (hg.measurable.stronglyMeasurable.integral_kernel.inner hg.stronglyMeasurable).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun x =>
        (norm_inner_le_norm (𝕜 := ℂ) (A t x) (g x)).trans
          (mul_le_mul_of_nonneg_right (hAb t x) (norm_nonneg _))
    · exact hgN.const_mul C
    · filter_upwards [hPoint] with x hx
      exact (continuous_inner.continuousAt.tendsto).comp (hx.prodMk_nhds tendsto_const_nhds)
  have hRe : Tendsto (fun t => (inner ℂ (S t f) f).re) (𝓝 0) (𝓝 (‖f‖^2)) := by
    have he : (inner ℂ f f).re = ‖f‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    rw [← he]
    exact Complex.continuous_re.continuousAt.tendsto.comp hLimit
  have hZero : Tendsto (fun t => 2*(‖f‖^2 - (inner ℂ (S t f) f).re)) (𝓝 0) (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ≥0 => ‖f‖^2) (𝓝 0) (𝓝 (‖f‖^2)) := tendsto_const_nhds
    simpa only [sub_self,mul_zero] using (hConst.sub hRe).const_mul (2 : ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hZero (Iio_mem_nhds (sq_pos_of_pos hε))] with t ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  change ‖S t f - f‖^2 < ε^2
  have hCt : ‖S t f‖ ≤ ‖f‖ := by
    have hh := (S t).le_opNorm f
    exact hh.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (kernelL2Operator_opNorm_le ν (κ t) (hMass t) (hRev t)) (norm_nonneg f))
  have hSsq : ‖S t f‖^2 ≤ ‖f‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hCt
  have hSq := norm_sub_sq (𝕜 := ℂ) (S t f) f
  change ‖S t f - f‖^2 = ‖S t f‖^2 - 2*(inner ℂ (S t f) f).re + ‖f‖^2 at hSq
  rw [hSq]
  change 2*(‖f‖^2 - (inner ℂ (S t f) f).re) < ε^2 at ht
  linarith only [hSsq,ht]


include R hc hk in
/-- Weak continuity of bounded continuous tests at zero gives strong
continuity there for a reversible speed-kernel family on complex L². -/
theorem speedKernelL2Operator_tendsto_zero
    (κ : ℝ≥0 → Kernel ℝ ℝ) [∀ t, IsFiniteKernel (κ t)]
    (hMass : ∀ t x, κ t x univ ≤ 1)
    (hRev : ∀ t, Measure.map Prod.swap (scalarSpeedMeasure a b I c k ⊗ₘ κ t) =
      scalarSpeedMeasure a b I c k ⊗ₘ κ t)
    (hDirac : ∀ x ∈ I, κ 0 x = Measure.dirac x)
    (hTest : ∀ x ∈ I, ∀ g : ℝ →ᵇ ℝ, ContinuousAt (fun t => ∫ y, g y ∂κ t x) 0)
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    Tendsto (fun t : ℝ≥0 => kernelL2Operator (scalarSpeedMeasure a b I c k) (κ t) (hMass t) (hRev t) f)
      (𝓝 0) (𝓝 f) := by
  let ν := scalarSpeedMeasure a b I c k
  let S (t : ℝ≥0) := kernelL2Operator ν (κ t) (hMass t) (hRev t)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv,hV⟩ :=
    Metric.dense_iff.mp (speedL2_dense_continuous_compact R hc hk) f (ε/4) (by positivity)
  obtain ⟨g,hvg,hg,hK,hKI⟩ := hV
  have hd : dist v f < ε/4 := Metric.mem_ball.mp hv
  have ht := speedKernelL2Operator_tendsto_zero_of_compact R hc hk κ hMass hRev hDirac hTest v g hvg hg hK hKI
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with t htv
  have hCon : dist (S t f) (S t v) ≤ dist f v := by
    simp only [dist_eq_norm, ← map_sub]
    have hn : ‖S t‖ * ‖f-v‖ ≤ ‖f-v‖ := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (kernelL2Operator_opNorm_le ν (κ t) (hMass t) (hRev t)) (norm_nonneg (f-v)))
    exact ((S t).le_opNorm (f-v)).trans hn
  rw [dist_comm f v] at hCon
  have h := (dist_triangle (S t f) (S t v) f).trans
    (add_le_add hCon (dist_triangle (S t v) v f))
  change dist (S t v) v < ε/2 at htv
  change dist (S t f) f < ε
  linarith only [h,hd,htv]

/-- A contractive additive operator family with a strong right limit at
zero is strongly continuous on its whole nonnegative time domain. -/
theorem contractiveOperatorFamily_stronglyContinuous
    {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (S : ℝ≥0 → H →L[𝕜] H) (hAdd : ∀ s t, S (s+t) = S s * S t)
    (hCon : ∀ t, ‖S t‖ ≤ 1) (f : H)
    (hZero : Tendsto (fun t : ℝ≥0 => S t f) (𝓝 0) (𝓝 f)) :
    Continuous (fun t : ℝ≥0 => S t f) := by
  have hDiff (s t : ℝ≥0) :
      ‖S s f - S t f‖ ≤ ‖S (max (s-t) (t-s)) f - f‖ := by
    wlog h : t ≤ s generalizing s t
    · simpa only [norm_sub_rev (S t f) (S s f),max_comm] using this t s (le_of_not_ge h)
    rw [tsub_eq_zero_of_le h, max_eq_left (show (0 : ℝ≥0) ≤ s-t from bot_le)]
    have he : S s = S t * S (s-t) := by
      simpa only [add_tsub_cancel_of_le h] using
        hAdd t (s-t)
    rw [he]
    change ‖S t (S (s-t) f) - S t f‖ ≤ _
    rw [← map_sub]
    have hn : ‖S t‖ * ‖S (s-t) f - f‖ ≤ ‖S (s-t) f - f‖ := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (hCon t) (norm_nonneg (S (s-t) f - f)))
    exact ((S t).le_opNorm _).trans hn
  apply continuous_iff_continuousAt.mpr
  intro t
  have hC : Continuous (fun s : ℝ≥0 => max (s-t) (t-s)) :=
    (continuous_id.sub continuous_const).max (continuous_const.sub continuous_id)
  have hT : Tendsto (fun s : ℝ≥0 => max (s-t) (t-s)) (𝓝 t) (𝓝 0) := by
    simpa only [tsub_self,max_self] using hC.tendsto t
  have hNear := hZero.comp hT
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hNear ε hε] with s hs
  rw [dist_eq_norm] at hs ⊢
  exact (hDiff s t).trans_lt hs

theorem actualLifetimeL2Operator_tendsto_zero (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    Tendsto (fun t : ℝ≥0 => actualLifetimeL2Operator F R hnull hc hk t f) (𝓝 0) (𝓝 f) := by
  exact speedKernelL2Operator_tendsto_zero R hc hk (F.realTimeKernel R)
    (fun t x => F.realStartKernel_mass_le_one R (x,t)) (F.speedPairMeasure_swap R hnull hc hk)
    (fun x hx => (F.realStartKernel_apply_of_mem R (x,0) hx).trans (F.kernel_zero R ⟨x,hx⟩))
    (fun x _ g => (F.continuous_integral_realStartKernel R hnull x g).continuousAt) f

theorem actualLifetimeL2Operator_stronglyContinuous
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    Continuous (fun t : ℝ≥0 => actualLifetimeL2Operator F R hnull hc hk t f) :=
  contractiveOperatorFamily_stronglyContinuous (actualLifetimeL2Operator F R hnull hc hk)
    (actualLifetimeL2Operator_add F R hnull hc hk) (actualLifetimeL2Operator_opNorm_le F R hnull hc hk)
    f (actualLifetimeL2Operator_tendsto_zero F R hnull hc hk f)

set_option linter.defProp false in
def actualLifetimeL2Operator_rpow {t : ℝ≥0} (ht : 0 < t) :=
  Analysis.positiveSemigroup_eq_fixedTime_rpow
    (actualLifetimeL2Operator F R hnull hc hk)
    (actualLifetimeL2Operator_zero F R hnull hc hk)
    (actualLifetimeL2Operator_add F R hnull hc hk)
    (actualLifetimeL2Operator_nonneg F R hnull hc hk)
    (actualLifetimeL2Operator_stronglyContinuous F R hnull hc hk) ht


set_option linter.defProp false in
def actualLifetimeL2Operator_cfc_hasDerivAt {t : ℝ} (ht : 0 < t) :=
  Analysis.positiveSemigroup_hasDerivAt
    (actualLifetimeL2Operator F R hnull hc hk)
    (actualLifetimeL2Operator_zero F R hnull hc hk)
    (actualLifetimeL2Operator_add F R hnull hc hk)
    (actualLifetimeL2Operator_nonneg F R hnull hc hk)
    (actualLifetimeL2Operator_stronglyContinuous F R hnull hc hk) ht

theorem actualLifetimeL2Operator_hasDerivAt {t : ℝ} (ht : 0 < t) :
    let S := fun s : ℝ => actualLifetimeL2Operator F R hnull hc hk s.toNNReal
    HasDerivAt S (deriv S t) t :=
  (actualLifetimeL2Operator_cfc_hasDerivAt F R hnull hc hk ht).differentiableAt.hasDerivAt


end ActualScalar
end InterlacingDiffusions.Stochastic.ScalarStartLaw
