module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelEvaluationBounds
import Mathlib.Tactic

/-! Point evaluation of the actual scalar semigroup on complex speed L²
and its exact evolution by the actual semigroup. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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

include hc hk in
theorem realTimeKernel_absolutelyContinuous_speedMeasure
    (x : I) {t : ℝ≥0} (ht : 0 < t) :
    F.realTimeKernel R t x.val ≪ scalarSpeedMeasure a b I c k := by
  rw [show F.realTimeKernel R t x.val = F.kernel R (x,t) from
    F.realStartKernel_apply_of_mem R (x.val,t) x.property]
  exact F.kernel_absolutelyContinuous_speedMeasure R hc hk x ht

include hNull hc hk in
theorem actual_scalar_L2_evaluation_bound (x : I) {t : ℝ≥0} (ht : 0 < t) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℂ 2 ν, Integrable f (F.realTimeKernel R t x.val) ∧
      ‖∫ y, f y ∂F.realTimeKernel R t x.val‖ ≤ M*‖f‖ := by
  obtain ⟨l,p,q,r,hlp,hpq,hqr,hJ,hx⟩ := exists_Icc_in_open_with_inner_points R.isOpen x.property
  obtain ⟨C,D,hC,hD,hAll⟩ := actual_scalar_L2_local_evaluation_bounds F R hNull hc hk hlp hpq hqr hJ
  exact ⟨C+D/(t : ℝ),add_nonneg hC (div_nonneg hD t.coe_nonneg),
    fun f => (hAll t ht f).1 x.val (Ioo_subset_Icc_self hx)⟩

include hNull hc hk in
theorem actual_scalar_L2_row_integrable (x : I) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    Integrable f (F.realTimeKernel R t x.val) := by
  obtain ⟨M,_,h⟩ := actual_scalar_L2_evaluation_bound F R hNull hc hk x ht
  exact (h f).1

include hNull hc hk in
/-- Point evaluation built from the actual integral on a speed-L²
representative. Every representative is integrable at every interior
starting point, and absolute continuity gives the linear laws. -/
def actualKernelL2Evaluation (x : I) {t : ℝ≥0} (ht : 0 < t) :
    Lp ℂ 2 (scalarSpeedMeasure a b I c k) →L[ℂ] ℂ := by
  let ν := scalarSpeedMeasure a b I c k
  let μ := F.realTimeKernel R t x.val
  have hAC : μ ≪ ν := realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk x ht
  have hBound := actual_scalar_L2_evaluation_bound F R hNull hc hk x ht
  let L : Lp ℂ 2 ν →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => by
        have hi (u : Lp ℂ 2 ν) : Integrable u μ :=
          actual_scalar_L2_row_integrable F R hNull hc hk x ht u
        rw [← integral_add (hi f) (hi g)]
        apply integral_congr_ae
        exact (Lp.coeFn_add f g).filter_mono hAC.ae_le
      map_smul' := fun w f => by
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        exact (Lp.coeFn_smul w f).filter_mono hAC.ae_le }
  exact L.mkContinuous hBound.choose fun f => (hBound.choose_spec.2 f).2

theorem actualKernelL2Evaluation_apply (x : I) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) :
    actualKernelL2Evaluation F R hNull hc hk x ht f = ∫ y, f y ∂F.realTimeKernel R t x.val :=
  rfl

theorem actualKernelL2Evaluation_apply_of_ae_eq (x : I) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℂ 2 (scalarSpeedMeasure a b I c k)) (g : ℝ → ℂ)
    (hfg : (fun y => f y) =ᵐ[scalarSpeedMeasure a b I c k] g) :
    actualKernelL2Evaluation F R hNull hc hk x ht f = ∫ y, g y ∂F.realTimeKernel R t x.val :=
  integral_congr_ae (hfg.filter_mono (realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk x ht).ae_le)

theorem actualKernelL2Evaluation_local_envelope
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (t : ℝ≥0) (ht : 0 < t),
      let M := C+D/(t : ℝ)
      (∀ x : I, x.val ∈ Icc l r → ‖actualKernelL2Evaluation F R hNull hc hk x ht‖ ≤ M) ∧
      ∀ (x y : I), x.val ∈ Icc l r → y.val ∈ Icc l r →
        ‖actualKernelL2Evaluation F R hNull hc hk y ht -
          actualKernelL2Evaluation F R hNull hc hk x ht‖ ≤ M*‖y.val-x.val‖ := by
  obtain ⟨C,D,hC,hD,hAll⟩ := actual_scalar_L2_local_evaluation_bounds F R hNull hc hk hlp hpq hqr hJ
  refine ⟨C,D,hC,hD,fun t ht => ?_⟩
  have hM : 0 ≤ C+D/(t : ℝ) := add_nonneg hC (div_nonneg hD t.coe_nonneg)
  refine ⟨fun x hx => ?_,fun x y hx hy => ?_⟩
  · exact (actualKernelL2Evaluation F R hNull hc hk x ht).opNorm_le_bound hM
      (fun f => ((hAll t ht f).1 x.val hx).2)
  · apply (actualKernelL2Evaluation F R hNull hc hk y ht -
      actualKernelL2Evaluation F R hNull hc hk x ht).opNorm_le_bound (mul_nonneg hM (norm_nonneg _))
    intro f
    rw [mul_right_comm]
    exact (hAll t ht f).2 x.val hx y.val hy

theorem actualKernelL2Evaluation_local_lipschitz
    {l p q r : ℝ} (hlp : l < p) (hpq : p < q) (hqr : q < r) (hJ : Icc l r ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : I), x.val ∈ Icc l r → y.val ∈ Icc l r →
      ‖actualKernelL2Evaluation F R hNull hc hk y ht -
        actualKernelL2Evaluation F R hNull hc hk x ht‖ ≤ M*‖y.val-x.val‖ := by
  obtain ⟨C,D,hC,hD,hAll⟩ := actualKernelL2Evaluation_local_envelope F R hNull hc hk hlp hpq hqr hJ
  exact ⟨C+D/(t : ℝ),add_nonneg hC (div_nonneg hD t.coe_nonneg),(hAll t ht).2⟩

theorem actualKernelL2Evaluation_continuous (t : ℝ≥0) (ht : 0 < t) :
    Continuous (fun x : I => actualKernelL2Evaluation F R hNull hc hk x ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨l,p,q,r,hlp,hpq,hqr,hJ,hx⟩ := exists_Icc_in_open_with_inner_points R.isOpen x.property
  obtain ⟨M,hM,hAll⟩ := actualKernelL2Evaluation_local_lipschitz F R hNull hc hk hlp hpq hqr hJ ht
  have hNear : ∀ᶠ y : I in 𝓝 x, y.val ∈ Icc l r :=
    continuous_subtype_val.continuousAt.tendsto (Icc_mem_nhds hx.1 hx.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/(M+1) := div_pos hε (by positivity)
  have hClose : ∀ᶠ y : I in 𝓝 x, ‖y.val-x.val‖ < ε/(M+1) := by
    have hεball := Metric.ball_mem_nhds x hε'
    filter_upwards [hεball] with y hy
    exact (Metric.mem_ball.mp hy : dist y x < _)
  filter_upwards [hNear,hClose] with y hy hy'
  rw [dist_eq_norm]
  refine (hAll x y (Ioo_subset_Icc_self hx) hy).trans_lt ?_
  have h := mul_lt_mul_of_pos_left hy' (show 0 < M+1 by positivity)
  calc
    M*‖y.val-x.val‖ ≤ (M+1)*‖y.val-x.val‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (M+1)*(ε/(M+1)) := h
    _ = ε := by field_simp

theorem actualKernelL2Evaluation_add (x : I) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    actualKernelL2Evaluation F R hNull hc hk x (add_pos_of_pos_of_nonneg hs t.coe_nonneg) =
      (actualKernelL2Evaluation F R hNull hc hk x hs).comp
        (actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk t) := by
  let S := actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
  ext f
  simp only [ContinuousLinearMap.comp_apply, actualKernelL2Evaluation_apply]
  have hRow := actualLifetimeL2Operator_apply_ae F R (fun N _ hN => hNull N hN) hc hk t f
  have hAC := realTimeKernel_absolutelyContinuous_speedMeasure F R hc hk x hs
  have hi := actual_scalar_L2_row_integrable F R hNull hc hk x
    (add_pos_of_pos_of_nonneg hs t.coe_nonneg) f
  rw [actual_realTimeKernel_add F R (fun N _ hN => hNull N hN)] at hi ⊢
  rw [Kernel.integral_comp hi]
  exact integral_congr_ae (hRow.filter_mono hAC.ae_le).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
