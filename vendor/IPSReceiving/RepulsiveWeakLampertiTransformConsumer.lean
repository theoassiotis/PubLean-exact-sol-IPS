import RepulsiveWeakLampertiDriftConsumer
import IntrinsicTransformedMartingaleConsumer

/-! Transformation of intrinsic dynamics under a cap on accumulated
absolute drift, used for the weak-start repulsive equation (25). -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

/-- A bounded continuous weight multiplies the total absolute drift cap. -/
theorem norm_weightedPrimitive_le_of_absolute_cap
    (b : ℝ → ℝ) (hi : ∀ u v, IntervalIntegrable b volume u v)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (K D : ℝ≥0)
    (hK : ∀ t : ℝ≥0, (∫ r in Ioc (0 : ℝ) (t : ℝ), |b r|) ≤ (K : ℝ))
    (hD : ∀ t, ‖w t‖ ≤ (D : ℝ)) (t : ℝ≥0) :
    ‖timeIntegralPrimitive (fun r => w r.toNNReal * b r) t‖ ≤ (D : ℝ)*(K : ℝ) := by
  have hProd := (hi 0 t).continuousOn_mul (hw.comp continuous_real_toNNReal).continuousOn
  have hNorm (r : ℝ) : ‖w r.toNNReal * b r‖ ≤ (D : ℝ)*|b r| := by
    rw [norm_mul,Real.norm_eq_abs (b r)]
    exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _)
  unfold timeIntegralPrimitive
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  calc
    _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), ‖w r.toNNReal * b r‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg
    _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), (D : ℝ)*|b r| :=
      intervalIntegral.integral_mono_on t.coe_nonneg hProd.norm ((hi 0 t).abs.const_mul _)
        (fun r _ => hNorm r)
    _ = (D : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), |b r|) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le t.coe_nonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK t) D.coe_nonneg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M A J : ℝ≥0 → Ω → ℝ}

/-- The actual C² transform is a true martingale after localizing the
state, the martingale, the variance rate and accumulated absolute drift.
A singular but integrable drift at time zero is permitted. -/
theorem intrinsicAbsoluteDriftCap_transform_martingale
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (J t ω + M t ω))
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = vandermondeTimePrimitive q t ω)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (fun r => q r.toNNReal ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ q u ω ∧ q u ω ≤ (C : ℝ))
    (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = vandermondeTimePrimitive b t ω)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (fun r => b r.toNNReal ω) volume u v)
    (K : ℝ≥0)
    (hK : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), |b r.toNNReal ω|) ≤ (K : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L D E : ℝ≥0)
    (hf₀ : ∀ x, ‖f x‖ ≤ (L : ℝ))
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ)) :
    Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ)*b r ξ) t ω -
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X r ξ)*q r ξ) t ω) F μ := by
  let V (t : ℝ≥0) (ω : Ω) := vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ)*b r ξ) t ω
  let Z (t : ℝ≥0) (ω : Ω) := vandermondeTimePrimitive (fun r ξ => iteratedDeriv 2 f (X r ξ)*q r ξ) t ω
  let U (t : ℝ≥0) (ω : Ω) := f (X t ω) - f (X 0 ω) - V t ω - (1/2 : ℝ)*Z t ω
  have hFirst : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hSecond : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hVa : StronglyAdapted F V := vandermondeTimePrimitive_adapted
    ((vandermondeState_isStronglyProgressive hXa hXc hFirst.measurable).mul hbp)
  have hZa : StronglyAdapted F Z := vandermondeTimePrimitive_adapted
    ((vandermondeState_isStronglyProgressive hXa hXc hSecond.measurable).mul hqp)
  have hFa (t : ℝ≥0) : StronglyMeasurable[F t] (fun ω => f (X t ω)) :=
    hf.continuous.comp_stronglyMeasurable (hXa t)
  have hUa : StronglyAdapted F U := fun t =>
    (((hFa t).sub ((hFa 0).mono (F.mono bot_le))).sub (hVa t)).sub ((hZa t).const_mul _)
  have hFi (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ :=
    Integrable.of_bound ((hFa t).mono (F.le t)).aestronglyMeasurable L (ae_of_all _ fun ω => hf₀ _)
  have hPrim (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      vandermondeTimePrimitive g t ω = timeIntegralPrimitive (fun r => g r.toNNReal ω) t :=
    intervalIntegral.integral_of_le t.coe_nonneg
  have hVi (t : ℝ≥0) : Integrable (V t) μ := by
    apply Integrable.of_bound ((hVa t).mono (F.le t)).aestronglyMeasurable ((D : ℝ)*(K : ℝ))
    filter_upwards [hdi,hK] with ω hi hk
    rw [show V t ω = timeIntegralPrimitive (fun r => deriv f (X r.toNNReal ω)*b r.toNNReal ω) t from hPrim _ t ω]
    exact norm_weightedPrimitive_le_of_absolute_cap _ hi _ (hFirst.comp (hXc ω)) K D hk (fun _ => hf' _) t
  have hZi (t : ℝ≥0) : Integrable (Z t) μ := by
    apply Integrable.of_bound ((hZa t).mono (F.le t)).aestronglyMeasurable ((E : ℝ)*(C : ℝ)*(t : ℝ))
    filter_upwards [hcb] with ω hq
    dsimp only [Z,vandermondeTimePrimitive]
    simpa only [sub_zero,abs_of_nonneg t.coe_nonneg,mul_assoc] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun r => iteratedDeriv 2 f (X r.toNNReal ω)*q r.toNNReal ω)
        (C := (E : ℝ)*(C : ℝ)) (fun r _ => by
          rw [norm_mul,Real.norm_of_nonneg (hq r.toNNReal).1]
          exact mul_le_mul (hf'' _) (hq r.toNNReal).2 (hq r.toNNReal).1 E.coe_nonneg)
  have hUi (t : ℝ≥0) : Integrable (U t) μ :=
    (((hFi t).sub (hFi 0)).sub (hVi t)).sub ((hZi t).const_mul _)
  change Martingale U F μ
  refine ⟨hUa,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hUi t)
    (fun _ _ _ => (hUi s).integrableOn) ?_ (hUa s).aestronglyMeasurable).symm⟩
  intro S hS _
  have hDyn := intrinsicAbsoluteDriftCap_dynkin hM hComp hXa (ae_of_all _ hXc) hJa B Bx hMb hXb hXJ
    (fun ω r => q r.toNNReal ω) (hA.mono fun ω h t => (h t).trans (hPrim q t ω)) hi C
    (hcb.mono fun _ h r => h r.toNNReal) (fun ω r => b r.toNNReal ω)
    (hJ.mono fun ω h t => (h t).trans (hPrim b t ω)) hdi K hK f hf D E hf' hf'' s t hst S hS
  have hLInt (ω : Ω) (hi : ∀ u v, IntervalIntegrable (fun r => b r.toNNReal ω) volume u v) :
      ∀ u v, IntervalIntegrable (fun r => deriv f (X r.toNNReal ω)*b r.toNNReal ω) volume u v :=
    fun u v => (hi u v).continuousOn_mul (hFirst.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  have hZInt (ω : Ω) (hi : ∀ u v, IntervalIntegrable (fun r => q r.toNNReal ω) volume u v) :
      ∀ u v, IntervalIntegrable (fun r => iteratedDeriv 2 f (X r.toNNReal ω)*q r.toNNReal ω) volume u v :=
    fun u v => (hi u v).continuousOn_mul (hSecond.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  have hVdiff : (fun ω => ∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω)*b r.toNNReal ω) =ᵐ[μ]
      (fun ω => V t ω - V s ω) := by
    filter_upwards [hdi] with ω hb
    simp only [V,hPrim]
    exact (timeIntegralPrimitive_increment _ (hLInt ω hb) s t hst).symm
  have hZdiff : (fun ω => ∫ r in Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (X r.toNNReal ω)*q r.toNNReal ω) =ᵐ[μ]
      (fun ω => Z t ω - Z s ω) := by
    filter_upwards [hi] with ω hq
    simp only [Z,hPrim]
    exact (timeIntegralPrimitive_increment _ (hZInt ω hq) s t hst).symm
  rw [integral_congr_ae (ae_restrict_of_ae hVdiff),integral_congr_ae (ae_restrict_of_ae hZdiff),
    integral_sub (hVi t).integrableOn (hVi s).integrableOn,
    integral_sub (hZi t).integrableOn (hZi s).integrableOn,
    integral_sub (hFi t).integrableOn (hFi s).integrableOn] at hDyn
  have hUIntegral (v : ℝ≥0) : (∫ ω in S, U v ω ∂μ) =
      (∫ ω in S, f (X v ω) ∂μ) - (∫ ω in S, f (X 0 ω) ∂μ) -
      (∫ ω in S, V v ω ∂μ) - (1/2 : ℝ)*(∫ ω in S, Z v ω ∂μ) := by
    dsimp only [U]
    have hPiece := integral_sub (μ := μ.restrict S) (((hFi v).sub (hFi 0)).sub (hVi v)).integrableOn
      ((hZi v).const_mul (1/2 : ℝ)).integrableOn
    have hPiece₂ := integral_sub (μ := μ.restrict S) ((hFi v).sub (hFi 0)).integrableOn (hVi v).integrableOn
    have hPiece₃ := integral_sub (μ := μ.restrict S) (hFi v).integrableOn (hFi 0).integrableOn
    simp only [Pi.sub_apply] at hPiece hPiece₂ hPiece₃
    rw [hPiece,hPiece₂,hPiece₃,integral_const_mul]
  rw [hUIntegral s,hUIntegral t]
  linarith only [hDyn]

#print axioms intrinsicAbsoluteDriftCap_transform_martingale
end ExactSolIPS
