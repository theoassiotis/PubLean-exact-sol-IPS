import IntrinsicItoDriftConsumer
import VandermondeZeroDynamicsBracketConsumer

/-! Translate the intrinsic generator identity into actual true martingales
for a scalar test and its square, and read out the transformed bracket. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M : ℝ≥0 → Ω → ℝ}

private theorem realIntervalIntegrable_of_bounded {g : ℝ → ℝ} (hg : Measurable g) (B : ℝ≥0)
    (hB : ∀ r, ‖g r‖ ≤ (B:ℝ)) (s t : ℝ) : IntervalIntegrable g volume s t := by
  exact (intervalIntegrable_const (c := (B : ℝ))).mono_fun hg.aestronglyMeasurable
    (ae_of_all _ fun r => by simpa only [Real.norm_of_nonneg B.coe_nonneg] using hB r)

theorem integralGenerator_isStronglyProgressive
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (fun t => X t ω))
    {q b : ℝ≥0 → Ω → ℝ} (hq : IsStronglyProgressive F q) (hb : IsStronglyProgressive F b)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    IsStronglyProgressive F (fun t ω => deriv f (X t ω) * b t ω +
      (1/2 : ℝ) * iteratedDeriv 2 f (X t ω) * q t ω) := by
  have hd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have h₁ := vandermondeState_isStronglyProgressive hXa hXc hd.measurable
  have h₂ := vandermondeState_isStronglyProgressive hXa hXc
    (((hf.continuous_iteratedDeriv' 2).const_mul (1/2 : ℝ)).measurable)
  exact (h₁.mul hb).add (h₂.mul hq)

/-- The literal scalar generator produces a martingale from bounded
intrinsic dynamics with bounded progressive drift and covariation. -/
theorem boundedIntrinsicDrift_martingale
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hqm : Measurable (uncurry q)) (hbm : Measurable (uncurry b))
    (C Dr : ℝ≥0)
    (hqb : ∀ t ω, 0 ≤ q t ω ∧ q t ω ≤ (C:ℝ))
    (hbb : ∀ t ω, ‖b t ω‖ ≤ (Dr:ℝ))
    (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω => M t ω * M t ω - vandermondeTimePrimitive q t ω) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (fun t => X t ω))
    (B Bx : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω + (vandermondeTimePrimitive b t ω + M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ)) :
    Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
      vandermondeTimePrimitive (fun r ξ => deriv f (X r ξ) * b r ξ +
        (1/2 : ℝ) * iteratedDeriv 2 f (X r ξ) * q r ξ) t ω) F μ := by
  let jp := fun t ω => deriv f (X t ω) * b t ω + (1/2 : ℝ)*iteratedDeriv 2 f (X t ω)*q t ω
  let R := fun t ω => f (X t ω) - f (X 0 ω) - vandermondeTimePrimitive jp t ω
  have hJp : IsStronglyProgressive F jp := integralGenerator_isStronglyProgressive hXa hXc hqp hbp f hf
  have hRa : StronglyAdapted F R := fun t =>
    ((hf.continuous.comp_stronglyMeasurable (hXa t)).sub
      ((hf.continuous.comp_stronglyMeasurable (hXa 0)).mono (F.mono bot_le))).sub
      (vandermondeTimePrimitive_adapted hJp t)
  have hCont₁ : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hCont₂ : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hJb (t : ℝ≥0) (ω : Ω) :
      ‖jp t ω‖ ≤ (D:ℝ)*(Dr:ℝ)+(1/2 : ℝ)*(E:ℝ)*(C:ℝ) := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_div,norm_one,Real.norm_ofNat]
    exact add_le_add
      (mul_le_mul (hf' _) (hbb _ _) (norm_nonneg _) D.coe_nonneg)
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf'' _) (by norm_num))
        (by simpa only [Real.norm_of_nonneg (hqb t ω).1] using (hqb t ω).2)
        (norm_nonneg _) (by positivity))
  have hJi (t : ℝ≥0) : Integrable (vandermondeTimePrimitive jp t) μ := by
    apply (integrable_const (((D:ℝ)*(Dr:ℝ)+(1/2 : ℝ)*(E:ℝ)*(C:ℝ))*(t:ℝ))).mono'
      (((vandermondeTimePrimitive_adapted hJp t).mono (F.le t)).aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg t.coe_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
          (f := fun r => jp r.toNNReal ω) (fun r _ => hJb r.toNNReal ω)
  have hFi (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
    obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact (Icc (-(Bx : ℝ)) (Bx : ℝ))).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    apply Integrable.mono' (integrable_const L)
      (hf.continuous.comp_aestronglyMeasurable ((hXa t).mono (F.le t)).aestronglyMeasurable)
    filter_upwards [hXb] with ω hh
    exact hL _ (abs_le.mp (by simpa only [Real.norm_eq_abs] using hh t))
  have hRi (t : ℝ≥0) : Integrable (R t) μ := ((hFi t).sub (hFi 0)).sub (hJi t)
  refine ⟨hRa,fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hRi t)
    (fun _ _ _ => (hRi s).integrableOn) ?_ (hRa s).aestronglyMeasurable).symm⟩
  intro U hU _
  let Q (ω : Ω) (r : ℝ) := q r.toNNReal ω
  let β (ω : Ω) (r : ℝ) := b r.toNNReal ω
  have hQm (ω : Ω) : Measurable (Q ω) := hqm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hβm (ω : Ω) : Measurable (β ω) := hbm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hNormQ (ω : Ω) (r : ℝ) : ‖Q ω r‖ ≤ (C:ℝ) := by
    simpa only [Q,Real.norm_of_nonneg (hqb r.toNNReal ω).1] using (hqb r.toNNReal ω).2
  have hβI (ω : Ω) (s t : ℝ) : IntervalIntegrable (β ω) volume s t :=
    realIntervalIntegrable_of_bounded (hβm ω) Dr (fun r => hbb _ _) s t
  have hQI (ω : Ω) (s t : ℝ) : IntervalIntegrable (Q ω) volume s t :=
    realIntervalIntegrable_of_bounded (hQm ω) C (hNormQ ω) s t
  have hPrim (g : ℝ≥0 → Ω → ℝ) (v : ℝ≥0) (ω : Ω) :
      vandermondeTimePrimitive g v ω = timeIntegralPrimitive (fun r => g r.toNNReal ω) v :=
    intervalIntegral.integral_of_le v.coe_nonneg
  have hDyn := boundedIntrinsicDrift_dynkin hM hComp hXa (ae_of_all _ hXc)
    (vandermondeTimePrimitive_adapted hbp) B Bx hMb hXb hXJ Q
    (ae_of_all _ fun ω v => hPrim q v ω) (ae_of_all _ hQI) C
    (ae_of_all _ fun ω r => hqb _ _) β (ae_of_all _ fun ω v => hPrim b v ω)
    (ae_of_all _ hβI) Dr (ae_of_all _ fun ω r => hbb _ _) f hf D E hf' hf'' s t hst U hU
  let l (ω : Ω) (r : ℝ) := deriv f (X r.toNNReal ω) * β ω r
  let z (ω : Ω) (r : ℝ) := iteratedDeriv 2 f (X r.toNNReal ω) * Q ω r
  have hLI (ω : Ω) (s t : ℝ) : IntervalIntegrable (l ω) volume s t :=
    (hβI ω s t).continuousOn_mul (hCont₁.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  have hZI (ω : Ω) (s t : ℝ) : IntervalIntegrable (z ω) volume s t :=
    (hQI ω s t).continuousOn_mul (hCont₂.comp ((hXc ω).comp continuous_real_toNNReal)).continuousOn
  let L (v : ℝ≥0) (ω : Ω) := timeIntegralPrimitive (l ω) v
  let Z (v : ℝ≥0) (ω : Ω) := timeIntegralPrimitive (z ω) v
  have hli (v : ℝ≥0) : Integrable (L v) μ := by
    change Integrable (fun ω => timeIntegralPrimitive (l ω) v) μ
    have hp : IsStronglyProgressive F (fun r ω => deriv f (X r ω) * b r ω) :=
      (vandermondeState_isStronglyProgressive hXa hXc hCont₁.measurable).mul hbp
    apply (integrable_const ((D:ℝ)*(Dr:ℝ)*(v:ℝ))).mono'
    · exact (((vandermondeTimePrimitive_adapted hp v).mono (F.le v)).aestronglyMeasurable).congr
        (ae_of_all _ fun ω => hPrim _ v ω)
    · exact ae_of_all _ fun ω => by
        rw [← hPrim (fun r ω => deriv f (X r ω) * b r ω) v ω]
        simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg v.coe_nonneg] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (v:ℝ)) (f := l ω)
            (fun r _ => by
              rw [norm_mul]
              exact mul_le_mul (hf' _) (hbb _ _) (norm_nonneg _) D.coe_nonneg)
  have hzi (v : ℝ≥0) : Integrable (Z v) μ := by
    change Integrable (fun ω => timeIntegralPrimitive (z ω) v) μ
    have hp : IsStronglyProgressive F (fun r ω => iteratedDeriv 2 f (X r ω) * q r ω) :=
      (vandermondeState_isStronglyProgressive hXa hXc hCont₂.measurable).mul hqp
    apply (integrable_const ((E:ℝ)*(C:ℝ)*(v:ℝ))).mono'
    · exact (((vandermondeTimePrimitive_adapted hp v).mono (F.le v)).aestronglyMeasurable).congr
        (ae_of_all _ fun ω => hPrim _ v ω)
    · exact ae_of_all _ fun ω => by
        rw [← hPrim (fun r ω => iteratedDeriv 2 f (X r ω) * q r ω) v ω]
        simpa only [vandermondeTimePrimitive,sub_zero,abs_of_nonneg v.coe_nonneg] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (v:ℝ)) (f := z ω)
            (fun r _ => by
              rw [norm_mul]
              exact mul_le_mul (hf'' _) (hNormQ ω r) (norm_nonneg _) E.coe_nonneg)
  have hSplit (v : ℝ≥0) (ω : Ω) : vandermondeTimePrimitive jp v ω = L v ω + (1/2 : ℝ)*Z v ω := by
    dsimp only [vandermondeTimePrimitive,L,Z,timeIntegralPrimitive]
    rw [← intervalIntegral.integral_of_le v.coe_nonneg, ← intervalIntegral.integral_of_le v.coe_nonneg,
      ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hLI ω 0 _) ((hZI ω 0 _).const_mul _)]
    apply intervalIntegral.integral_congr
    intro r _
    unfold jp l z β Q
    ring
  have hdynL : (∫ ω in U, (∫ r in Ioc (s:ℝ) (t:ℝ), l ω r) ∂μ) =
      (∫ ω in U, L t ω ∂μ) - ∫ ω in U, L s ω ∂μ := by
    rw [← integral_sub (hli t).integrableOn (hli s).integrableOn]
    exact integral_congr_ae (ae_of_all _ fun ω => (timeIntegralPrimitive_increment _ (hLI ω) _ _ hst).symm)
  have hdynZ : (∫ ω in U, (∫ r in Ioc (s:ℝ) (t:ℝ), z ω r) ∂μ) =
      (∫ ω in U, Z t ω ∂μ) - ∫ ω in U, Z s ω ∂μ := by
    rw [← integral_sub (hzi t).integrableOn (hzi s).integrableOn]
    exact integral_congr_ae (ae_of_all _ fun ω => (timeIntegralPrimitive_increment _ (hZI ω) _ _ hst).symm)
  change (∫ ω in U, f (X t ω) - f (X s ω) ∂μ) = _ at hDyn
  change _ = (∫ ω in U, (∫ r in Ioc (s:ℝ) (t:ℝ), l ω r) ∂μ) +
    (1/2 : ℝ)*(∫ ω in U, (∫ r in Ioc (s:ℝ) (t:ℝ), z ω r) ∂μ) at hDyn
  rw [integral_sub (hFi t).integrableOn (hFi s).integrableOn, hdynL, hdynZ] at hDyn
  have hRint (v : ℝ≥0) : (∫ ω in U, R v ω ∂μ) =
      (∫ ω in U, f (X v ω) ∂μ) - (∫ ω in U, f (X 0 ω) ∂μ) -
      (∫ ω in U, L v ω ∂μ) - (1/2 : ℝ)*(∫ ω in U, Z v ω ∂μ) := by
    unfold R
    have hPiece : (∫ ω in U, f (X v ω) - f (X 0 ω) - vandermondeTimePrimitive jp v ω ∂μ) =
        (∫ ω in U, f (X v ω) - f (X 0 ω) ∂μ) - ∫ ω in U, vandermondeTimePrimitive jp v ω ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub (((hFi v).sub (hFi 0)).integrableOn : IntegrableOn _ U μ) (hJi v).integrableOn
    rw [hPiece, integral_sub (hFi v).integrableOn (hFi 0).integrableOn]
    simp_rw [hSplit v]
    rw [integral_add (hli v).integrableOn ((hzi v).const_mul (1/2 : ℝ)).integrableOn,integral_const_mul]
    ring
  rw [hRint s,hRint t]
  linarith only [hDyn]

#print axioms boundedIntrinsicDrift_martingale

end ExactSolIPS
