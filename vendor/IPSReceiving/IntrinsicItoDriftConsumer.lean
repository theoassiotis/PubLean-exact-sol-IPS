import IntrinsicItoFiniteVariationConsumer
import IntrinsicLevyDynkinConsumer

/-! The bounded intrinsic generator identity with its actual Lebesgue
drift primitive, on every earlier-event interval. -/

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {X M A J : ℝ≥0 → Ω → ℝ}

theorem boundedIntrinsicDrift_dynkin_at_zero
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (J t ω + M t ω))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (drift : Ω → ℝ → ℝ)
    (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = timeIntegralPrimitive (drift ω) t)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (drift ω) volume u v)
    (Dr : ℝ≥0) (hdb : ∀ᵐ ω ∂μ, ∀ u, ‖drift ω u‖ ≤ (Dr : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (T : ℝ≥0) (U : Set Ω) (hU : MeasurableSet[F 0] U) :
    (∫ ω in U, f (X T ω) - f (X 0 ω) ∂μ) =
      (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * drift ω r) ∂μ) +
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ) := by
  have hVb (n : ℕ) : ∀ᵐ ω ∂μ, (∑ j ∈ Finset.range (n+1),
      |J (uniformItoTime T n (j+1)) ω - J (uniformItoTime T n j) ω|) ≤ ((Dr*T : ℝ≥0) : ℝ) := by
    filter_upwards [hJ,hdi,hdb] with ω hj hi hb
    simpa only [hj,NNReal.coe_mul] using boundedRate_meshVariation_le (drift ω) hi Dr hb T n
  have hVc : ∀ᵐ ω ∂μ, Tendsto (fun n => brownianQuadraticSum J
      (uniformItoTime T n) (n+1) ω) atTop (𝓝 0) := by
    filter_upwards [hJ,hdi] with ω hj hi
    simpa only [brownianQuadraticSum,hj] using timeIntegralPrimitive_uniform_quadratic_tendsto
      (drift ω) hi T
  have hCont : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hLinear := setIntegral_uniformWeightedPrimitive_tendsto drift J (fun r ω => deriv f (X r ω))
    hJ hdi Dr D hdb (hXc.mono fun _ h => hCont.comp h) (ae_of_all _ fun _ _ => hf' _)
    (fun t => ((hJa t).mono (F.le t)).aestronglyMeasurable)
    (fun t => (hCont.comp_stronglyMeasurable ((hXa t).mono (F.le t))).aestronglyMeasurable) T U
  exact boundedIntrinsicFiniteVariation_dynkin_at_zero hM hComp hXa hXc hJa B Bx hMb hXb
    hXJ rate hA hi C hcb f hf D E hf' hf'' T U hU _ hVb hVc _ hLinear

/-- This is the stopped scalar C² Dynkin formula before any representation as
a stochastic integral against Brownian motion. -/
theorem boundedIntrinsicDrift_dynkin
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + (J t ω + M t ω))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (drift : Ω → ℝ → ℝ)
    (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = timeIntegralPrimitive (drift ω) t)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (drift ω) volume u v)
    (Dr : ℝ≥0) (hdb : ∀ᵐ ω ∂μ, ∀ u, ‖drift ω u‖ ≤ (Dr : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) (U : Set Ω) (hU : MeasurableSet[F s] U) :
    (∫ ω in U, f (X t ω) - f (X s ω) ∂μ) =
      (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω) * drift ω r) ∂μ) +
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ) := by
  let G : Filtration ℝ≥0 mΩ :=
    ⟨fun r => F (s+r), fun _ _ hrs => F.mono (add_le_add_right hrs s), fun r => F.le (s+r)⟩
  let Y (r : ℝ≥0) := M (s+r)
  let V (r : ℝ≥0) := A (s+r) - A s
  let b (ω : Ω) (r : ℝ) := rate ω (r+(s:ℝ))
  have reindex (Z : ℝ≥0 → Ω → ℝ) (hZ : Martingale Z F μ) :
      Martingale (fun r => Z (s+r)) G μ :=
    ⟨fun r => hZ.stronglyMeasurable (s+r), fun r q hrq =>
      hZ.condExp_ae_eq (add_le_add_right hrq s)⟩
  have hY : Martingale Y G μ := reindex M hM
  have hAe : A s = M s * M s - (M s * M s - A s) := by funext ω; simp
  have hG₀ : G 0 = F s := by change F (s+0) = F s; rw [add_zero]
  have hAm : StronglyMeasurable[G 0] (A s) := by
    rw [hG₀,hAe]
    exact ((hM.stronglyMeasurable s).mul (hM.stronglyMeasurable s)).sub (hComp.stronglyMeasurable s)
  have hAi : Integrable (A s) μ := by
    have h₂ : MemLp (M s) 2 μ := MemLp.of_bound
      ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable B (hMb.mono fun _ h => h s)
    rw [hAe]
    exact (h₂.integrable_mul h₂).sub (hComp.integrable s)
  have hConst : Martingale (fun _ : ℝ≥0 => A s) G μ := martingale_const_fun G μ hAm hAi
  have hQ : Martingale (fun r => Y r * Y r - V r) G μ := by
    have he : (fun r => Y r * Y r - V r) =
        (fun r => M (s+r) * M (s+r) - A (s+r)) + (fun _ : ℝ≥0 => A s) := by
      funext r ω
      change M (s+r) ω * M (s+r) ω - (A (s+r) ω - A s ω) =
        (M (s+r) ω * M (s+r) ω - A (s+r) ω) + A s ω
      ring
    rw [he]
    exact (reindex _ hComp).add hConst
  have hV : ∀ᵐ ω ∂μ, ∀ r, V r ω = timeIntegralPrimitive (b ω) r := by
    filter_upwards [hA,hi] with ω hω hiω r
    change A (s+r) ω - A s ω = _
    rw [hω,hω]
    exact timeIntegralPrimitive_shift _ hiω s r
  have hbI : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (b ω) volume u v :=
    hi.mono fun ω hω u v => (IntervalIntegrable.comp_add_right_iff (c := (s : ℝ))).2 (hω _ _)
  let Z (r : ℝ≥0) := X (s+r)
  let Q (r : ℝ≥0) := J (s+r) - J s
  let d (ω : Ω) (r : ℝ) := drift ω (r+(s:ℝ))
  have hZa : StronglyAdapted G Z := fun r => hXa (s+r)
  have hZc : ∀ᵐ ω ∂μ, Continuous (fun r => Z r ω) :=
    hXc.mono fun _ h => h.comp (continuous_const.add continuous_id)
  have hQa : StronglyAdapted G Q := fun r =>
    (hJa (s+r)).sub ((hJa s).mono (F.mono le_self_add))
  have hQinit : ∀ᵐ ω ∂μ, ∀ r, Z r ω = (initial ω + J s ω) + (Q r ω + Y r ω) := by
    filter_upwards [hXJ] with ω h r
    change X (s + r) ω = initial ω + J s ω + (J (s + r) ω - J s ω + M (s + r) ω)
    rw [h]
    ring
  have hQdrift : ∀ᵐ ω ∂μ, ∀ r, Q r ω = timeIntegralPrimitive (d ω) r := by
    filter_upwards [hJ,hdi] with ω hω hiω r
    change J (s+r) ω - J s ω = _
    rw [hω,hω]
    exact timeIntegralPrimitive_shift _ hiω s r
  have hdI : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (d ω) volume u v :=
    hdi.mono fun ω hω u v => (IntervalIntegrable.comp_add_right_iff (c := (s : ℝ))).2 (hω _ _)
  have hdb' : ∀ᵐ ω ∂μ, ∀ r, ‖d ω r‖ ≤ (Dr : ℝ) := hdb.mono fun _ h r => h _
  have hh := boundedIntrinsicDrift_dynkin_at_zero hY hQ hZa hZc hQa
    B Bx (hMb.mono fun _ h r => h (s+r)) (hXb.mono fun _ h r => h (s+r)) hQinit
    b hV hbI C (hcb.mono fun _ h r => h _) d hQdrift hdI Dr hdb' f hf D E hf' hf''
    (t-s) U (hG₀.symm ▸ hU)
  have hts : s+(t-s) = t := add_tsub_cancel_of_le hst
  have he (ω : Ω) : (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ),
      iteratedDeriv 2 f (Z r.toNNReal ω) * b ω r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r := by
    simpa only [Z,b,hts] using setIntegral_shift_rate
      (fun r => iteratedDeriv 2 f (X r ω)) (rate ω) s (t-s)
  have he' (ω : Ω) : (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ),
      deriv f (Z r.toNNReal ω) * d ω r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω) * drift ω r := by
    simpa only [Z,d,hts] using setIntegral_shift_rate (fun r => deriv f (X r ω)) (drift ω) s (t-s)
  simpa only [Z,hts,add_zero,he,he'] using hh

#print axioms boundedIntrinsicDrift_dynkin

end ExactSolIPS
