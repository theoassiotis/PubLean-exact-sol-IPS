import IntrinsicItoMartingaleConsumer
import LocalMartingaleTransportConsumer

/-! Intrinsic generator identities before applying the Gaussian
characteristic-function uniqueness step. -/

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

theorem timeIntegralPrimitive_shift
    (a : ℝ → ℝ) (hi : ∀ u v, IntervalIntegrable a volume u v)
    (s t : ℝ≥0) :
    timeIntegralPrimitive a (s+t) - timeIntegralPrimitive a s =
      timeIntegralPrimitive (fun r => a (r+(s : ℝ))) t := by
  rw [timeIntegralPrimitive_increment a hi s (s+t) le_self_add]
  unfold timeIntegralPrimitive
  rw [← intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (show (0:ℝ)+(s:ℝ) ≤ (t:ℝ)+(s:ℝ) from
      add_le_add_left t.coe_nonneg _)]
  simp [NNReal.coe_add, add_comm (t : ℝ) (s : ℝ)]

theorem setIntegral_shift_rate
    (v : ℝ≥0 → ℝ) (a : ℝ → ℝ) (s t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), v (s+r.toNNReal) * a (r+(s : ℝ))) =
      ∫ r in Ioc (s : ℝ) ((s+t : ℝ≥0) : ℝ), v r.toNNReal * a r := by
  have he : (∫ r in Ioc (0 : ℝ) (t : ℝ), v (s+r.toNNReal) * a (r+(s : ℝ))) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), v (r+(s : ℝ)).toNNReal * a (r+(s : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change v (s+r.toNNReal) * a (r+(s : ℝ)) = v (r+(s : ℝ)).toNNReal * a (r+(s : ℝ))
    rw [Real.toNNReal_add hr.1.le s.coe_nonneg, Real.toNNReal_coe, add_comm s r.toNNReal]
  rw [he, ← intervalIntegral.integral_of_le t.coe_nonneg]
  change (∫ r in (0 : ℝ)..(t : ℝ), (fun w : ℝ => v w.toNNReal * a w) (r+(s : ℝ))) = _
  have hshift : (∫ r in (0 : ℝ)..(t : ℝ), (fun w : ℝ => v w.toNNReal * a w) (r+(s : ℝ))) =
      ∫ r in ((0 : ℝ)+(s : ℝ))..((t : ℝ)+(s : ℝ)), v r.toNNReal * a r :=
    intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (t : ℝ))
      (fun w : ℝ => v w.toNNReal * a w) (s : ℝ)
  rw [hshift, intervalIntegral.integral_of_le (add_le_add_left t.coe_nonneg (s : ℝ))]
  simp [NNReal.coe_add, add_comm (t : ℝ) (s : ℝ)]

/-- The bounded intrinsic C² identity holds after an arbitrary deterministic
time shift, on every event measurable at the start of the interval. -/
theorem boundedIntrinsicMartingale_dynkin
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hMc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    (B : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (rate : Ω → ℝ → ℝ)
    (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ))
    (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) (U : Set Ω) (hU : MeasurableSet[F s] U) :
    (∫ ω in U, f (M t ω) - f (M s ω) ∂μ) =
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ),
        iteratedDeriv 2 f (M r.toNNReal ω) * rate ω r) ∂μ) := by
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
  have hh := boundedIntrinsicMartingale_dynkin_at_zero hY hQ
    (hMc.mono fun _ hc => hc.comp (continuous_const.add continuous_id))
    B (hMb.mono fun _ h r => h (s+r)) b hV hbI C (hcb.mono fun _ h r => h _) f hf D E hf' hf''
    (t-s) U (hG₀.symm ▸ hU)
  have hts : s+(t-s) = t := add_tsub_cancel_of_le hst
  have he (ω : Ω) : (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ),
      iteratedDeriv 2 f (Y r.toNNReal ω) * b ω r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (M r.toNNReal ω) * rate ω r := by
    simpa only [Y,b,hts] using setIntegral_shift_rate
      (fun r => iteratedDeriv 2 f (M r ω)) (rate ω) s (t-s)
  simpa only [Y,hts,add_zero,he] using hh

#print axioms boundedIntrinsicMartingale_dynkin

end ExactSolIPS
