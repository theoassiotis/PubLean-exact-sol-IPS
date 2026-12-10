import IntrinsicItoStieltjesConsumer
import IntrinsicTransformedMartingaleConsumer
import InterlacingDiffusions.Reflection.Restart
import InterlacingDiffusions.Stochastic.RegulatorAdapted

/-! The actual signed Stieltjes primitive restarts at any deterministic
time. This makes the intrinsic reflected Itô expectation usable on an
earlier-filtration event and preserves the underlying regulator measure. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- Change variables by the actual restart of the Stieltjes measure.
Both closed prefixes include the translated left endpoint. -/
theorem stieltjesPrimitive_restart_eq_setIntegral
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (f : ℝ≥0 → ℝ)
    (s r : ℝ≥0) :
    stieltjesPrimitive (restartStieltjes k hk s) (fun v => f (s+v)) r =
      ∫ t in Icc s (s+r), f t ∂k.measure := by
  let shift (t : ℝ≥0) := s+t
  have hEmb : MeasurableEmbedding shift :=
    ⟨fun _ _ h => add_left_cancel h, by dsimp only [shift]; fun_prop,
      fun _ h => measurableSet_add_nnreal_image s h⟩
  have hRange : range shift = Ici s := by
    ext t
    constructor
    · rintro ⟨v, rfl⟩
      change s ≤ s + v
      exact le_self_add
    · intro h
      exact ⟨t-s, add_tsub_cancel_of_le h⟩
  have hPre : shift ⁻¹' Icc s (s+r) = Icc 0 r := by
    ext t
    simp [shift]
  have hMap : (k.measure.comap shift).map shift = k.measure.restrict (Ici s) := by
    rw [hEmb.map_comap, hRange]
  rw [stieltjesPrimitive, restartStieltjes_measure]
  change (∫ t in Icc 0 r, f (shift t) ∂(k.measure.comap shift)) = _
  rw [← hPre, ← hEmb.setIntegral_map f, hMap, Measure.restrict_restrict measurableSet_Icc]
  have hSub : Icc s (s+r) ⊆ Ici s := fun _ ht => ht.1
  rw [inter_eq_left.mpr hSub]

/-- The difference of actual Stieltjes primitives is the shifted integral
against the restarted regulator. Continuity of the regulator removes the
left endpoint term. -/
theorem stieltjesPrimitive_restart_increment
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) {f : ℝ≥0 → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    stieltjesPrimitive k f t - stieltjesPrimitive k f s =
      stieltjesPrimitive (restartStieltjes k hk s) (fun r => f (s+r)) (t-s) := by
  have hAtom : k.measure {s} = 0 := by
    rw [← Icc_self, k.measure_Icc, hk.continuousAt.continuousWithinAt.leftLim_eq,
      sub_self, ENNReal.ofReal_zero]
  rw [stieltjesPrimitive_increment k hf hst le_rfl, stieltjesPrimitive_restart_eq_setIntegral,
    add_tsub_cancel_of_le hst, integral_Icc_eq_integral_Ioc' hAtom]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

/-- The actual signed weighted regulator is measurable at each observation
time, proved from its adapted finite sums and their pathwise limit. -/
theorem stronglyAdapted_signedStieltjesIntegral_of_continuous
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    (hkL : ∀ ω, Continuous (kL ω)) (hkU : ∀ ω, Continuous (kU ω))
    (hLc : ∀ ω, Continuous (fun t => L t ω)) (hLa : StronglyAdapted F L)
    (hK : StronglyAdapted F (fun t ω => kL ω t - kU ω t)) :
    StronglyAdapted F (signedStieltjesIntegral kL kU L) := by
  intro T
  let : MeasurableSpace Ω := F T
  apply stronglyMeasurable_of_tendsto atTop
    (fun n => stronglyMeasurable_signedStieltjesMeshSum_of_adapted F kL kU L hLa.adapted hK.adapted T n)
  apply tendsto_pi_nhds.mpr
  intro ω
  exact tendsto_uniformStieltjesNetSum (kL ω) (kU ω) (hkL ω) (hkU ω) (hLc ω).continuousOn

/-- The exact signed lower-minus-upper increment restarts in each of its two
actual Stieltjes measures. -/
theorem signedStieltjesIntegral_restart_increment
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω)
    (hKL : Continuous (kL ω)) (hKU : Continuous (kU ω))
    (hL : ContinuousOn (fun r => L r ω) (Icc 0 t)) :
    signedStieltjesIntegral kL kU L t ω - signedStieltjesIntegral kL kU L s ω =
      stieltjesPrimitive (restartStieltjes (kL ω) hKL s) (fun r => L (s+r) ω) (t-s) -
        stieltjesPrimitive (restartStieltjes (kU ω) hKU s) (fun r => L (s+r) ω) (t-s) := by
  have h₁ := stieltjesPrimitive_restart_increment (kL ω) hKL hst hL
  have h₂ := stieltjesPrimitive_restart_increment (kU ω) hKU hst hL
  change (stieltjesPrimitive (kL ω) (fun r => L r ω) t -
    stieltjesPrimitive (kU ω) (fun r => L r ω) t) -
    (stieltjesPrimitive (kL ω) (fun r => L r ω) s -
    stieltjesPrimitive (kU ω) (fun r => L r ω) s) = _
  linarith only [h₁, h₂]


variable [IsProbabilityMeasure μ] {X M A J : ℝ≥0 → Ω → ℝ}

/-- Bounded reflected Itô/Dynkin on an arbitrary earlier-event interval.
The original signed Stieltjes primitive is evaluated at the two exact
endpoints. -/
theorem boundedIntrinsicStieltjes_dynkin
    (hM : Martingale M F μ) (hComp : Martingale (fun u => M u * M u - A u) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    (hJa : StronglyAdapted F J)
    (B Bx : ℝ≥0)
    (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    (rate : Ω → ℝ → ℝ) (hA : ∀ᵐ ω ∂μ, ∀ t, A t ω = timeIntegralPrimitive (rate ω) t)
    (hi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (rate ω) volume u v)
    (C : ℝ≥0) (hcb : ∀ᵐ ω ∂μ, ∀ u, 0 ≤ rate ω u ∧ rate ω u ≤ (C : ℝ))
    (drift : Ω → ℝ → ℝ) (hJ : ∀ᵐ ω ∂μ, ∀ t, J t ω = timeIntegralPrimitive (drift ω) t)
    (hdi : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (drift ω) volume u v)
    (Dr : ℝ≥0) (hdb : ∀ᵐ ω ∂μ, ∀ u, ‖drift ω u‖ ≤ (Dr : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkLc : ∀ ω, Continuous (kL ω)) (hkUc : ∀ ω, Continuous (kU ω))
    (hKa : StronglyAdapted F (fun t ω => kL ω t - kU ω t))
    {initial : Ω → ℝ}
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = initial ω + ((J t ω + (kL ω t-kU ω t)) + M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ)) (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ))
    (s t : ℝ≥0) (hst : s ≤ t) (U : Set Ω) (hU : MeasurableSet[F s] U)
    (K : ℝ≥0) (hKb : ∀ᵐ ω ∂μ, (kL ω t-kL ω 0)+(kU ω t-kU ω 0) ≤ (K : ℝ)) :
    let R := signedStieltjesIntegral kL kU (fun r ω => deriv f (X r ω))
    (∫ ω in U, f (X t ω) - f (X s ω) ∂μ) =
      (∫ ω in U,
        (∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω) * drift ω r) +
        (R t ω - R s ω) ∂μ) +
      (1/2 : ℝ) * (∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ),
        iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r) ∂μ) := by
  intro R
  let G : Filtration ℝ≥0 mΩ :=
    ⟨fun r => F (s+r), fun _ _ hrs => F.mono (add_le_add_right hrs s), fun r => F.le (s+r)⟩
  let Y (r : ℝ≥0) := M (s+r)
  let V (r : ℝ≥0) := A (s+r) - A s
  let b (ω : Ω) (r : ℝ) := rate ω (r+(s:ℝ))
  have hG₀ : G 0 = F s := by change F (s+0) = F s; rw [add_zero]
  have reindex (Z : ℝ≥0 → Ω → ℝ) (hZ : Martingale Z F μ) :
      Martingale (fun r => Z (s+r)) G μ :=
    ⟨fun r => hZ.stronglyMeasurable (s+r), fun r q hrq =>
      hZ.condExp_ae_eq (add_le_add_right hrq s)⟩
  have hY : Martingale Y G μ := reindex _ hM
  have hAe : A s = M s * M s - (M s * M s - A s) := by funext ω; simp
  have hAm : StronglyMeasurable[G 0] (A s) := by
    rw [hG₀, hAe]
    exact ((hM.stronglyMeasurable s).mul (hM.stronglyMeasurable s)).sub (hComp.stronglyMeasurable s)
  have hAi : Integrable (A s) μ := by
    have h₂ : MemLp (M s) 2 μ := MemLp.of_bound
      ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable B (hMb.mono fun _ h => h s)
    rw [hAe]
    exact (h₂.integrable_mul h₂).sub (hComp.integrable s)
  have hConst : Martingale (fun _ : ℝ≥0 => A s) G μ := martingale_const_fun G μ hAm hAi
  have hVcomp : Martingale (fun r => Y r * Y r - V r) G μ := by
    have he : (fun r => Y r * Y r - V r) =
        (fun r => M (s+r) * M (s+r) - A (s+r)) + (fun _ : ℝ≥0 => A s) := by
      funext r ω
      change M (s+r) ω * M (s+r) ω - (A (s+r) ω - A s ω) =
        (M (s+r) ω * M (s+r) ω - A (s+r) ω) + A s ω
      ring
    rw [he]
    exact (reindex _ hComp).add hConst
  have hV : ∀ᵐ ω ∂μ, ∀ r, V r ω = timeIntegralPrimitive (b ω) r := by
    filter_upwards [hA, hi] with ω hω hiω r
    change A (s+r) ω - A s ω = _
    rw [hω, hω]
    exact timeIntegralPrimitive_shift _ hiω s r
  have hbI : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (b ω) volume u v :=
    hi.mono fun ω hω u v => (IntervalIntegrable.comp_add_right_iff (c := (s : ℝ))).2 (hω _ _)
  let Z (r : ℝ≥0) := X (s+r)
  let Q (r : ℝ≥0) := J (s+r) - J s
  let d (ω : Ω) (r : ℝ) := drift ω (r+(s:ℝ))
  let L₀ (ω : Ω) := restartStieltjes (kL ω) (hkLc ω) s
  let U₀ (ω : Ω) := restartStieltjes (kU ω) (hkUc ω) s
  have hZc : ∀ᵐ ω ∂μ, Continuous (fun r => Z r ω) :=
    hXc.mono fun _ h => h.comp (continuous_const.add continuous_id)
  have hQa : StronglyAdapted G Q := fun r =>
    (hJa (s+r)).sub ((hJa s).mono (F.mono le_self_add))
  have hK₀a : StronglyAdapted G (fun r ω => L₀ ω r - U₀ ω r) := by
    intro r
    change StronglyMeasurable[G r] (fun ω => L₀ ω r - U₀ ω r)
    have he : (fun ω => L₀ ω r - U₀ ω r) =
        (fun ω => (kL ω (s+r) - kU ω (s+r)) - (kL ω s - kU ω s)) := by
      funext ω
      simp only [L₀, U₀, restartStieltjes_apply]
      ring
    rw [he]
    exact (hKa (s+r)).sub ((hKa s).mono (F.mono le_self_add))
  have hZinit : ∀ᵐ ω ∂μ, ∀ r,
      Z r ω = (initial ω + J s ω + (kL ω s - kU ω s)) +
        ((Q r ω + (L₀ ω r - U₀ ω r)) + Y r ω) := by
    filter_upwards [hXJ] with ω h r
    change X (s+r) ω = _
    rw [h]
    simp only [Q, L₀, U₀, Y, Pi.sub_apply, restartStieltjes_apply]
    ring
  have hQdrift : ∀ᵐ ω ∂μ, ∀ r, Q r ω = timeIntegralPrimitive (d ω) r := by
    filter_upwards [hJ, hdi] with ω hω hiω r
    change J (s+r) ω - J s ω = _
    rw [hω, hω]
    exact timeIntegralPrimitive_shift _ hiω s r
  have hdI : ∀ᵐ ω ∂μ, ∀ u v, IntervalIntegrable (d ω) volume u v :=
    hdi.mono fun ω hω u v => (IntervalIntegrable.comp_add_right_iff (c := (s : ℝ))).2 (hω _ _)
  have hts : s+(t-s) = t := add_tsub_cancel_of_le hst
  have hKbound : ∀ᵐ ω ∂μ, (L₀ ω (t-s)-L₀ ω 0)+(U₀ ω (t-s)-U₀ ω 0) ≤ (K : ℝ) := by
    filter_upwards [hKb] with ω hω
    simp only [L₀, U₀, restartStieltjes_apply, hts, add_zero, sub_self, sub_zero]
    have hl := (kL ω).mono (show 0 ≤ s from zero_le)
    have hu := (kU ω).mono (show 0 ≤ s from zero_le)
    linarith only [hl, hu, hω]
  have hh := boundedIntrinsicStieltjes_dynkin_at_zero hY hVcomp
    (fun r => hXa (s+r)) hZc hQa B Bx
    (hMb.mono fun _ h r => h (s+r)) (hXb.mono fun _ h r => h (s+r))
    b hV hbI C (hcb.mono fun _ h r => h _) d hQdrift hdI Dr (hdb.mono fun _ h r => h _)
    L₀ U₀ (ae_of_all _ fun ω => continuous_restartStieltjes _ (hkLc ω) s)
    (ae_of_all _ fun ω => continuous_restartStieltjes _ (hkUc ω) s)
    hK₀a hZinit f hf D E hf' hf'' (t-s) U (hG₀.symm ▸ hU) K hKbound
  have hRateShift (ω : Ω) : (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ),
      iteratedDeriv 2 f (Z r.toNNReal ω) * b ω r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), iteratedDeriv 2 f (X r.toNNReal ω) * rate ω r := by
    simpa only [Z,b,hts] using setIntegral_shift_rate
      (fun r => iteratedDeriv 2 f (X r ω)) (rate ω) s (t-s)
  have hDriftShift (ω : Ω) : (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ),
      deriv f (Z r.toNNReal ω) * d ω r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω) * drift ω r := by
    simpa only [Z,d,hts] using setIntegral_shift_rate (fun r => deriv f (X r ω)) (drift ω) s (t-s)
  have hRegShift : (∫ ω in U,
      (∫ r in Ioc (0 : ℝ) ((t-s : ℝ≥0) : ℝ), deriv f (Z r.toNNReal ω) * d ω r) +
      ((∫ r in Icc (0 : ℝ≥0) (t-s), deriv f (Z r ω) ∂(L₀ ω).measure) -
        ∫ r in Icc (0 : ℝ≥0) (t-s), deriv f (Z r ω) ∂(U₀ ω).measure) ∂μ) =
      ∫ ω in U, (∫ r in Ioc (s : ℝ) (t : ℝ), deriv f (X r.toNNReal ω) * drift ω r) +
        (R t ω - R s ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hXc] with ω hc
    have hW : Continuous (fun r => deriv f (X r ω)) :=
      (hf.continuous_deriv (by norm_num)).comp hc
    have hPush := signedStieltjesIntegral_restart_increment kL kU
      (fun r ω => deriv f (X r ω)) hst ω (hkLc ω) (hkUc ω) hW.continuousOn
    change _ + (stieltjesPrimitive (L₀ ω) (fun r => deriv f (Z r ω)) (t-s) -
      stieltjesPrimitive (U₀ ω) (fun r => deriv f (Z r ω)) (t-s)) = _
    rw [hDriftShift ω, hPush]
  rw [hRegShift] at hh
  simpa only [Z, hts, add_zero, hRateShift] using hh


/-- The true transformed martingale for bounded reflected dynamics.
The drift and the actual signed weighted Stieltjes primitive are kept as
separate terms in the residual. -/
theorem boundedIntrinsicStieltjes_martingale
    (q b : ℝ≥0 → Ω → ℝ)
    (hqp : IsStronglyProgressive F q) (hbp : IsStronglyProgressive F b)
    (hqm : Measurable (uncurry q)) (hbm : Measurable (uncurry b))
    (C Dr : ℝ≥0)
    (hqb : ∀ t ω, 0 ≤ q t ω ∧ q t ω ≤ (C : ℝ))
    (hbb : ∀ t ω, ‖b t ω‖ ≤ (Dr : ℝ))
    (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω => M t ω * M t ω - vandermondeTimePrimitive q t ω) F μ)
    (hXa : StronglyAdapted F X) (hXc : ∀ ω, Continuous (fun t => X t ω))
    (B Bx : ℝ≥0) (hMb : ∀ᵐ ω ∂μ, ∀ t, ‖M t ω‖ ≤ (B : ℝ))
    (hXb : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω‖ ≤ (Bx : ℝ))
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkLc : ∀ ω, Continuous (kL ω)) (hkUc : ∀ ω, Continuous (kU ω))
    (hKa : StronglyAdapted F (fun t ω => kL ω t-kU ω t))
    (K : ℝ≥0) (hKb : ∀ᵐ ω ∂μ, ∀ t, (kL ω t-kL ω 0)+(kU ω t-kU ω 0) ≤ (K : ℝ))
    (hXJ : ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω +
      ((vandermondeTimePrimitive b t ω + (kL ω t-kU ω t)) + M t ω))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D E : ℝ≥0)
    (hf' : ∀ x, ‖deriv f x‖ ≤ (D : ℝ)) (hf'' : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (E : ℝ)) :
    let β := fun t ω => deriv f (X t ω) * b t ω +
      (1/2 : ℝ) * iteratedDeriv 2 f (X t ω) * q t ω
    let R := signedStieltjesIntegral kL kU (fun t ω => deriv f (X t ω))
    Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
      vandermondeTimePrimitive β t ω - R t ω) F μ := by
  intro β R
  let V (t : ℝ≥0) (ω : Ω) := f (X t ω) - f (X 0 ω) - vandermondeTimePrimitive β t ω - R t ω
  let w (r : ℝ≥0) (ω : Ω) := deriv f (X r ω)
  let v (r : ℝ≥0) (ω : Ω) := iteratedDeriv 2 f (X r ω)
  let d (r : ℝ≥0) (ω : Ω) := w r ω * b r ω
  let a (r : ℝ≥0) (ω : Ω) := v r ω * q r ω
  have hw : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hv : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hW (ω : Ω) : Continuous (fun r => w r ω) := hw.comp (hXc ω)
  have hRa : StronglyAdapted F R := stronglyAdapted_signedStieltjesIntegral_of_continuous
    kL kU w hkLc hkUc hW (fun r => hw.comp_stronglyMeasurable (hXa r)) hKa
  have hβa := vandermondeTimePrimitive_adapted (integralGenerator_isStronglyProgressive hXa hXc
    hqp hbp f hf)
  have hF (t : ℝ≥0) : StronglyMeasurable[F t] (fun ω => f (X t ω)) :=
    hf.continuous.comp_stronglyMeasurable (hXa t)
  have hVa : StronglyAdapted F V := fun t =>
    (((hF t).sub ((hF 0).mono (F.mono zero_le))).sub (hβa t)).sub (hRa t)
  have hqNorm (r : ℝ≥0) (ω : Ω) : ‖q r ω‖ ≤ (C : ℝ) := by
    rw [Real.norm_of_nonneg (hqb r ω).1]
    exact (hqb r ω).2
  have hXm : Measurable (uncurry X) := measurable_uncurry_of_continuous_of_measurable hXc
    (fun t => ((hXa t).mono (F.le t)).measurable)
  have hdM : Measurable (uncurry d) := (hw.measurable.comp hXm).mul hbm
  have haM : Measurable (uncurry a) := (hv.measurable.comp hXm).mul hqm
  have hdB (r : ℝ≥0) (ω : Ω) : ‖d r ω‖ ≤ (D * Dr : ℝ≥0) := by
    exact (norm_mul (w r ω) (b r ω)).le.trans
      (mul_le_mul (hf' _) (hbb r ω) (norm_nonneg _) D.coe_nonneg)
  have haB (r : ℝ≥0) (ω : Ω) : ‖a r ω‖ ≤ (E * C : ℝ≥0) := by
    exact (norm_mul (v r ω) (q r ω)).le.trans
      (mul_le_mul (hf'' _) (hqNorm r ω) (norm_nonneg _) E.coe_nonneg)
  have hSlice (g : ℝ≥0 → Ω → ℝ) (hgm : Measurable (uncurry g)) (H : ℝ≥0)
      (hgB : ∀ r ω, ‖g r ω‖ ≤ (H : ℝ)) (ω : Ω) (s t : ℝ) :
      IntervalIntegrable (fun r => g r.toNNReal ω) volume s t := by
    have hm := hgm.comp (measurable_real_toNNReal.prodMk (measurable_const (a := ω)))
    exact (intervalIntegrable_const (c := (H : ℝ))).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa only [Real.norm_of_nonneg H.coe_nonneg] using hgB r.toNNReal ω)
  have hPrim (g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
      vandermondeTimePrimitive g t ω = timeIntegralPrimitive (fun r => g r.toNNReal ω) t :=
    intervalIntegral.integral_of_le t.coe_nonneg
  have hPrimInt (g : ℝ≥0 → Ω → ℝ) (hgP : IsStronglyProgressive F g) (H : ℝ≥0)
      (hgB : ∀ r ω, ‖g r ω‖ ≤ (H : ℝ)) (t : ℝ≥0) :
      Integrable (vandermondeTimePrimitive g t) μ := by
    apply Integrable.of_bound
      (((vandermondeTimePrimitive_adapted hgP t).mono (F.le t)).aestronglyMeasurable)
      ((H : ℝ)*(t:ℝ))
    filter_upwards with ω
    simpa only [vandermondeTimePrimitive, sub_zero, abs_of_nonneg t.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun r => g r.toNNReal ω) (fun r _ => hgB r.toNNReal ω)
  have hLI := hPrimInt d ((vandermondeState_isStronglyProgressive hXa hXc hw.measurable).mul hbp)
    (D * Dr) hdB
  have hAI := hPrimInt a ((vandermondeState_isStronglyProgressive hXa hXc hv.measurable).mul hqp)
    (E * C) haB
  have hSplit (t : ℝ≥0) (ω : Ω) :
      vandermondeTimePrimitive β t ω =
        vandermondeTimePrimitive d t ω + (1/2 : ℝ) * vandermondeTimePrimitive a t ω := by
    simp only [hPrim, timeIntegralPrimitive]
    simp only [← intervalIntegral.integral_of_le t.coe_nonneg, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hSlice d hdM _ hdB ω 0 _)
      ((hSlice a haM _ haB ω 0 _).const_mul _)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [β, d, a, w, v]
    ring
  have hFi (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) μ := by
    obtain ⟨H, hH⟩ := (isCompact_Icc : IsCompact (Icc (-(Bx : ℝ)) (Bx : ℝ))).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    apply Integrable.of_bound (((hF t).mono (F.le t)).aestronglyMeasurable) H
    filter_upwards [hXb] with ω hh
    exact hH _ (abs_le.mp (by simpa only [Real.norm_eq_abs] using hh t))
  have hRi (t : ℝ≥0) : Integrable (R t) μ := by
    apply Integrable.of_bound (((hRa t).mono (F.le t)).aestronglyMeasurable) ((D : ℝ)*(K : ℝ))
    filter_upwards [hKb] with ω hBω
    have hOne (k : StieltjesFunction ℝ≥0) : ‖stieltjesPrimitive k (fun r => w r ω) t‖ ≤
        (D : ℝ) * (k t - k 0) := by
      have h := norm_stieltjesPrimitive_increment_le k (hW ω).continuousOn (zero_le : 0 ≤ t)
        le_rfl (fun r _ => hf' (X r ω))
      simpa only [stieltjesPrimitive_zero, sub_zero] using h
    change ‖stieltjesPrimitive (kL ω) (fun r => w r ω) t -
      stieltjesPrimitive (kU ω) (fun r => w r ω) t‖ ≤ _
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hOne (kL ω)) (hOne (kU ω))
      _ = (D : ℝ) * ((kL ω t-kL ω 0)+(kU ω t-kU ω 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBω t) D.coe_nonneg
  have hVi (t : ℝ≥0) : Integrable (V t) μ := by
    have hgen : Integrable (vandermondeTimePrimitive β t) μ := by
      apply ((hLI t).add ((hAI t).const_mul (1/2 : ℝ))).congr
      exact ae_of_all _ fun ω => (hSplit t ω).symm
    exact (((hFi t).sub (hFi 0)).sub hgen).sub (hRi t)
  refine ⟨hVa, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hVi t)
    (fun _ _ _ => (hVi s).integrableOn) ?_ (hVa s).aestronglyMeasurable).symm⟩
  intro U hU _
  have hDyn := boundedIntrinsicStieltjes_dynkin hM hComp hXa (ae_of_all _ hXc)
    (vandermondeTimePrimitive_adapted hbp) B Bx hMb hXb (fun ω r => q r.toNNReal ω)
    (ae_of_all _ fun ω r => hPrim q r ω)
    (ae_of_all _ fun ω s t => hSlice q hqm C hqNorm ω s t) C
    (ae_of_all _ fun ω r => hqb r.toNNReal ω) (fun ω r => b r.toNNReal ω)
    (ae_of_all _ fun ω r => hPrim b r ω)
    (ae_of_all _ fun ω s t => hSlice b hbm Dr hbb ω s t) Dr
    (ae_of_all _ fun ω r => hbb r.toNNReal ω) kL kU hkLc hkUc hKa hXJ f hf D E hf' hf''
    s t hst U hU K (hKb.mono fun _ h => h t)
  let D₀ (ω : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), d r.toNNReal ω
  let Q₀ (ω : Ω) := ∫ r in Ioc (s : ℝ) (t : ℝ), a r.toNNReal ω
  have hInc (g : ℝ≥0 → Ω → ℝ) (hgm : Measurable (uncurry g)) (H : ℝ≥0)
      (hgB : ∀ r ω, ‖g r ω‖ ≤ (H : ℝ)) (ω : Ω) :
      vandermondeTimePrimitive g t ω - vandermondeTimePrimitive g s ω =
        ∫ r in Ioc (s : ℝ) (t : ℝ), g r.toNNReal ω := by
    rw [hPrim g t ω, hPrim g s ω]
    exact timeIntegralPrimitive_increment _ (hSlice g hgm H hgB ω) s t hst
  have hDInc (ω : Ω) := hInc d hdM (D * Dr) hdB ω
  have hQInc (ω : Ω) := hInc a haM (E * C) haB ω
  have hDI : Integrable D₀ μ := ((hLI t).sub (hLI s)).congr (ae_of_all _ hDInc)
  have hQI : Integrable Q₀ μ := ((hAI t).sub (hAI s)).congr (ae_of_all _ hQInc)
  have hDec : (fun ω => V t ω - V s ω) = fun ω => f (X t ω) - f (X s ω) -
      (D₀ ω + (R t ω - R s ω)) - (1/2 : ℝ) * Q₀ ω := by
    funext ω
    dsimp only [V, D₀, Q₀]
    rw [hSplit t ω, hSplit s ω, ← hDInc ω, ← hQInc ω]
    ring
  have hPiece : (∫ ω in U, V t ω - V s ω ∂μ) = 0 := by
    change (∫ ω in U, (fun ω => V t ω - V s ω) ω ∂μ) = 0
    rw [hDec]
    change (∫ ω in U, (((fun ω => f (X t ω)) - (fun ω => f (X s ω))) -
      (D₀ + (R t - R s))) ω - (1/2 : ℝ) * Q₀ ω ∂μ) = 0
    rw [integral_sub
      (((hFi t).sub (hFi s)).sub (hDI.add ((hRi t).sub (hRi s)))).integrableOn
      (hQI.const_mul (1/2 : ℝ)).integrableOn]
    have hFirst :
        (∫ ω in U, f (X t ω) - f (X s ω) - (D₀ ω + (R t ω - R s ω)) ∂μ) =
          (∫ ω in U, f (X t ω) - f (X s ω) ∂μ) -
            ∫ ω in U, D₀ ω + (R t ω - R s ω) ∂μ := by
      simpa only [Pi.sub_apply, Pi.add_apply] using integral_sub (μ := μ.restrict U)
        ((hFi t).sub (hFi s)).integrableOn (hDI.add ((hRi t).sub (hRi s))).integrableOn
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hFirst, integral_const_mul]
    change (∫ ω in U, f (X t ω) - f (X s ω) ∂μ) =
      (∫ ω in U, D₀ ω + (R t ω - R s ω) ∂μ) + (1/2 : ℝ) * ∫ ω in U, Q₀ ω ∂μ at hDyn
    rw [hDyn]
    ring
  have hVdiff : (∫ ω in U, V t ω - V s ω ∂μ) =
      (∫ ω in U, V t ω ∂μ) - ∫ ω in U, V s ω ∂μ :=
    integral_sub (hVi t).integrableOn (hVi s).integrableOn
  rw [hVdiff, sub_eq_zero] at hPiece
  exact hPiece.symm

#print axioms stieltjesPrimitive_restart_increment
#print axioms stronglyAdapted_signedStieltjesIntegral_of_continuous
#print axioms signedStieltjesIntegral_restart_increment
#print axioms boundedIntrinsicStieltjes_dynkin
#print axioms boundedIntrinsicStieltjes_martingale

end ExactSolIPS
