import IntrinsicReflectedEndpointsConsumer
import IntrinsicReflectedLampertiStoppedConsumer
import IntrinsicStieltjesShiftConsumer
import IntrinsicLevyVectorConsumer

/-! Globalization of the intrinsic reflected Lamperti residual on a common
exhaustion. The stopped mixed products retain their literal diagonal clock. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Reflection InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ}

/-- The additive residual inherits its adaptation and continuity from the
physical path and its two actual signed Stieltjes regulators. -/
theorem reflectedLampertiResidual_stronglyAdapted_continuous
    {I : Set ℝ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c ∈ I) {X : ℝ≥0 → Ω → ℝ} (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (X · ω)) (hXI : ∀ ω t, X t ω ∈ I)
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hKc : ∀ ω, Continuous (kL ω) ∧ Continuous (kU ω))
    (hKa : StronglyAdapted F (fun t ω => kL ω t - kU ω t)) :
    StronglyAdapted F (reflectedLampertiResidual a b c X kL kU) ∧
      ∀ ω, Continuous (reflectedLampertiResidual a b c X kL kU · ω) := by
  classical
  let φ := scalarLampertiPrimitive a c
  let β := scalarDiffusionGenerator a b φ
  let w (t : ℝ≥0) (ω : Ω) := deriv φ (X t ω)
  have hProgressive (g : ℝ → ℝ) (hg : ContinuousOn g I) :
      IsStronglyProgressive F (fun t ω => g (X t ω)) := by
    have hm : Measurable (I.indicator g) :=
      hg.measurable_piecewise continuous_const.continuousOn R.isOpen.measurableSet
    have he : (fun t ω => g (X t ω)) = fun t ω => I.indicator g (X t ω) := by
      funext t ω
      exact (indicator_of_mem (hXI ω t) _).symm
    rw [he]
    exact vandermondeState_isStronglyProgressive hXa hXc hm
  have hφc : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hβc : ContinuousOn β I := R.lamperti_generator_continuousOn hc
  have hdc (z : ℝ) (hz : z ∈ I) : deriv φ z = scalarLampertiSlope a z :=
    (R.hasDerivAt_lampertiPrimitive hc hz).deriv
  have hwEq : w = fun t ω => scalarLampertiSlope a (X t ω) := by
    funext t ω
    exact hdc _ (hXI ω t)
  have hwc (ω : Ω) : Continuous (w · ω) := by
    rw [hwEq]
    exact R.lampertiSlope_contDiffOn.continuousOn.comp_continuous (hXc ω) (hXI ω)
  have hwa : StronglyAdapted F w := by
    rw [hwEq]
    exact (hProgressive _ R.lampertiSlope_contDiffOn.continuousOn).stronglyAdapted
  have hφa := (hProgressive _ hφc).stronglyAdapted
  have hβa := vandermondeTimePrimitive_adapted (hProgressive _ hβc)
  have hKa' := stronglyAdapted_signedStieltjesIntegral_of_continuous kL kU w
    (fun ω => (hKc ω).1) (fun ω => (hKc ω).2) hwc hwa hKa
  refine ⟨fun t => ?_, fun ω => ?_⟩
  · exact (((hφa t).sub ((hφa 0).mono (F.mono bot_le))).sub (hβa t)).sub (hKa' t)
  · have hβX : Continuous (fun t => β (X t ω)) :=
      hβc.comp_continuous (hXc ω) (hXI ω)
    exact (((hφc.comp_continuous (hXc ω) (hXI ω)).sub continuous_const).sub
      (vandermondeTimePrimitive_continuous (fun t =>
        (hβX.comp continuous_real_toNNReal).intervalIntegrable 0 ↑t))).sub
      (continuous_stieltjesNetPrimitive (kL ω) (kU ω) (hKc ω).1 (hKc ω).2 (hwc ω))

/-- A common cofinal sequence with bounded stopped residual martingales and
exact mixed compensated products suffices for the Gaussian characteristic law. -/
theorem intrinsicReflected_lamperti_gaussianIncrementCharacteristic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Set ℝ} {a : ℝ → ℝ} {b : ι → ℝ → ℝ}
    (R : ∀ i, ScalarDiffusionRegularOn a (b i) I) {c : ℝ} (hc : c ∈ I)
    (X : ι → ℝ≥0 → Ω → ℝ) (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hXa : ∀ i, StronglyAdapted F (X i)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hXI : ∀ i ω t, X i t ω ∈ I)
    (hKc : ∀ i ω, Continuous (kL i ω) ∧ Continuous (kU i ω))
    (hKa : ∀ i, StronglyAdapted F (fun t ω => kL i ω t - kU i ω t))
    (hNull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[F 0] S)
    (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hτCofinal : ∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧ ∀ t, ∃ n, t < τ n ω)
    (hStopped : ∀ n,
      let U (i : ι) := reflectedLampertiResidual a (b i) c (X i) (kL i) (kU i)
      (∀ i, Martingale (finiteStoppedReal (U i) (τ n)) F μ) ∧
      ∀ i j, Martingale (fun t ω => finiteStoppedReal (U i) (τ n) t ω *
        finiteStoppedReal (U j) (τ n) t ω -
        if i = j then ((min t (τ n ω) : ℝ≥0) : ℝ) else 0) F μ) :
    let V (t : ℝ≥0) (ω : Ω) (i : ι) := reflectedLampertiResidual a (b i) c (X i) (kL i) (kU i) t ω
    StronglyAdapted F V ∧ (V 0 =ᵐ[μ] 0) ∧ (∀ᵐ ω ∂μ, Continuous (V · ω)) ∧
      HasGaussianIncrementCharacteristic V F μ := by
  intro V
  have hReg (i : ι) := reflectedLampertiResidual_stronglyAdapted_continuous (R i) hc
    (hXa i) (hXc i) (hXI i) (kL i) (kU i) (hKc i) (hKa i)
  have hVa : StronglyAdapted F V := by
    intro t
    let : MeasurableSpace Ω := F t
    exact (Measurable.of_eval (fun i => ((hReg i).1 t).measurable) :
      Measurable (V t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂μ, Continuous (V · ω) :=
    ae_of_all _ fun ω => continuous_pi fun i => (hReg i).2 ω
  have hV0 : V 0 =ᵐ[μ] 0 := ae_of_all _ fun ω => by
    funext i
    simp [V,reflectedLampertiResidual,vandermondeTimePrimitive]
  have hτCofinal' : ∀ᵐ ω ∂μ, Monotone (fun n => (τ n ω : WithTop ℝ≥0)) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) < (τ n ω : WithTop ℝ≥0) :=
    hτCofinal.mono fun ω h => ⟨fun _ _ hn => WithTop.coe_le_coe.mpr (h.1 hn),
      fun t => let ⟨n, hn⟩ := h.2 t; ⟨n, WithTop.coe_lt_coe.mpr hn⟩⟩
  have hV (i : ι) : IsLocalMartingale μ F (fun t ω => V t ω i) := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0), hτ, hτCofinal', fun n => ?_⟩
    exact finiteStoppedReal_eq _ _ ▸ (hStopped n).1 i
  have hComp (i j : ι) : IsLocalMartingale μ F
      (fun t ω => V t ω i * V t ω j - if i = j then (t : ℝ) else 0) := by
    refine ⟨fun n ω => (τ n ω : WithTop ℝ≥0), hτ, hτCofinal', fun n => ?_⟩
    rw [← finiteStoppedReal_eq]
    exact (hStopped n).2 i j
  exact ⟨hVa, hV0, hVc, intrinsicVector_gaussianIncrementCharacteristic_of_constantBracket
    V hV hVa hVc hV0 hComp hNull⟩

/-- Turn the normalized residual on the repaired original trajectories into
the exact completed-basis driver for either reflected theorem. The two
repairs must agree with the original path and the original half-local time
on a single conull event. -/
theorem HasCompletedReflectedLampertiDriver.of_stopped_martingales
    {n : ℕ} {J : Interval} {C : Coefficients} (h : Standing J C (n+1))
    (d : Direction) (x : Fin (n+1) → ℝ) (P : Process Ω (n+1))
    {c : ℝ} (hc : c ∈ J.carrier) :
    let Q := P.onCompletedNullAugmentation
    ∀ (X : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ)
    (kL kU : Fin (n+1) → NullMeasurableSpace Ω P.law → StieltjesFunction ℝ≥0)
    (localTime : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ),
    (∀ i, StronglyAdapted Q.filtration (X i)) →
    (∀ i ω, Continuous (X i · ω)) → (∀ i ω t, X i t ω ∈ J.carrier) →
    (∀ i ω, Continuous (kL i ω) ∧ Continuous (kU i ω)) →
    (∀ i, StronglyAdapted Q.filtration (fun t ω => kL i ω t - kU i ω t)) →
    (∀ᵐ ω ∂Q.law, Q.path 0 ω = x ∧ (∀ t, d.chamber J (Q.path t ω)) ∧
      ∀ i, localTime i 0 ω = 0 ∧ Continuous (fun t => localTime i t ω) ∧
        Monotone (fun t => localTime i t ω) ∧ (i.val = 0 → ∀ t, localTime i t ω = 0) ∧
        ∀ j : Fin (n+1), j.val + 1 = i.val → ∀ s t, s ≤ t →
          (∀ r ∈ Icc s t, Q.path r ω i ≠ Q.path r ω j) → localTime i t ω = localTime i s ω) →
    (∀ᵐ ω ∂Q.law, ∀ i t, X i t ω = Q.path t ω i) →
    (∀ᵐ ω ∂Q.law, ∀ i,
      kL i ω = (match d with | .up => physicalPushOfLocalTime localTime i ω | .down => 0) ∧
      kU i ω = (match d with | .up => 0 | .down => physicalPushOfLocalTime localTime i ω)) →
    ∀ τ : ℕ → NullMeasurableSpace Ω P.law → ℝ≥0,
    (∀ m, IsStoppingTime Q.filtration (fun ω => (τ m ω : WithTop ℝ≥0))) →
    (∀ᵐ ω ∂Q.law, Monotone (fun m => τ m ω) ∧ ∀ t, ∃ m, t < τ m ω) →
    (∀ m,
      let U (i : Fin (n+1)) := reflectedLampertiResidual C.a
        (C.atLevel (n+1) (i.val+1)).b c (X i) (kL i) (kU i)
      (∀ i, Martingale (finiteStoppedReal (U i) (τ m)) Q.filtration Q.law) ∧
      ∀ i j, Martingale (fun t ω => finiteStoppedReal (U i) (τ m) t ω *
        finiteStoppedReal (U j) (τ m) t ω -
        if i = j then ((min t (τ m ω) : ℝ≥0) : ℝ) else 0) Q.filtration Q.law) →
    HasCompletedReflectedLampertiDriver d J C x P := by
  intro Q X kL kU localTime hXa hXc hXI hKc hKa hLocal hX hPush τ hτ hτCofinal hStopped
  let b (i : Fin (n+1)) := (C.atLevel (n+1) (i.val+1)).b
  let R (i : Fin (n+1)) : ScalarDiffusionRegularOn C.a (b i) J.carrier :=
    scalarRegularOfPositive J (C.atLevel (n+1) (i.val+1)) h.1
  let V (t : ℝ≥0) (ω : NullMeasurableSpace Ω P.law) (i : Fin (n+1)) :=
    reflectedLampertiResidual C.a (b i) c (X i) (kL i) (kU i) t ω
  have : IsProbabilityMeasure Q.law := Q.probabilityLaw
  have hNull : ∀ A, Q.law A = 0 → MeasurableSet[Q.filtration 0] A :=
    P.completedNullAugmentation_null_initial
  obtain ⟨hVa,hV0,hVc,hChar⟩ :=
    intrinsicReflected_lamperti_gaussianIncrementCharacteristic R hc X kL kU
      hXa hXc hXI hKc hKa hNull τ hτ hτCofinal hStopped
  refine ⟨V,hVa,hV0,hVc,hChar,c,hc,localTime,hLocal,?_⟩
  filter_upwards [hX,hPush,hV0] with ω hXω hKω hV0ω i t
  let φ := scalarLampertiPrimitive C.a c
  let β := scalarDiffusionGenerator C.a (b i) φ
  let w (s : ℝ≥0) := scalarLampertiSlope C.a (Q.path s ω i)
  have hW : (fun s => deriv φ (X i s ω)) = w := by
    funext s
    rw [(R i).hasDerivAt_lampertiPrimitive hc (hXI i ω s) |>.deriv, hXω i s]
  have hK : stieltjesNetPrimitive (kL i ω) (kU i ω) (fun s => deriv φ (X i s ω)) t =
      d.sign * stieltjesPrimitive (physicalPushOfLocalTime localTime i ω) w t := by
    rw [hW,(hKω i).1,(hKω i).2]
    cases d <;> simp [Direction.sign,stieltjesNetPrimitive,stieltjesPrimitive,
      StieltjesFunction.measure_zero]
  have hD : vandermondeTimePrimitive (fun s ξ => β (X i s ξ)) t ω =
      ∫ s in Ioc (0 : ℝ) (t : ℝ), β (Q.path s.toNNReal ω i) := by
    unfold vandermondeTimePrimitive
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    change β (X i s.toNNReal ω) = β (Q.path s.toNNReal ω i)
    rw [hXω i]
  have hV : V t ω i = φ (Q.path t ω i) - φ (Q.path 0 ω i) -
      (∫ s in Ioc (0 : ℝ) (t : ℝ), β (Q.path s.toNNReal ω i)) -
      d.sign * stieltjesPrimitive (physicalPushOfLocalTime localTime i ω) w t := by
    dsimp only [V,reflectedLampertiResidual]
    rw [hD,hK,hXω i t,hXω i 0]
  have hZero : V 0 ω i = 0 := congrFun hV0ω i
  change φ (Q.path t ω i) = φ (Q.path 0 ω i) + (V t ω i - V 0 ω i) +
    (∫ s in Ioc (0 : ℝ) (t : ℝ), β (Q.path s.toNNReal ω i)) +
    d.sign * stieltjesPrimitive (physicalPushOfLocalTime localTime i ω) w t
  rw [hV,hZero]
  ring

#print axioms intrinsicReflected_lamperti_gaussianIncrementCharacteristic
#print axioms HasCompletedReflectedLampertiDriver.of_stopped_martingales

end ExactSolIPS
