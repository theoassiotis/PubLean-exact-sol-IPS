import RepulsiveWeakLampertiGlobalConsumer
import RepulsiveLampertiSDEConsumer
import IntrinsicScalarLawClosureConsumer
import IntrinsicReflectedEndpointsConsumer
import VandermondeOccupationChartConsumer

/-! The original noncolliding dynamics admit independent
Brownian Lamperti drivers on their explicit null completion. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace ExactSolIPS
attribute [local instance] Process.probabilityLaw

/-- Positive-time interval integrability of a rate read through `toNNReal`
gives local interval integrability on the entire real line. -/
theorem intervalIntegrable_toNNReal_of_nonnegative_prefix
    (f : ℝ≥0 → ℝ) (hi : ∀ t : ℝ≥0, IntervalIntegrable (fun r => f r.toNNReal) volume 0 t)
    (u v : ℝ) : IntervalIntegrable (fun r => f r.toNNReal) volume u v := by
  let l := min (min u v) 0
  let r := max (max u v) 0
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 0 ≤ r := le_max_right _ _
  have hNeg : IntervalIntegrable (fun r => f r.toNNReal) volume l 0 := by
    apply (intervalIntegrable_const (c := f 0)).congr
    intro t ht
    have ht' : t ∈ Ioc l 0 := by simpa only [uIoc_of_le hl] using ht
    change f 0 = f t.toNNReal
    rw [Real.toNNReal_eq_zero.mpr ht'.2]
  have hPos : IntervalIntegrable (fun t => f t.toNNReal) volume 0 r := by
    simpa only [Real.coe_toNNReal _ hr] using hi r.toNNReal
  apply (hNeg.trans hPos).mono_set
  rw [uIcc_of_le (hl.trans hr)]
  intro t ht
  exact ⟨(min_le_left (min u v) 0).trans ht.1,
    ht.2.trans (le_max_left (max u v) 0)⟩

/-- Every intrinsic noncolliding realization has actual independent
Brownian coordinates and the exact weak Lamperti equation on completion. -/
theorem noncolliding_weakLampertiDriver_onCompletion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {I : Interval} {C : Coefficients} (h : Standing I C N)
    (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (P : Process Ω N)
    (hP : IsNoncolliding Q x P) :
    let Pc := P.onCompletedNullAugmentation
    ∃ B : ℝ≥0 → NullMeasurableSpace Ω P.law → Fin N → ℝ,
      StronglyAdapted Pc.filtration B ∧
      (B 0 =ᵐ[Pc.law] 0) ∧ (∀ᵐ ω ∂Pc.law, Continuous (B · ω)) ∧
      HasGaussianIncrementCharacteristic B Pc.filtration Pc.law ∧
      (∀ i, IsBrownianReal (fun t ω => B t ω i) Pc.law) ∧
      iIndepFun (fun i ω => fun t => B t ω i) Pc.law ∧
      ∃ c ∈ I.carrier, ∀ᵐ ω ∂Pc.law, ∀ i t,
        scalarLampertiPrimitive C.a c (Pc.path t ω i) =
          scalarLampertiPrimitive C.a c (Pc.path 0 ω i)+(B t ω i-B 0 ω i)+
          vandermondeTimePrimitive (fun r ξ => deriv (scalarLampertiPrimitive C.a c) (Pc.path r ξ i)*
            repulsiveDrift C i (Pc.path r ξ)) t ω+
          (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv (scalarLampertiPrimitive C.a c))
            (Pc.path r ξ i)*(2*C.a (Pc.path r ξ i))) t ω := by
  classical
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let Pc := P.onCompletedNullAugmentation
  let Ωc := NullMeasurableSpace Ω P.law
  have : IsProbabilityMeasure Pc.law := Pc.probabilityLaw
  obtain ⟨c,hc,_⟩ := h.2
  let R := scalarRegularOfPositive I C h.1
  have ha : Continuous C.a := by unfold Coefficients.a; fun_prop
  have hNull (A : Set Ωc) (hA : Pc.law A = 0) : MeasurableSet[Pc.filtration 0] A :=
    P.completedNullAugmentation_null_initial A hA
  obtain ⟨M₀,hM₀,hMe,hComp₀⟩ := hP.2.1
  let M (i : Fin N) (t : ℝ≥0) (ω : Ωc) := M₀ i t ω
  let Y := Pc.path
  let Good (ω : Ωc) : Prop := Continuous (Y · ω) ∧ Y 0 ω = x ∧
    (∀ t i, Y t ω i ∈ I.carrier) ∧ ∀ (i : Fin N) (t : ℝ≥0),
      IntervalIntegrable (fun r => repulsiveDrift C i (Y r.toNNReal ω)) volume 0 t
  have hGood : ∀ᵐ ω ∂Pc.law, Good ω := by
    have hCont : ∀ᵐ ω ∂Pc.law, Continuous (Y · ω) := Pc.continuous
    have hIn : ∀ᵐ ω ∂Pc.law, Y 0 ω = x ∧ ∀ t > 0, strictChamber I (Y t ω) := hP.1
    have hD : ∀ᵐ ω ∂Pc.law, ∀ i, M i 0 ω = 0 ∧ Continuous (M i · ω) ∧
        ∀ t : ℝ≥0, IntervalIntegrable (fun r => repulsiveDrift C i (Y r.toNNReal ω)) volume 0 t ∧
          Y t ω i = Y 0 ω i+M i t ω+
            vandermondeTimePrimitive (fun r ξ => repulsiveDrift C i (Y r ξ)) t ω := by
      filter_upwards [hMe] with ω he
      change ∀ i, M₀ i 0 ω = 0 ∧ Continuous (M₀ i · ω) ∧
        ∀ t : ℝ≥0, IntervalIntegrable (fun r => repulsiveDrift C i (P.path r.toNNReal ω)) volume 0 t ∧
          P.path t ω i = P.path 0 ω i+M₀ i t ω+
            (∫ r in (0 : ℝ)..(t : ℝ), repulsiveDrift C i (P.path r.toNNReal ω))+(fun _ _ _ => 0) i t ω at he
      simpa only [M,Y,Pc,Process.onCompletedNullAugmentation,Process.onCompletion,add_zero,vandermondeTimePrimitive] using he
    filter_upwards [hCont,hIn,hD] with ω hCont hIn hD
    refine ⟨hCont,hIn.1,fun t i => ?_,fun i t => ((hD i).2.2 t).1⟩
    by_cases ht : t=0
    · rw [ht,hIn.1]; exact hx.1 i
    · exact ((hIn.2 t (pos_iff_ne_zero.mpr ht)).1 i)
  let Bad : Set Ωc := {ω | ¬Good ω}
  have hBad : MeasurableSet[Pc.filtration 0] Bad := hNull Bad (ae_iff.mp hGood)
  let X (t : ℝ≥0) : Ωc → Fin N → ℝ := Bad.piecewise (fun _ => x) (Y t)
  have hXa : StronglyAdapted Pc.filtration X := fun t =>
    StronglyMeasurable.piecewise (Pc.filtration.mono bot_le _ hBad) stronglyMeasurable_const (Pc.adapted t)
  have hXY : ∀ᵐ ω ∂Pc.law, ∀ t, X t ω = Y t ω :=
    hGood.mono fun ω hg t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn hg)
  have hX (ω : Ωc) : Continuous (X · ω) ∧ X 0 ω = x ∧ (∀ t i, X t ω i ∈ I.carrier) ∧
      ∀ i v w, IntervalIntegrable (fun r => repulsiveDrift C i (X r.toNNReal ω)) volume v w := by
    by_cases hb : ω ∈ Bad
    · have he (t : ℝ≥0) : X t ω = x := piecewise_eq_of_mem Bad _ _ hb
      refine ⟨by simpa only [he] using (continuous_const : Continuous (fun _ : ℝ≥0 => x)),he 0,
        fun t i => he t ▸ hx.1 i,fun i v w => ?_⟩
      simpa only [he] using (intervalIntegrable_const (c := repulsiveDrift C i x) : IntervalIntegrable (fun _ => repulsiveDrift C i x) volume v w)
    · have he (t : ℝ≥0) : X t ω = Y t ω := piecewise_eq_of_notMem Bad _ _ hb
      have hg : Good ω := not_not.mp hb
      refine ⟨?_,?_,?_,fun i v w => ?_⟩
      · simpa only [he] using hg.1
      · simpa only [he] using hg.2.1
      · simpa only [he] using hg.2.2.1
      · simpa only [he] using intervalIntegrable_toNNReal_of_nonnegative_prefix
          (fun t => repulsiveDrift C i (Y t ω)) (hg.2.2.2 i) v w
  have hMa (i : Fin N) : StronglyAdapted Pc.filtration (M i) := fun t =>
    ((hM₀ i).1 t).mono (le_nullAugmentedFiltration
      (completionFiltration P.filtration P.law) P.law.completion t)
  have hML (i : Fin N) : IsLocalMartingale Pc.law Pc.filtration (M i) :=
    localMartingale_completedNullAugmentation (hM₀ i).2
  have hMc (i : Fin N) : ∀ᵐ ω ∂Pc.law, Continuous (M i · ω) := hMe.mono fun _ hh => (hh i).2.1
  have hComp (i j : Fin N) : IsLocalMartingale Pc.law Pc.filtration (fun t ω => M i t ω*M j t ω-
      if i=j then vandermondeTimePrimitive (fun r ξ => 2*C.a (X r ξ i)) t ω else 0) := by
    have hOld := localMartingale_completedNullAugmentation (hComp₀ i j)
    apply hOld.congr_indistinguishable hNull
    filter_upwards [hXY] with ω he t
    have hRead (r : ℝ≥0) : X r ω i = P.path r ω i := congrFun (he r) i
    simp only [M,vandermondeTimePrimitive,hRead]
  have hEq (i : Fin N) : ∀ᵐ ω ∂Pc.law, ∀ t, X t ω i = X 0 ω i+
      (vandermondeTimePrimitive (fun r ξ => repulsiveDrift C i (X r ξ)) t ω+M i t ω) := by
    filter_upwards [hMe,hXY] with ω hm he t
    have hRead (r : ℝ≥0) : X r ω = P.path r ω := he r
    simp only [hRead,vandermondeTimePrimitive,M]
    have hOld := ((hm i).2.2 t).2
    simpa only [add_zero,zero_add,add_comm,add_left_comm,add_assoc,vandermondeTimePrimitive] using hOld
  let V (t : ℝ≥0) (ω : Ωc) (i : Fin N) := weakLampertiResidual C.a c X (repulsiveDrift C) i t ω
  obtain ⟨hVa,hV0,hVc,hChar⟩ := weakLampertiResidual_gaussianIncrementCharacteristic R ha hc X (repulsiveDrift C) x
    hXa (fun ω => (hX ω).1) (fun ω => (hX ω).2.1) (fun ω => (hX ω).2.2.1)
    (measurable_repulsiveDrift C) (fun i ω => (hX ω).2.2.2 i) M hMa hMc hML hEq hComp hNull
  refine ⟨V,hVa,hV0,hVc,hChar,fun i => hChar.isBrownianReal hVa hV0 hVc i,
    hChar.iIndepFun_paths hVa hV0,c,hc,?_⟩
  filter_upwards [hXY,hV0] with ω he hz i t
  have hRead (r : ℝ≥0) : X r ω = Pc.path r ω := he r
  have hD : vandermondeTimePrimitive (fun r ξ => deriv (scalarLampertiPrimitive C.a c) (X r ξ i)*repulsiveDrift C i (X r ξ)) t ω =
      vandermondeTimePrimitive (fun r ξ => deriv (scalarLampertiPrimitive C.a c) (Pc.path r ξ i)*repulsiveDrift C i (Pc.path r ξ)) t ω := by
    simp only [vandermondeTimePrimitive,hRead]
  have hQ : vandermondeTimePrimitive (fun r ξ => deriv (deriv (scalarLampertiPrimitive C.a c)) (X r ξ i)*(2*C.a (X r ξ i))) t ω =
      vandermondeTimePrimitive (fun r ξ => deriv (deriv (scalarLampertiPrimitive C.a c)) (Pc.path r ξ i)*(2*C.a (Pc.path r ξ i))) t ω := by
    simp only [vandermondeTimePrimitive,hRead]
  have hV : V t ω i = scalarLampertiPrimitive C.a c (Pc.path t ω i)-scalarLampertiPrimitive C.a c (Pc.path 0 ω i)-
      vandermondeTimePrimitive (fun r ξ => deriv (scalarLampertiPrimitive C.a c) (Pc.path r ξ i)*repulsiveDrift C i (Pc.path r ξ)) t ω-
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv (scalarLampertiPrimitive C.a c)) (Pc.path r ξ i)*(2*C.a (Pc.path r ξ i))) t ω := by
    dsimp only [V,weakLampertiResidual]
    rw [hRead t,hRead 0,hD,hQ]
  have hZero : V 0 ω i = 0 := congrFun hz i
  rw [hV,hZero]
  ring

/-- The exact additive equation in the receiving Lamperti drift, including
local integrability of its primitive from time zero. -/
theorem noncolliding_lampertiRepulsiveEquation_onCompletion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {I : Interval} {C : Coefficients} (h : Standing I C N)
    (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p)
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (P : Process Ω N)
    (hP : IsNoncolliding Q x P) :
    let Pc := P.onCompletedNullAugmentation
    ∃ B : ℝ≥0 → NullMeasurableSpace Ω P.law → Fin N → ℝ,
      StronglyAdapted Pc.filtration B ∧
      (B 0 =ᵐ[Pc.law] 0) ∧ (∀ᵐ ω ∂Pc.law, Continuous (B · ω)) ∧
      HasGaussianIncrementCharacteristic B Pc.filtration Pc.law ∧
      (∀ i, IsBrownianReal (fun t ω => B t ω i) Pc.law) ∧
      iIndepFun (fun i ω => fun t => B t ω i) Pc.law ∧
      ∃ c ∈ I.carrier, ∀ᵐ ω ∂Pc.law, ∀ i,
        (∀ s t : ℝ, IntervalIntegrable
          (fun r => lampertiRepulsiveDrift C c i (Pc.path r.toNNReal ω)) volume s t) ∧
        ∀ t : ℝ≥0, scalarLampertiPrimitive C.a c (Pc.path t ω i)-
            scalarLampertiPrimitive C.a c (Pc.path 0 ω i) = B t ω i-B 0 ω i+
          ∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (Pc.path r.toNNReal ω) := by
  let Pc := P.onCompletedNullAugmentation
  have : IsProbabilityMeasure Pc.law := Pc.probabilityLaw
  obtain ⟨B,hBa,hB0,hBc,hChar,hBrown,hInd,c,hc,hEq⟩ :=
    noncolliding_weakLampertiDriver_onCompletion hN h p Q x hx P hP
  refine ⟨B,hBa,hB0,hBc,hChar,hBrown,hInd,c,hc,?_⟩
  obtain ⟨M,hMa,hMe,hComp⟩ := hP.2.1
  have hPhys : ∀ᵐ ω ∂Pc.law, ∀ i s t, IntervalIntegrable
      (fun r => repulsiveDrift C i (Pc.path r.toNNReal ω)) volume s t := by
    filter_upwards [hMe] with ω he i s t
    have hi : ∀ t : ℝ≥0, IntervalIntegrable (fun r => repulsiveDrift C i (Pc.path r.toNNReal ω)) volume 0 t :=
      fun t => ((he i).2.2 t).1
    exact intervalIntegrable_toNNReal_of_nonnegative_prefix (fun t => repulsiveDrift C i (Pc.path t ω)) hi s t
  have hInside : ∀ᵐ ω ∂Pc.law, ∀ t i, Pc.path t ω i ∈ I.carrier := by
    filter_upwards [hP.1] with ω he t i
    by_cases ht : t=0
    · rw [ht,show Pc.path 0 ω = x from he.1]; exact hx.1 i
    · exact (he.2 t (pos_iff_ne_zero.mpr ht)).1 i
  let R := scalarRegularOfPositive I C h.1
  filter_upwards [hEq,Pc.continuous,hInside,hPhys] with ω he hcX hIn hPβ i
  have hβ (s t : ℝ) := intervalIntegrable_lampertiRepulsiveDrift_of_physical R hc i hcX
    (fun t => hIn t i) (hPβ i s t)
  refine ⟨hβ,fun t => ?_⟩
  let φ := scalarLampertiPrimitive C.a c
  have hφ := R.lampertiPrimitive_contDiffOn hc
  have hFirst : Continuous (fun r : ℝ => deriv φ (Pc.path r.toNNReal ω i)) :=
    (hφ.continuousOn_deriv_of_isOpen R.isOpen (by norm_num)).comp_continuous
      ((continuous_apply i).comp (hcX.comp continuous_real_toNNReal)) (fun r => hIn r.toNNReal i)
  have hSecond : Continuous (fun r : ℝ => deriv (deriv φ) (Pc.path r.toNNReal ω i)) :=
    ((hφ.deriv_of_isOpen R.isOpen (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen R.isOpen le_rfl).comp_continuous
      ((continuous_apply i).comp (hcX.comp continuous_real_toNNReal)) (fun r => hIn r.toNNReal i)
  have hA : Continuous (fun r : ℝ => C.a (Pc.path r.toNNReal ω i)) :=
    R.diffusion.continuousOn.comp_continuous
      ((continuous_apply i).comp (hcX.comp continuous_real_toNNReal)) (fun r => hIn r.toNNReal i)
  have hQInt : IntervalIntegrable
      (fun r : ℝ => deriv (deriv φ) (Pc.path r.toNNReal ω i)*(2*C.a (Pc.path r.toNNReal ω i))) volume 0 t :=
    (hSecond.mul (continuous_const.mul hA)).intervalIntegrable _ _
  have hDrift : (∫ r in Ioc (0 : ℝ) (t : ℝ), lampertiRepulsiveDrift C c i (Pc.path r.toNNReal ω)) =
      vandermondeTimePrimitive (fun r ξ => deriv φ (Pc.path r ξ i)*repulsiveDrift C i (Pc.path r ξ)) t ω+
      (1/2 : ℝ)*vandermondeTimePrimitive (fun r ξ => deriv (deriv φ) (Pc.path r ξ i)*(2*C.a (Pc.path r ξ i))) t ω := by
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    dsimp only [vandermondeTimePrimitive]
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add ((hPβ i 0 t).continuousOn_mul hFirst.continuousOn)
      (hQInt.const_mul (1/2 : ℝ))]
    apply intervalIntegral.integral_congr
    intro r _
    unfold lampertiRepulsiveDrift
    dsimp only [φ]
    ring
  rw [hDrift]
  have he' := he i t
  change φ (Pc.path t ω i) = φ (Pc.path 0 ω i)+(B t ω i-B 0 ω i)+_+_ at he'
  linarith only [he']

#print axioms noncolliding_lampertiRepulsiveEquation_onCompletion
#print axioms noncolliding_weakLampertiDriver_onCompletion
end ExactSolIPS
