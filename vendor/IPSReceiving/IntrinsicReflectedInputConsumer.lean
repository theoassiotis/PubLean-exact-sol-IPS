import IntrinsicReflectedEndpointsConsumer
import IntrinsicReflectedStopConsumer

/-! Repair the input on a single initial-null event, preserving the actual
reflected path, the half-local time, and all intrinsic product compensators. -/

open Set Filter Function MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Reflection InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- Completed input for the compact stopped reflected calculations. Only
sample values in an initial null event are repaired. -/
structure CompletedReflectedInput
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (d : Direction) (J : Interval) (C : Coefficients)
    (x : Fin (n+1) → ℝ) (P : Process Ω (n+1)) where
  X : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ
  M : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ
  kL : Fin (n+1) → NullMeasurableSpace Ω P.law → StieltjesFunction ℝ≥0
  kU : Fin (n+1) → NullMeasurableSpace Ω P.law → StieltjesFunction ℝ≥0
  localTime : Fin (n+1) → ℝ≥0 → NullMeasurableSpace Ω P.law → ℝ
  path_adapted : ∀ i, StronglyAdapted P.onCompletedNullAugmentation.filtration (X i)
  path_continuous : ∀ i ω, Continuous (X i · ω)
  path_initial : ∀ i ω, X i 0 ω = x i
  path_mem : ∀ i ω t, X i t ω ∈ J.carrier
  lower_adapted : ∀ i, StronglyAdapted P.onCompletedNullAugmentation.filtration (fun t ω => kL i ω t)
  upper_adapted : ∀ i, StronglyAdapted P.onCompletedNullAugmentation.filtration (fun t ω => kU i ω t)
  push_continuous : ∀ i ω, Continuous (kL i ω) ∧ Continuous (kU i ω)
  push_initial : ∀ i ω, kL i ω 0 = 0 ∧ kU i ω 0 = 0
  original_localTime : ∀ᵐ ω ∂P.onCompletedNullAugmentation.law,
    P.onCompletedNullAugmentation.path 0 ω = x ∧
    (∀ t, d.chamber J (P.onCompletedNullAugmentation.path t ω)) ∧
    ∀ i, localTime i 0 ω = 0 ∧ Continuous (fun t => localTime i t ω) ∧
      Monotone (fun t => localTime i t ω) ∧ (i.val = 0 → ∀ t, localTime i t ω = 0) ∧
      ∀ j : Fin (n+1), j.val + 1 = i.val → ∀ s t, s ≤ t →
        (∀ r ∈ Icc s t, P.onCompletedNullAugmentation.path r ω i ≠
          P.onCompletedNullAugmentation.path r ω j) → localTime i t ω = localTime i s ω
  path_eq_original : ∀ᵐ ω ∂P.onCompletedNullAugmentation.law,
    ∀ i t, X i t ω = P.onCompletedNullAugmentation.path t ω i
  push_eq_original : ∀ᵐ ω ∂P.onCompletedNullAugmentation.law, ∀ i,
    kL i ω = (match d with | .up => physicalPushOfLocalTime localTime i ω | .down => 0) ∧
    kU i ω = (match d with | .up => 0 | .down => physicalPushOfLocalTime localTime i ω)
  martingale_adapted : ∀ i, StronglyAdapted P.onCompletedNullAugmentation.filtration (M i)
  martingale_continuous : ∀ i, ∀ᵐ ω ∂P.onCompletedNullAugmentation.law, Continuous (M i · ω)
  martingale_local : ∀ i, IsLocalMartingale P.onCompletedNullAugmentation.law
    P.onCompletedNullAugmentation.filtration (M i)
  compensatedProduct_local : ∀ i j, IsLocalMartingale P.onCompletedNullAugmentation.law
    P.onCompletedNullAugmentation.filtration (fun t ω => M i t ω*M j t ω - if i = j then
      vandermondeTimePrimitive (fun r ξ => 2*C.a (X i r ξ)) t ω else 0)
  equation : ∀ i, ∀ᵐ ω ∂P.onCompletedNullAugmentation.law, ∀ t,
    X i t ω = X i 0 ω + ((vandermondeTimePrimitive
      (fun r ξ => (C.atLevel (n+1) (i.val+1)).b (X i r ξ)) t ω +
      (kL i ω t-kU i ω t))+M i t ω)

/-- Repair the path to the constant initial vector and the reflecting
regulators to zero on the original exceptional event, which is measurable
already at time zero in the completed null augmentation. -/
theorem exists_completedReflectedInput
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {J : Interval} {C : Coefficients}
    (d : Direction) (x : Fin (n+1) → ℝ) (hx : d.chamber J x) (P : Process Ω (n+1))
    (hP : IsReflected d J C x P) : Nonempty (CompletedReflectedInput d J C x P) := by
  classical
  let Q := P.onCompletedNullAugmentation
  let Ωc := NullMeasurableSpace Ω P.law
  obtain ⟨localTime,hLadapt,hLocal,hDynamics⟩ := P.isReflected_onCompletedNullAugmentation hP
  obtain ⟨M,hM,hMe,hComp⟩ := hDynamics
  let Good (ω : Ωc) : Prop := Continuous (fun t => Q.path t ω) ∧
    Q.path 0 ω = x ∧ (∀ t, d.chamber J (Q.path t ω)) ∧
    ∀ i, localTime i 0 ω = 0 ∧ Continuous (fun t => localTime i t ω) ∧
      Monotone (fun t => localTime i t ω)
  let Bad : Set Ωc := {ω | ¬ Good ω}
  have hGood : ∀ᵐ ω ∂Q.law, Good ω := by
    filter_upwards [Q.continuous,hLocal] with ω hc hL
    exact ⟨hc,hL.1,hL.2.1,fun i => ⟨(hL.2.2 i).1,(hL.2.2 i).2.1,(hL.2.2 i).2.2.1⟩⟩
  have hNull (A : Set Ωc) (hA : Q.law A = 0) : MeasurableSet[Q.filtration 0] A :=
    P.completedNullAugmentation_null_initial A hA
  have hBad : MeasurableSet[Q.filtration 0] Bad := hNull Bad (ae_iff.mp hGood)
  let X (i : Fin (n+1)) (t : ℝ≥0) : Ωc → ℝ := Bad.piecewise (fun _ => x i) (fun ω => Q.path t ω i)
  let L (i : Fin (n+1)) (t : ℝ≥0) : Ωc → ℝ := Bad.piecewise (fun _ => 0) (localTime i t)
  have hXAdapt (i : Fin (n+1)) : StronglyAdapted Q.filtration (X i) := by
    intro t
    exact StronglyMeasurable.piecewise (Q.filtration.mono bot_le _ hBad) stronglyMeasurable_const
      ((continuous_apply i).comp_stronglyMeasurable (Q.adapted t))
  have hLAdapt (i : Fin (n+1)) : StronglyAdapted Q.filtration (L i) := fun t =>
    StronglyMeasurable.piecewise (Q.filtration.mono bot_le _ hBad) stronglyMeasurable_const (hLadapt i t)
  have hXall (i : Fin (n+1)) (ω : Ωc) :
      Continuous (X i · ω) ∧ X i 0 ω = x i ∧ ∀ t, X i t ω ∈ J.carrier := by
    by_cases hB : ω ∈ Bad
    · have he (t : ℝ≥0) : X i t ω = x i := piecewise_eq_of_mem Bad _ _ hB
      refine ⟨?_, he 0, ?_⟩
      · rw [show (X i · ω) = fun _ => x i from funext he]
        exact continuous_const
      · intro t
        rw [he t]
        exact hx.1 i
    · have he (t : ℝ≥0) : X i t ω = Q.path t ω i := piecewise_eq_of_notMem Bad _ _ hB
      have hg : Good ω := not_not.mp hB
      simp only [he]
      exact ⟨(continuous_apply i).comp hg.1, congrFun hg.2.1 i, fun t => (hg.2.2.1 t).1 i⟩
  have hLall (i : Fin (n+1)) (ω : Ωc) :
      Continuous (L i · ω) ∧ Monotone (L i · ω) ∧ L i 0 ω = 0 := by
    by_cases hB : ω ∈ Bad
    · have he (t : ℝ≥0) : L i t ω = 0 := piecewise_eq_of_mem Bad _ _ hB
      refine ⟨?_,?_,he 0⟩
      · rw [show (L i · ω) = fun _ => 0 from funext he]
        exact continuous_const
      · rw [show (L i · ω) = fun _ => 0 from funext he]
        exact monotone_const
    · have he (t : ℝ≥0) : L i t ω = localTime i t ω := piecewise_eq_of_notMem Bad _ _ hB
      have hg : Good ω := not_not.mp hB
      have hl := hg.2.2.2 i
      refine ⟨?_,?_,(he 0).trans hl.1⟩
      · rw [show (L i · ω) = (localTime i · ω) from funext he]
        exact hl.2.1
      · rw [show (L i · ω) = (localTime i · ω) from funext he]
        exact hl.2.2
  have hXEq : ∀ᵐ ω ∂Q.law, ∀ i t, X i t ω = Q.path t ω i :=
    hGood.mono fun ω h i t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn h)
  have hLEq : ∀ᵐ ω ∂Q.law, ∀ i t, L i t ω = localTime i t ω :=
    hGood.mono fun ω h i t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn h)
  let K := physicalPushOfLocalTime L
  have hKval (i : Fin (n+1)) (ω : Ωc) (t : ℝ≥0) : K i ω t = L i t ω / 2 :=
    physicalPushOfLocalTime_apply L i ω (hLall i ω).1 (hLall i ω).2.1 t
  have hKAdapt (i : Fin (n+1)) : StronglyAdapted Q.filtration (fun t ω => K i ω t) := by
    intro t
    simp only [hKval]
    exact (hLAdapt i t).div stronglyMeasurable_const
  have hKcont (i : Fin (n+1)) (ω : Ωc) : Continuous (K i ω) := by
    change Continuous (fun t => K i ω t)
    rw [show (fun t => K i ω t) = (fun t => L i t ω / 2) from funext (hKval i ω)]
    exact (hLall i ω).1.div_const _
  have hK₀ (i : Fin (n+1)) (ω : Ωc) : K i ω 0 = 0 := by simp [hKval,(hLall i ω).2.2]
  let kL (i : Fin (n+1)) (ω : Ωc) := match d with | .up => K i ω | .down => 0
  let kU (i : Fin (n+1)) (ω : Ωc) := match d with | .up => 0 | .down => K i ω
  have hKDiff (i : Fin (n+1)) (t : ℝ≥0) (ω : Ωc) :
      kL i ω t-kU i ω t = d.sign * L i t ω / 2 := by
    cases d <;> simp [kL,kU,hKval,Direction.sign,neg_div]
  have hKEq : ∀ᵐ ω ∂Q.law, ∀ i, K i ω = physicalPushOfLocalTime localTime i ω := by
    filter_upwards [hLEq,hLocal] with ω hl ho i
    apply StieltjesFunction.ext
    intro t
    rw [hKval,physicalPushOfLocalTime_apply localTime i ω (ho.2.2 i).2.1 (ho.2.2 i).2.2.1,hl i t]
  refine ⟨{
    X := X
    M := M
    kL := kL
    kU := kU
    localTime := localTime
    path_adapted := hXAdapt
    path_continuous := fun i ω => (hXall i ω).1
    path_initial := fun i ω => (hXall i ω).2.1
    path_mem := fun i ω => (hXall i ω).2.2
    lower_adapted := ?_
    upper_adapted := ?_
    push_continuous := ?_
    push_initial := ?_
    original_localTime := hLocal
    path_eq_original := hXEq
    push_eq_original := ?_
    martingale_adapted := fun i => (hM i).1
    martingale_continuous := fun i => hMe.mono fun _ h => (h i).2.1
    martingale_local := fun i => (hM i).2
    compensatedProduct_local := ?_
    equation := ?_ }⟩
  · intro i
    cases d
    · exact hKAdapt i
    · exact fun _ => stronglyMeasurable_const
  · intro i
    cases d
    · exact fun _ => stronglyMeasurable_const
    · exact hKAdapt i
  · intro i ω
    cases d
    · exact ⟨hKcont i ω,continuous_const⟩
    · exact ⟨continuous_const,hKcont i ω⟩
  · intro i ω
    cases d
    · exact ⟨hK₀ i ω,rfl⟩
    · exact ⟨rfl,hK₀ i ω⟩
  · filter_upwards [hKEq] with ω hω i
    change ∀ i, K i ω = physicalPushOfLocalTime localTime i ω at hω
    cases d
    · exact ⟨hω i,rfl⟩
    · exact ⟨rfl,hω i⟩
  · intro i j
    apply (hComp i j).congr_indistinguishable hNull
    filter_upwards [hXEq] with ω hXω t
    change ∀ i t, X i t ω = Q.path t ω i at hXω
    simp only [vandermondeTimePrimitive,hXω]
    rfl
  · intro i
    filter_upwards [hMe,hXEq,hLEq] with ω he hXω hLω t
    change ∀ i t, X i t ω = Q.path t ω i at hXω
    change ∀ i t, L i t ω = localTime i t ω at hLω
    have hD : vandermondeTimePrimitive (fun r ξ => (C.atLevel (n+1) (i.val+1)).b (X i r ξ)) t ω =
        ∫ r in (0 : ℝ)..(t : ℝ), (C.atLevel (n+1) (i.val+1)).b (Q.path r.toNNReal ω i) := by
      simp only [vandermondeTimePrimitive,hXω]
    rw [hXω i t,hXω i 0,hKDiff,hLω i,hD]
    have hOld : Q.path t ω i = Q.path 0 ω i + M i t ω +
        (∫ r in (0 : ℝ)..(t : ℝ), (C.atLevel (n+1) (i.val+1)).b (Q.path r.toNNReal ω i)) +
        d.sign * localTime i t ω / 2 := (he i).2.2 t |>.2
    linarith only [hOld]

#print axioms exists_completedReflectedInput

end ExactSolIPS
