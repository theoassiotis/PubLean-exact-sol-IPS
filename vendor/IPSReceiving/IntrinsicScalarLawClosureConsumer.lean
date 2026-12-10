import IntrinsicScalarLampertiConsumer
import IntrinsicLampertiLawConsumer

/-! Close the scalar path-law comparison and Proposition 3.5 for an
arbitrary realization of the intrinsic scalar dynamics. -/

open Filter Function MeasureTheory ProbabilityTheory Set LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

universe u

/-- Every intrinsic scalar diffusion admits the exact receiving
Brownian-family representation on its explicit measure completion. -/
theorem hasScalarBrownianFamilyRepresentation_onCompletion
    {J : Interval} {C : Coefficients} {N : ℕ} (h : Standing J C N) (i : Fin N)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {x : ℝ} (hx : x ∈ J.carrier)
    (P : Process Ω 1) (hP : IsScalarDiffusion J (C.atLevel N (i.val + 1)) x P) :
    HasScalarBrownianFamilyRepresentation J (C.atLevel N (i.val + 1)) x P.onCompletion := by
  classical
  let A := C.atLevel N (i.val + 1)
  let Q := P.onCompletion
  let Ωc := NullMeasurableSpace Ω P.law
  let : Q.law.IsComplete := (inferInstance : P.law.completion.IsComplete)
  let G := nullAugmentedFiltration (completionFiltration P.filtration P.law) P.law.completion
  have hNull (S : Set Ωc) (hS : Q.law S = 0) : MeasurableSet[G 0] S :=
    nullAugmentedFiltration_null_initial (completionFiltration P.filtration P.law) P.law.completion _ hS
  let Y (t : ℝ≥0) (ω : Ωc) := Q.path t ω 0
  let Bad : Set Ωc := {ω | ¬(Continuous (Y · ω) ∧ Y 0 ω = x ∧ ∀ t, Y t ω ∈ J.carrier)}
  have hGood : ∀ᵐ ω ∂Q.law, Continuous (Y · ω) ∧ Y 0 ω = x ∧ ∀ t, Y t ω ∈ J.carrier := by
    have hc : ∀ᵐ ω ∂Q.law, Continuous (fun t => Q.path t ω) := Q.continuous
    have he : ∀ᵐ ω ∂Q.law, Y 0 ω = x ∧ ∀ t, Y t ω ∈ J.carrier := hP.2
    filter_upwards [hc,he] with ω hc he
    exact ⟨(continuous_apply _).comp hc,he⟩
  have hBad : MeasurableSet[G 0] Bad := hNull Bad (ae_iff.mp hGood)
  let X (t : ℝ≥0) : Ωc → ℝ := Bad.piecewise (fun _ => x) (Y t)
  have hYa : StronglyAdapted G Y := fun t =>
    (continuous_apply (0 : Fin 1)).comp_stronglyMeasurable ((Q.adapted t).mono
      (le_nullAugmentedFiltration (completionFiltration P.filtration P.law) P.law.completion t))
  have hXa : StronglyAdapted G X := fun t =>
    StronglyMeasurable.piecewise (G.mono bot_le _ hBad) stronglyMeasurable_const (hYa t)
  have hXY : ∀ᵐ ω ∂Q.law, ∀ t, X t ω = Y t ω :=
    hGood.mono fun ω h t => piecewise_eq_of_notMem Bad _ _ (fun hn => hn h)
  have hX (ω : Ωc) : Continuous (X · ω) ∧ X 0 ω = x ∧ ∀ t, X t ω ∈ J.carrier := by
    by_cases hB : ω ∈ Bad
    · have he (t : ℝ≥0) : X t ω = x := piecewise_eq_of_mem Bad _ _ hB
      simp only [he,hx,and_true,forall_const]
      exact continuous_const
    · have he (t : ℝ≥0) : X t ω = Y t ω := piecewise_eq_of_notMem Bad _ _ hB
      have hh : Continuous (Y · ω) ∧ Y 0 ω = x ∧ ∀ t, Y t ω ∈ J.carrier := by
        exact not_not.mp hB
      simpa only [he] using hh
  obtain ⟨M₀,hMa₀,hMe,hComp₀⟩ := hP.1
  let M (t : ℝ≥0) (ω : Ωc) := M₀ 0 t ω
  have hMa : StronglyAdapted G M := fun t =>
    ((hMa₀ 0).1 t).mono (le_nullAugmentedFiltration
      (completionFiltration P.filtration P.law) P.law.completion t)
  have hMl : IsLocalMartingale Q.law G M :=
    localMartingale_completedNullAugmentation (hMa₀ 0).2
  have hMc : ∀ᵐ ω ∂Q.law, Continuous (M · ω) := hMe.mono fun _ h => (h 0).2.1
  have hOriginal : IsLocalMartingale Q.law G (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*A.a (Y r ξ)) t ω) := by
    have h := localMartingale_completedNullAugmentation (hComp₀ 0 0)
    simpa only [ite_true,A,Q,Process.onCompletion,G,M,Y,vandermondeTimePrimitive] using h
  have hC : IsLocalMartingale Q.law G (fun t ω => M t ω * M t ω -
      vandermondeTimePrimitive (fun r ξ => 2*A.a (X r ξ)) t ω) := by
    apply hOriginal.congr_indistinguishable hNull
    filter_upwards [hXY] with ω hh t
    have h (r : ℝ≥0) : X r ω = Y r ω := hh r
    simp only [vandermondeTimePrimitive,h]
  have hEq : ∀ᵐ ω ∂Q.law, ∀ t, X t ω = X 0 ω +
      (vandermondeTimePrimitive (fun r ξ => A.b (X r ξ)) t ω + M t ω) := by
    have hOld : ∀ᵐ ω ∂Q.law, ∀ t, Y t ω = Y 0 ω + M t ω +
        vandermondeTimePrimitive (fun r ξ => A.b (Y r ξ)) t ω := by
      filter_upwards [hMe] with ω he t
      simpa only [add_zero,Y,Q,Process.onCompletion,M,A,vandermondeTimePrimitive] using ((he 0).2.2 t).2
    filter_upwards [hOld,hXY] with ω he hh t
    have h' (r : ℝ≥0) : X r ω = Y r ω := hh r
    rw [h' t,h' 0]
    have hIntegral : vandermondeTimePrimitive (fun r ξ => A.b (X r ξ)) t ω =
        vandermondeTimePrimitive (fun r ξ => A.b (Y r ξ)) t ω := by
      simp only [vandermondeTimePrimitive,h']
    rw [hIntegral]
    rw [he t]
    ring
  let R := scalarRegularOfPositive J A h.1
  have hA : Continuous A.a := ((continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const
  have hB : Continuous A.b := (continuous_const.mul continuous_id).add continuous_const
  let φ := scalarLampertiPrimitive A.a x
  let L := scalarDiffusionGenerator A.a A.b φ
  let U (t : ℝ≥0) (ω : Ωc) := φ (X t ω) - φ (X 0 ω) -
    vandermondeTimePrimitive (fun r ξ => L (X r ξ)) t ω
  obtain ⟨hUb,hUa,hUi⟩ := intrinsicScalar_lamperti_brownian R hA hB hx hNull hXa
    (fun ω => (hX ω).1) (fun ω => (hX ω).2.1) (fun ω => (hX ω).2.2) hMa hMc hMl hC hEq
  have hInitial : ∀ᵐ ω ∂Q.law, Q.path 0 ω 0 = x := hGood.mono fun _ hg => hg.2.1
  have hEqU : ∀ᵐ ω ∂Q.law, ∀ t : ℝ≥0, φ (Q.path t ω 0) - φ x =
      U t ω - U 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Q.path r.toNNReal ω 0) := by
    filter_upwards [hXY] with ω hh t
    have he (s : ℝ≥0) : X s ω = Q.path s ω 0 := hh s
    have h0 : Q.path 0 ω 0 = x := (he 0).symm.trans (hX ω).2.1
    unfold U vandermondeTimePrimitive
    change _ = (φ (X t ω) - φ (X 0 ω) - (∫ r in (0:ℝ)..(t:ℝ), L (X r.toNNReal ω))) -
      (φ (X 0 ω) - φ (X 0 ω) - ∫ r in (0:ℝ)..(0:ℝ), L (X r.toNNReal ω)) + _
    rw [intervalIntegral.integral_same,intervalIntegral.integral_of_le t.coe_nonneg]
    simp only [he,h0]
    ring
  exact hasScalarBrownianFamilyRepresentation_of_lamperti_additive J C h i ⟨x,hx⟩ Q U
    hUb G hUa hUi (fun S _ hS => hNull S hS) hx hInitial hEqU

section Reference

variable {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {B : ℝ≥0 → Ξ → ℝ} {hB : IsBrownianReal B ν} {F : Filtration ℝ≥0 mΞ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) ν}
  {J : Interval} {C : Coefficients} {N : ℕ} {p : ℝ}
  {E : ScalarInteriorExhaustion J.carrier p}

theorem actual_scalarPathLawIdentification
    (h : Standing J C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ A : Set Ξ, ν A = 0 → MeasurableSet[F 0] A)
    (hp : p ∈ J.carrier) {k : ℝ} (hk : 0 < k) :
    ScalarPathLawIdentification.{u} J (C.atLevel N (i.val + 1))
      (constructedScalarTransitions h i H hNull hp hk) :=
  scalarPathLawIdentification_of_completedBrownianRepresentation h i H hNull hp hk
    (fun hx P hP => hasScalarBrownianFamilyRepresentation_onCompletion h i hx P hP)

/-- Proposition 3.5 holds for every intrinsic scalar realization
at the receiving level, with no separate representation hypothesis. -/
theorem actual_backwardFlowMartingale
    (h : Standing J C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ A : Set Ξ, ν A = 0 → MeasurableSet[F 0] A) :
    BackwardFlowMartingale.{u} J (C.atLevel N (i.val + 1)) := by
  intro Ω mΩ f x hx P hP
  exact backwardFlowMartingale_of_completedBrownianFamily h i H (fun U _ hU => hNull U hU) P ⟨x,hx⟩
    (hasScalarBrownianFamilyRepresentation_onCompletion h i hx P hP) f

end Reference

attribute [local instance] constructedScalarMeasure_probability in
/-- Standing alone supplies the reference family and the conclusion of
Proposition 3.5 at every receiving level. -/
theorem backwardFlowMartingale_of_standing
    {J : Interval} {C : Coefficients} {N : ℕ} (h : Standing J C N) (i : Fin N) :
    BackwardFlowMartingale.{u} J (C.atLevel N (i.val + 1)) := by
  obtain ⟨c,hc,_⟩ := h.2
  obtain ⟨_,⟨H⟩⟩ := exists_constructed_lifetimeScalarKernelFamily_of_regular
    (scalarRegularOfPositive J (C.atLevel N (i.val+1)) h.1) hc
  exact actual_backwardFlowMartingale h i H constructedScalarFiltration_null_initial

#print axioms hasScalarBrownianFamilyRepresentation_onCompletion
#print axioms actual_scalarPathLawIdentification
#print axioms actual_backwardFlowMartingale
#print axioms backwardFlowMartingale_of_standing

end ExactSolIPS
