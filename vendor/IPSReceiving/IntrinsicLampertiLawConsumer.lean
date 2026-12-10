import IntrinsicScalarRepresentationGoals
import IntrinsicCompletionConsumer
import CanonicalCommonEntranceConsumer
import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LampertiAdditivePrefixLaw

/-! A scalar trajectory satisfying the pathwise additive Lamperti equation
agrees on every compact prefix with the checked same-driver scalar family.
The starting point and the original stopped endpoints stay in the physical
coordinate. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal
open scoped NNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {a b : ℝ → ℝ} {I : Set ℝ} {x c : ℝ}

/-- Compare an arbitrary pathwise Lamperti solution to an actual reference
prefix driven by the same Brownian motion, including the exit time and its
endpoint. The compact extension of the drift is used only before the exits. -/
theorem scalarStoppedPrefix_eq_of_lamperti_additive_before_exit
    (R : ScalarDiffusionRegularOn a b I) {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    (hc : c ∈ I) {l u : ℝ} (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I)
    {T : ℝ≥0} (hT : 0 < T)
    (S : ScalarStoppedPrefixSDE μ B hB F hBa hind (fun z => Real.sqrt (2 * a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧ Y 0 ω = x)
    (hEquation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ scalarInteriorExit Y l u T ω →
      scalarLampertiPrimitive a c (Y t ω) - scalarLampertiPrimitive a c x =
        B t ω - B 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂μ, scalarInteriorExit Y l u T ω = scalarInteriorExit S.path l u T ω ∧
      ∀ t ≤ scalarInteriorExit S.path l u T ω, Y t ω = S.path t ω := by
  obtain ⟨β, L, _, hβ, _, hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hd hc
    (hlx.le.trans hxu.le) hseg
  let φ := scalarLampertiPrimitive a c
  let d := scalarDiffusionGenerator a b φ
  have hφc : ContinuousOn φ I := (R.lampertiPrimitive_contDiffOn hc).continuousOn
  have hφm : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex hφc
    intro z hz
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hz)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (interior_subset hz))))
  filter_upwards [hY, hEquation, (S.lamperti_prefix_of_regular C hC hT hlx hxu R hseg c hc).2]
    with ω hYω hYEquation hSEquation
  let clock (Z : ℝ≥0 → Ω → ℝ) := scalarInteriorExit Z l u T ω
  let lift (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) := φ (Z (min t (clock Z)) ω)
  have hClockLe (Z : ℝ≥0 → Ω → ℝ) : clock Z ≤ T := boundedClosedExitTime_le _ _ _
  have hYBounds : ∀ t ≤ clock Y, Y t ω ∈ Icc l u := by
    intro t ht
    exact scalarInteriorExit_bounds Y l u T ω hYω.1 hT
      (by rwa [hYω.2]) (by rwa [hYω.2]) ht
  have hSBounds : ∀ t ≤ clock S.path, S.path t ω ∈ Icc l u :=
    fun _ ht => S.prefix_bounds hT hlx hxu ω ht
  have hLiftCont (Z : ℝ≥0 → Ω → ℝ) (hZc : Continuous (fun t => Z t ω))
      (hBounds : ∀ t ≤ clock Z, Z t ω ∈ Icc l u) : Continuous (lift Z) :=
    (hφc.mono hseg).comp_continuous (hZc.comp (continuous_id.min continuous_const))
      (fun t => hBounds _ (min_le_right t (clock Z)))
  have hLiftEq (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ht : t ≤ clock Z) : lift Z t = φ (Z t ω) := by
    simp only [lift, min_eq_left ht]
  have hLiftIncrement (Z : ℝ≥0 → Ω → ℝ) (hZc : Continuous (lift Z))
      (hBounds : ∀ t ≤ clock Z, Z t ω ∈ Icc l u)
      (hRaw : ∀ t ≤ clock Z, φ (Z t ω) - φ x = B t ω - B 0 ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), d (Z r.toNNReal ω))
      (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ clock Z) :
      lift Z t - lift Z s = B t ω - B s ω +
        ∫ r in (s : ℝ)..(t : ℝ), β (lift Z r.toNNReal) := by
    have hInt (v : ℝ≥0) (hv : v ≤ clock Z) :
        ∫ r in (0 : ℝ)..(v : ℝ), β (lift Z r.toNNReal) =
          ∫ r in Ioc (0 : ℝ) (v : ℝ), d (Z r.toNNReal ω) := by
      rw [intervalIntegral.integral_of_le v.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrv : r.toNNReal ≤ clock Z := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hv
      change β (lift Z r.toNNReal) = d (Z r.toNNReal ω)
      rw [hLiftEq Z _ hrv]
      exact hβeq _ (hBounds _ hrv)
    have hCont : Continuous (fun r : ℝ => β (lift Z r.toNNReal)) :=
      hβ.continuous.comp (hZc.comp continuous_real_toNNReal)
    have hs := hst.trans ht
    rw [← intervalIntegral.integral_interval_sub_left (hCont.intervalIntegrable 0 (t : ℝ))
      (hCont.intervalIntegrable 0 (s : ℝ)), hInt t ht, hInt s hs,
      hLiftEq Z t ht, hLiftEq Z s hs]
    linarith only [hRaw t ht, hRaw s hs]
  have hMatch (t : ℝ≥0) (htY : t ≤ clock Y) (htS : t ≤ clock S.path) : Y t ω = S.path t ω := by
    have hYStart : lift Y 0 = φ x := by simp [lift, hYω.2]
    have hSStart : lift S.path 0 = φ x := by simp [lift, S.initial]
    have he := additive_equation_same_driver_eq (W := fun r => B r ω) hβ
      (hLiftCont Y hYω.1 hYBounds) (hLiftCont S.path (S.continuous_path ω) hSBounds)
      hYStart hSStart
      (T := min (clock Y) (clock S.path))
      (fun s v hsv hv => hLiftIncrement Y (hLiftCont Y hYω.1 hYBounds)
        hYBounds hYEquation s v hsv (hv.trans (min_le_left _ _)))
      (fun s v hsv hv => hLiftIncrement S.path (hLiftCont S.path (S.continuous_path ω) hSBounds)
        hSBounds hSEquation s v hsv (hv.trans (min_le_right _ _)))
      t (le_min htY htS)
    rw [hLiftEq Y t htY, hLiftEq S.path t htS] at he
    exact hφm.injOn (hseg (hYBounds t htY)) (hseg (hSBounds t htS)) he
  have hCannotExitEarlier (Z Z' : ℝ≥0 → Ω → ℝ) (hZc : Continuous (fun t => Z t ω))
      (hZ'c : Continuous (fun t => Z' t ω)) (hZ0 : Z 0 ω = x)
      (hlt : clock Z < clock Z') (hSame : Z (clock Z) ω = Z' (clock Z) ω) : False := by
    have hBefore := hlt.trans_le (hClockLe Z')
    have hWall := scalarInteriorExit_terminal_eq_endpoint Z l u T ω hZc
      (by rwa [hZ0]) (by rwa [hZ0]) hBefore
    have hLive := (scalarInteriorExit_survives_iff Z' l u hBefore ω hZ'c).mp hlt _ le_rfl
    rw [← hSame] at hLive
    rcases hWall with hw | hw
    · exact (ne_of_gt hLive.1) hw
    · exact (ne_of_lt hLive.2) hw
  have hClock : clock Y = clock S.path := by
    apply le_antisymm
    · exact le_of_not_gt fun hlt =>
        hCannotExitEarlier S.path Y (S.continuous_path ω) hYω.1 (S.initial ω) hlt
          (hMatch _ hlt.le le_rfl).symm
    · exact le_of_not_gt fun hlt =>
        hCannotExitEarlier Y S.path hYω.1 (S.continuous_path ω) hYω.2 hlt
          (hMatch _ le_rfl hlt.le)
  refine ⟨hClock, fun t ht => hMatch t ?_ ht⟩
  rwa [hClock]

/-- The all-time additive equation in particular holds on the physical exit
prefix, where comparison with the reference path takes place. -/
theorem scalarStoppedPrefix_eq_of_lamperti_additive
    (R : ScalarDiffusionRegularOn a b I) {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    (hc : c ∈ I) {l u : ℝ} (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I)
    {T : ℝ≥0} (hT : 0 < T)
    (S : ScalarStoppedPrefixSDE μ B hB F hBa hind (fun z => Real.sqrt (2 * a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧ Y 0 ω = x)
    (hEquation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      scalarLampertiPrimitive a c (Y t ω) - scalarLampertiPrimitive a c x =
        B t ω - B 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂μ, scalarInteriorExit Y l u T ω = scalarInteriorExit S.path l u T ω ∧
      ∀ t ≤ scalarInteriorExit S.path l u T ω, Y t ω = S.path t ω :=
  scalarStoppedPrefix_eq_of_lamperti_additive_before_exit R hb hd hc hlx hxu hseg hT S C hC hY
    (hEquation.mono fun _ h t _ => h t)


/-- Exhaustion of the same-driver compact stopped comparisons identifies the
full physical path on every finite time interval. -/
theorem scalarInteriorFamily_path_eq_of_lamperti_additive
    (R : ScalarDiffusionRegularOn a b I) {Cb Cd : ℝ≥0}
    (hb : LipschitzOnWith Cb b I) (hd : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    (hc : c ∈ I) {D : ScalarInteriorExhaustion I x}
    (S : ScalarInteriorFamily μ B hB F hBa hind a b D)
    (hS : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤)
    {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) ∧ Y 0 ω = x)
    (hEquation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      scalarLampertiPrimitive a c (Y t ω) - scalarLampertiPrimitive a c x =
        B t ω - B 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = S.path t ω := by
  have hAll : ∀ᵐ ω ∂μ, ∀ n, ∀ t ≤ S.clock n ω, Y t ω = (S.prefix_data n).path t ω := by
    apply ae_all_iff.mpr
    intro n
    exact (scalarStoppedPrefix_eq_of_lamperti_additive R hb hd hc (D.lower_initial n)
      (D.upper_initial n) (D.inside n) (scalarInteriorHorizon_pos n)
      (S.prefix_data n) (S.noise_cap n) (S.noise_bound n) hY hEquation).mono fun _ hω => hω.2
  filter_upwards [hS, S.path_prefix, hAll] with ω hLive hRef hMatch
  intro t
  obtain ⟨n, hn⟩ := (S.clock_lt_lifetime_coverage ω t).mp (hLive ▸ WithTop.coe_lt_top t)
  exact (hMatch n t hn.le).trans (hRef n t hn.le).symm

attribute [local instance] Process.probabilityLaw

/-- The interior conditions turn an actual pathwise additive Lamperti
equation into the exact Brownian-family representation used by the scalar law
and Proposition 3.5 consumers. -/
theorem hasScalarBrownianFamilyRepresentation_of_lamperti_additive
    (J : Interval) (C : Coefficients) {N : ℕ} (h : Standing J C N) (i : Fin N)
    (z : J.carrier) (P : Process Ω 1)
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P.law)
    (G : Filtration ℝ≥0 mΩ) (hWa : StronglyAdapted G W)
    (hInd : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) P.law)
    (hNull : ∀ A : Set Ω, MeasurableSet A → P.law A = 0 → MeasurableSet[G 0] A)
    (hc : c ∈ J.carrier) (hInitial : ∀ᵐ ω ∂P.law, P.path 0 ω 0 = z.val)
    (hEquation : ∀ᵐ ω ∂P.law, ∀ t : ℝ≥0,
      let D := C.atLevel N (i.val + 1)
      let φ := scalarLampertiPrimitive D.a c
      φ (P.path t ω 0) - φ z.val = W t ω - W 0 ω + ∫ r in Ioc (0 : ℝ) (t : ℝ),
        scalarDiffusionGenerator D.a D.b φ (P.path r.toNNReal ω 0)) :
    HasScalarBrownianFamilyRepresentation J (C.atLevel N (i.val + 1)) z.val P := by
  let D := C.atLevel N (i.val + 1)
  let R := scalarRegularOfPositive J D h.1
  obtain ⟨E, ⟨S⟩⟩ := exists_scalar_interior_family_of_regular hW G hWa hInd hNull R z.property
  have hY : ∀ᵐ ω ∂P.law, Continuous (fun t => P.path t ω 0) ∧ P.path 0 ω 0 = z.val := by
    filter_upwards [P.continuous, hInitial] with ω hp hi using ⟨(continuous_apply _).comp hp, hi⟩
  have hSame := scalarInteriorFamily_path_eq_of_lamperti_additive R
    (CanonicalCommonEntrance.drift_lipschitz D).lipschitzOnWith
    (CanonicalCommonEntrance.dualDrift_lipschitz D).lipschitzOnWith hc S
    (levelLifetime_eq_top_of_standing_univ h i S) hY hEquation
  exact ⟨W, hW, G, hWa, hInd, hNull, E, S, hSame⟩


/-- The same process on the explicit ambient measure completion. The
filtration is carried over verbatim. A separate null augmentation can be
used while constructing the Brownian driver. -/
def Process.onCompletion {N : ℕ} (P : Process Ω N) :
    Process (NullMeasurableSpace Ω P.law) N where
  law := P.law.completion
  probabilityLaw := completion_probability P.law
  filtration := completionFiltration P.filtration P.law
  path := fun t ω => P.path t ω
  adapted := P.adapted
  continuous := P.continuous

/-- Passing to the explicit ambient completion leaves the whole-path
pushforward measure equal on the original trajectory space. -/
theorem Process.onCompletion_trajectoryLaw {N : ℕ} (P : Process Ω N) :
    P.onCompletion.law.map P.onCompletion.trajectory = P.law.map P.trajectory := by
  have hForget := measurePreserving_completion_id (μ := P.law)
  change P.law.completion.map (P.trajectory ∘ completionForget P.law) =
    P.law.map P.trajectory
  rw [← Measure.map_map P.measurable_trajectory hForget.measurable, hForget.map_eq]

universe u

section Reference

variable {Ξ : Type} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {B₀ : ℝ≥0 → Ξ → ℝ} {hB₀ : IsBrownianReal B₀ ν} {F₀ : Filtration ℝ≥0 mΞ}
  {hBa₀ : StronglyAdapted F₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (F₀ s) ν}

/-- A completed-basis Brownian representation suffices for equality of the
original trajectory law with the checked reference. -/
theorem scalarTrajectoryLaw_eq_actual_of_completedBrownianFamily
    {J : Interval} {C : Coefficients} {N : ℕ} {p : ℝ}
    {E : ScalarInteriorExhaustion J.carrier p} (h : Standing J C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB₀ F₀ hBa₀ hind₀)
    (hNull : ∀ A : Set Ξ, MeasurableSet A → ν A = 0 → MeasurableSet[F₀ 0] A)
    (P : Process Ω 1) (z : J.carrier)
    (hRep : HasScalarBrownianFamilyRepresentation J (C.atLevel N (i.val + 1)) z.val
      P.onCompletion) :
    let Q := nonarrivingFamilyProcess (H.interior z)
      (levelLifetime_eq_top_of_standing h i (H.interior z))
    P.law.map P.trajectory = Q.law.map Q.trajectory := by
  obtain ⟨W, hW, G, hWa, hInd, hNullP, D, S, hPath⟩ := hRep
  exact P.onCompletion_trajectoryLaw.symm.trans
    (scalarTrajectoryLaw_eq_actual_of_brownianFamily h i H hNull
      P.onCompletion z W hW G hWa hInd hNullP S hPath)

/-- The natural-filtration martingale in Proposition 3.5 descends to the
original process once its completion has the scalar Brownian representation. -/
theorem backwardFlowMartingale_of_completedBrownianFamily
    {J : Interval} {C : Coefficients} {N : ℕ} {p : ℝ}
    {E : ScalarInteriorExhaustion J.carrier p} (h : Standing J C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB₀ F₀ hBa₀ hind₀)
    (hNull : ∀ A : Set Ξ, MeasurableSet A → ν A = 0 → MeasurableSet[F₀ 0] A)
    (P : Process Ω 1) (z : J.carrier)
    (hRep : HasScalarBrownianFamilyRepresentation J (C.atLevel N (i.val + 1)) z.val
      P.onCompletion) (f : Polynomial ℂ) :
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow (C.atLevel N (i.val + 1)) (-(t : ℝ) : ℂ) f).eval (P.path t ω 0 : ℂ))
      P.naturalFiltration P.law := by
  obtain ⟨W, hW, G, hWa, hInd, hNullP, D, S, hPath⟩ := hRep
  apply P.naturalMartingale_of_trajectoryLaw_eq P.onCompletion P.onCompletion_trajectoryLaw.symm
    (fun t y => (polynomialFlow (C.atLevel N (i.val + 1)) (-(t : ℝ) : ℂ) f).eval (y 0 : ℂ))
    (fun _ => (polynomial_test_continuous _).stronglyMeasurable)
  exact backwardFlowMartingale_of_brownianFamily h i H hNull P.onCompletion z
    W hW G hWa hInd hNullP S hPath f

/-- A representation theorem on the explicit completion of each admissible
basis closes the original scalar path-law identification obligation. -/
theorem scalarPathLawIdentification_of_completedBrownianRepresentation
    {J : Interval} {C : Coefficients} {N : ℕ} {p : ℝ}
    {E : ScalarInteriorExhaustion J.carrier p} (h : Standing J C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB₀ F₀ hBa₀ hind₀)
    (hNull : ∀ A : Set Ξ, ν A = 0 → MeasurableSet[F₀ 0] A)
    (hp : p ∈ J.carrier) {k : ℝ} (hk : 0 < k)
    (hRep : ∀ {Γ : Type u} [MeasurableSpace Γ] {z : ℝ}, z ∈ J.carrier →
      ∀ P : Process Γ 1, IsScalarDiffusion J (C.atLevel N (i.val + 1)) z P →
        HasScalarBrownianFamilyRepresentation J (C.atLevel N (i.val + 1)) z P.onCompletion) :
    ScalarPathLawIdentification.{u} J (C.atLevel N (i.val + 1))
      (constructedScalarTransitions h i H hNull hp hk) := by
  intro Γ mΓ z hz P hP
  have hLaw := scalarTrajectoryLaw_eq_actual_of_completedBrownianFamily h i H
    (fun A _ hA => hNull A hA) P ⟨z, hz⟩ (hRep hz P hP)
  change P.law.map P.trajectory = (actualCanonicalScalarLaw h i H hp z).law.map
    (actualCanonicalScalarLaw h i H hp z).trajectory
  rw [actualCanonicalScalarLaw_of_mem h i H hp z hz]
  exact hLaw.trans ((nonarrivingFamilyProcess (H.interior ⟨z, hz⟩)
    (levelLifetime_eq_top_of_standing h i (H.interior ⟨z, hz⟩))).canonicalScalarProcess_trajectoryLaw
      hNull).symm

end Reference

#print axioms scalarStoppedPrefix_eq_of_lamperti_additive
#print axioms scalarInteriorFamily_path_eq_of_lamperti_additive
#print axioms hasScalarBrownianFamilyRepresentation_of_lamperti_additive
#print axioms Process.onCompletion_trajectoryLaw
#print axioms scalarTrajectoryLaw_eq_actual_of_completedBrownianFamily
#print axioms backwardFlowMartingale_of_completedBrownianFamily
#print axioms scalarPathLawIdentification_of_completedBrownianRepresentation

end ExactSolIPS
