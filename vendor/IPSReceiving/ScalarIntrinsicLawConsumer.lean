import ExactSolIPS.NaturalPathMartingale
import ExactSolIPS.ScalarDensityComposition
import ScalarFellerConsumer
import ActualBackwardFlowConsumer
import InterlacingDiffusions.Stochastic.ScalarWeakLaw.LifetimeWeakLaw
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawExhaustion

/-! The receiving coordinate-kernel identification from an actual Brownian
interior-family representation. The representation of an arbitrary intrinsic
`HasDynamics` process remains explicit. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarWeakLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

/-- Measurable representatives let exact laws pass through coordinatewise
almost-sure eventual agreement without completing either ambient measure.
This is the measurable specialization of the exhaustion argument. -/
private theorem identDistrib_pi_of_measurable_eventually_coordinate_eq
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : ℕ → Ω → ι → ℝ} {Y : ℕ → Ξ → ι → ℝ}
    {f : Ω → ι → ℝ} {g : Ξ → ι → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hf : Measurable f) (hg : Measurable g) (hLaw : ∀ n, IdentDistrib (X n) (Y n) μ ν)
    (hXf : ∀ i, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω i = f ω i)
    (hYg : ∀ i, ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, Y n ω i = g ω i) :
    IdentDistrib f g μ ν := by
  apply MatrixBougerol.JointInMeasureConvergence.identDistrib_of_finite_restrictions
    (fun i ω => f ω i) (fun i ω => g ω i) hf.aemeasurable hg.aemeasurable
  intro s
  let read : (ι → ℝ) → s → ℝ := s.restrict
  have hRead : Measurable read := Measurable.of_eval fun i => measurable_pi_apply i.val
  refine ⟨(hRead.comp hf).aemeasurable,(hRead.comp hg).aemeasurable,?_⟩
  apply Measure.ext
  intro A hA
  change (Measure.map (read ∘ f) μ) A = (Measure.map (read ∘ g) ν) A
  rw [Measure.map_apply (hRead.comp hf) hA,Measure.map_apply (hRead.comp hg) hA]
  have hxf : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, read (X n ω) = read (f ω) := by
    filter_upwards [ae_all_iff.mpr (fun i : s => hXf i.val)] with ω hω
    exact (eventually_all.mpr hω).mono fun _ he => funext he
  have hyg : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, read (Y n ω) = read (g ω) := by
    filter_upwards [ae_all_iff.mpr (fun i : s => hYg i.val)] with ω hω
    exact (eventually_all.mpr hω).mono fun _ he => funext he
  have hp := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    atTop ((hRead.comp hf) hA) (fun n => (hRead.comp (hX n)) hA)
    (hxf.mono fun ω he => he.mono fun n hn => by change read (X n ω) ∈ A ↔ read (f ω) ∈ A; rw [hn])
  have hq := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    atTop ((hRead.comp hg) hA) (fun n => (hRead.comp (hY n)) hA)
    (hyg.mono fun ω he => he.mono fun n hn => by change read (Y n ω) ∈ A ↔ read (g ω) ∈ A; rw [hn])
  have he (n : ℕ) : μ ((read ∘ X n) ⁻¹' A) = ν ((read ∘ Y n) ⁻¹' A) := by
    rw [← Measure.map_apply (hRead.comp (hX n)) hA,
      ← Measure.map_apply (hRead.comp (hY n)) hA,((hLaw n).comp hRead).map_eq]
  simp_rw [he] at hp
  exact tendsto_nhds_unique hp hq

section Lifetime

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ξ → ℝ}
  (hB : IsBrownianReal B μ) (hW : IsBrownianReal W ν)
  (F : Filtration ℝ≥0 mΩ) (G : Filtration ℝ≥0 mΞ)
  (hBa : StronglyAdapted F B) (hWa : StronglyAdapted G W)
  (hindB : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ)
  (hindW : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) ν)
  (hNullB : ∀ U : Set Ω, MeasurableSet U → μ U = 0 → MeasurableSet[F 0] U)
  (hNullW : ∀ U : Set Ξ, MeasurableSet U → ν U = 0 → MeasurableSet[G 0] U)
  {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  {x : ℝ}

include hNullB hNullW R

/-- Compact stopped joint weak uniqueness determines the whole nonarriving
scalar path law on arbitrary supplied Brownian bases sharing an exhaustion. -/
theorem scalarLifetime_trajectory_identDistrib_same_exhaustion
    {E : ScalarInteriorExhaustion I x}
    (S : ScalarInteriorFamily μ B hB F hBa hindB a b E)
    (T : ScalarInteriorFamily ν W hW G hWa hindW a b E)
    (hS : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) (hT : ∀ᵐ ω ∂ν, T.lifetime ω = ⊤) :
    IdentDistrib (fun ω t => S.path t ω) (fun ω t => T.path t ω) μ ν := by
  let X (n : ℕ) (ω : Ω) := pathStop (E.lower n) (E.upper n) (scalarInteriorHorizon n)
    (fun t => (S.prefix_data n).path t ω)
  let Y (n : ℕ) (ω : Ξ) := pathStop (E.lower n) (E.upper n) (scalarInteriorHorizon n)
    (fun t => (T.prefix_data n).path t ω)
  have hX (n : ℕ) : Measurable (X n) :=
    (pathStop_measurable _ _ _).comp (Measurable.of_eval fun t =>
      (((S.prefix_data n).adapted t).mono (F.le t)).measurable)
  have hY (n : ℕ) : Measurable (Y n) :=
    (pathStop_measurable _ _ _).comp (Measurable.of_eval fun t =>
      (((T.prefix_data n).adapted t).mono (G.le t)).measurable)
  have hLaw (n : ℕ) : IdentDistrib (X n) (Y n) μ ν := by
    obtain ⟨A,D,hAl,huD,hAD⟩ := E.outer_margin R.isOpen R.ordConnected n
    have h := regular_bounded_stopped_joint_identDistrib hB hW F G hBa hWa hindB hindW
      hNullB hNullW R A (E.lower n) x (E.upper n) D hAl (E.lower_initial n)
      (E.upper_initial n) huD hAD (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)
      (S.prefix_data n) (T.prefix_data n) (S.noise_cap n) (T.noise_cap n)
      (S.noise_bound n) (T.noise_bound n)
    apply identDistrib_congr (h.comp measurable_snd)
    · exact Eventually.of_forall fun ω => funext fun t =>
        (pathStop_eq _ _ _ _ _ ((S.prefix_data n).continuous_path ω)).symm
    · exact Eventually.of_forall fun ω => funext fun t =>
        (pathStop_eq _ _ _ _ _ ((T.prefix_data n).continuous_path ω)).symm
  apply identDistrib_pi_of_measurable_eventually_coordinate_eq hX hY
    (Measurable.of_eval fun t => ((S.path_adapted t).mono (F.le t)).measurable)
    (Measurable.of_eval fun t => ((T.path_adapted t).mono (G.le t)).measurable) hLaw
  · intro t
    filter_upwards [hS,S.consistency_event,S.path_prefix] with ω hTop hCon hPrefix
    obtain ⟨k,hk⟩ := (S.clock_lt_lifetime_coverage ω t).mp (hTop ▸ WithTop.coe_lt_top t)
    filter_upwards [eventually_ge_atTop k] with n hn
    have htn : t ≤ S.clock n ω := hk.le.trans (hCon k n hn).1
    dsimp only [X]
    rw [pathStop_eq _ _ _ _ _ ((S.prefix_data n).continuous_path ω)]
    change (S.prefix_data n).path (min t (S.clock n ω)) ω = _
    rw [min_eq_left htn]
    exact (hPrefix n t htn).symm
  · intro t
    filter_upwards [hT,T.consistency_event,T.path_prefix] with ω hTop hCon hPrefix
    obtain ⟨k,hk⟩ := (T.clock_lt_lifetime_coverage ω t).mp (hTop ▸ WithTop.coe_lt_top t)
    filter_upwards [eventually_ge_atTop k] with n hn
    have htn : t ≤ T.clock n ω := hk.le.trans (hCon k n hn).1
    dsimp only [Y]
    rw [pathStop_eq _ _ _ _ _ ((T.prefix_data n).continuous_path ω)]
    change (T.prefix_data n).path (min t (T.clock n ω)) ω = _
    rw [min_eq_left htn]
    exact (hPrefix n t htn).symm

/-- Whole nonarriving path laws also agree when the supplied Brownian
realizations use different compact exhaustions. -/
theorem scalarLifetime_trajectory_identDistrib
    {E D : ScalarInteriorExhaustion I x}
    (S : ScalarInteriorFamily μ B hB F hBa hindB a b E)
    (T : ScalarInteriorFamily ν W hW G hWa hindW a b D)
    (hS : ∀ᵐ ω ∂μ, S.lifetime ω = ⊤) (hT : ∀ᵐ ω ∂ν, T.lifetime ω = ⊤) :
    IdentDistrib (fun ω t => S.path t ω) (fun ω t => T.path t ω) μ ν := by
  obtain ⟨T₀⟩ := exists_regular_family_for_exhaustion hW G hWa hindW hNullW R E
  have hSame := ScalarInteriorFamily.lifetime_path_unique_of_regular R T T₀
  have hT₀ : ∀ᵐ ω ∂ν, T₀.lifetime ω = ⊤ := by
    filter_upwards [hSame,hT] with ω he ht
    exact he.1.symm.trans ht
  have hLaw := scalarLifetime_trajectory_identDistrib_same_exhaustion hB hW F G hBa hWa
    hindB hindW hNullB hNullW R S T₀ hS hT₀
  apply identDistrib_congr hLaw (Eventually.of_forall fun _ => rfl)
  filter_upwards [hSame,hT] with ω he ht
  funext t
  exact (he.2 t (ht ▸ WithTop.coe_lt_top t)).symm

end Lifetime

section Actual

variable {Ω : Type} {Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ}
  {E : ScalarInteriorExhaustion I.carrier c}

/-- Universe-polymorphic form of the scalar nonarrival bridge. The receiving
realization may live on any sample type allowed by the statements. -/
theorem levelLifetime_eq_top_of_standing_univ
    {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {W : ℝ≥0 → Ξ → ℝ} {hW : IsBrownianReal W ν} {G : Filtration ℝ≥0 mΞ}
    {hWa : StronglyAdapted G W}
    {hInd : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) ν}
    {I : Interval} {C : Coefficients} {N : ℕ} (h : Standing I C N) (i : Fin N)
    {x : ℝ} {D : ScalarInteriorExhaustion I.carrier x}
    (S : ScalarInteriorFamily ν W hW G hWa hInd
      (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b D) :
    ∀ᵐ ω ∂ν, S.lifetime ω = ⊤ := by
  let A := C.atLevel N (i.val + 1)
  have hA : ∀ y ∈ I.carrier, 0 < A.a y := h.1
  obtain ⟨c,hc,hEnds⟩ := h.2
  have hSigma (e : End) : fellerSigma I A c e = ⊤ :=
    (hEnds i e).elim And.left And.left
  exact S.lifetime_eq_top_ae_of_both_fellerSigma_eq_top (scalarRegularOfPositive I A hA)
    hc one_pos hc ((lowerSigma_eq_paper I A hA hc).trans (hSigma End.lower))
    ((upperSigma_eq_paper I A hA hc).trans (hSigma End.upper))

/-- The actual scalar law is independent of its Brownian probability space
and compact exhaustion, after the two Feller nonarrival tests remove killing. -/
theorem scalarCoordinateMarginal_eq_actual_of_brownianFamily
    (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, MeasurableSet U → μ U = 0 → MeasurableSet[F 0] U)
    (P : Process Ξ 1) (x : I.carrier)
    (W : ℝ≥0 → Ξ → ℝ) (hW : IsBrownianReal W P.law)
    (G : Filtration ℝ≥0 mΞ) (hWa : StronglyAdapted G W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) P.law)
    (hNullP : ∀ U : Set Ξ, MeasurableSet U → P.law U = 0 → MeasurableSet[G 0] U)
    {D : ScalarInteriorExhaustion I.carrier x.val}
    (S : ScalarInteriorFamily P.law W hW G hWa hInd
        (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b D)
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 = S.path t ω)
    (t : ℝ≥0) :
    Measure.map (fun ω => P.path t ω 0) P.law =
      H.kernel (scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1) (x,t) := by
  let R := scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1
  have hInfinite := levelLifetime_eq_top_of_standing_univ h i S
  have hSurvive : ∀ᵐ ω ∂P.law, ω ∈ {ω | (t : WithTop ℝ≥0) < S.lifetime ω} := by
    filter_upwards [hInfinite] with ω hω
    simp only [hω, WithTop.coe_lt_top]
  have hKilled : S.killedLaw t = Measure.map (S.path t) P.law := by
    rw [ScalarInteriorFamily.killedLaw, Measure.restrict_eq_self_of_ae_mem hSurvive]
  calc
    _ = Measure.map (S.path t) P.law := Measure.map_congr (hPath.mono fun ω hω => hω t)
    _ = S.killedLaw t := hKilled.symm
    _ = (H.interior x).killedLaw t :=
      regular_lifetime_killedLaw_eq hW hB G F hWa hBa hInd hind hNullP hNull R S (H.interior x) t
    _ = _ := rfl

/-- A Brownian interior-family representation gives the whole IPS trajectory
law, using actual stopped joint uniqueness rather than one-time marginals. -/
theorem scalarTrajectoryLaw_eq_actual_of_brownianFamily
    (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, MeasurableSet U → μ U = 0 → MeasurableSet[F 0] U)
    (P : Process Ξ 1) (x : I.carrier)
    (W : ℝ≥0 → Ξ → ℝ) (hW : IsBrownianReal W P.law)
    (G : Filtration ℝ≥0 mΞ) (hWa : StronglyAdapted G W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) P.law)
    (hNullP : ∀ U : Set Ξ, MeasurableSet U → P.law U = 0 → MeasurableSet[G 0] U)
    {D : ScalarInteriorExhaustion I.carrier x.val}
    (S : ScalarInteriorFamily P.law W hW G hWa hInd
      (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b D)
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 = S.path t ω) :
    let Q := nonarrivingFamilyProcess (H.interior x)
      (levelLifetime_eq_top_of_standing h i (H.interior x))
    P.law.map P.trajectory = Q.law.map Q.trajectory := by
  let Q := nonarrivingFamilyProcess (H.interior x)
    (levelLifetime_eq_top_of_standing h i (H.interior x))
  let embed : (ℝ≥0 → ℝ) → ℝ≥0 → Fin 1 → ℝ := fun z t _ => z t
  have hEmbed : Measurable embed := Measurable.of_eval fun t => Measurable.of_eval fun _ =>
    measurable_pi_apply t
  have hLaw := (scalarLifetime_trajectory_identDistrib hW hB G F hWa hBa hInd hind
    hNullP hNull (scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1) S (H.interior x)
    (levelLifetime_eq_top_of_standing_univ h i S)
    (levelLifetime_eq_top_of_standing h i (H.interior x))).comp hEmbed
  have hP : P.trajectory =ᵐ[P.law] (fun ω => embed (fun t => S.path t ω)) := by
    filter_upwards [hPath] with ω hω
    funext t j
    rw [Fin.eq_zero j]
    exact hω t
  have hQ : (fun ω => embed (fun t => (H.interior x).path t ω)) = Q.trajectory := rfl
  change P.law.map P.trajectory = Q.law.map Q.trajectory
  rw [Measure.map_congr hP]
  exact hLaw.map_eq

/-- Proposition 3.5 for every scalar realization supplied with an actual
Brownian lifetime-family representation. No density or Markov premise is added. -/
theorem backwardFlowMartingale_of_brownianFamily
    (h : Standing I C N) (i : Fin N)
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, MeasurableSet U → μ U = 0 → MeasurableSet[F 0] U)
    (P : Process Ξ 1) (x : I.carrier)
    (W : ℝ≥0 → Ξ → ℝ) (hW : IsBrownianReal W P.law)
    (G : Filtration ℝ≥0 mΞ) (hWa : StronglyAdapted G W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) P.law)
    (hNullP : ∀ U : Set Ξ, MeasurableSet U → P.law U = 0 → MeasurableSet[G 0] U)
    {D : ScalarInteriorExhaustion I.carrier x.val}
    (S : ScalarInteriorFamily P.law W hW G hWa hInd
      (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b D)
    (hPath : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 = S.path t ω) (f : Polynomial ℂ) :
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow (C.atLevel N (i.val + 1)) (-(t : ℝ) : ℂ) f).eval (P.path t ω 0 : ℂ))
      P.naturalFiltration P.law := by
  let Q := nonarrivingFamilyProcess (H.interior x)
    (levelLifetime_eq_top_of_standing h i (H.interior x))
  have hLaw := scalarTrajectoryLaw_eq_actual_of_brownianFamily h i H hNull P x W hW G hWa hInd hNullP S hPath
  apply P.naturalMartingale_of_trajectoryLaw_eq Q hLaw
    (fun t y => (polynomialFlow (C.atLevel N (i.val + 1)) (-(t : ℝ) : ℂ) f).eval (y 0 : ℂ))
    (fun _ => (polynomial_test_continuous _).stronglyMeasurable)
  exact actualBackwardFlowMartingale h i H
    (scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1) hNull x f

/-- The exact scalar coordinate comparison used by both edge-law adapters
follows from a Brownian interior-family realization of the chosen scalar law. -/
theorem ScalarTransitions.coordinateKernel_eq_actual_of_brownianFamily
    (h : Standing I C N) (i : Fin N)
    (p : ScalarTransitions I (C.atLevel N (i.val + 1)))
    (H : LifetimeScalarKernelFamily (C.atLevel N (i.val + 1)).a
      (C.atLevel N (i.val + 1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, MeasurableSet U → μ U = 0 → MeasurableSet[F 0] U)
    (x : I.carrier)
    (W : ℝ≥0 → ScalarSample → ℝ) (hW : IsBrownianReal W (p.law x.val).law)
    (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace ScalarSample))
    (hWa : StronglyAdapted G W)
    (hInd : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) (p.law x.val).law)
    (hNullP : ∀ U : Set ScalarSample, MeasurableSet U →
      (p.law x.val).law U = 0 → MeasurableSet[G 0] U)
    {D : ScalarInteriorExhaustion I.carrier x.val}
    (S : ScalarInteriorFamily (p.law x.val).law W hW G hWa hInd
        (C.atLevel N (i.val + 1)).a (C.atLevel N (i.val + 1)).b D)
    (hPath : ∀ᵐ ω ∂(p.law x.val).law, ∀ t, (p.law x.val).path t ω 0 = S.path t ω)
    (t : ℝ≥0) :
    p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel N (i.val + 1)) h.1) (x,t) := by
  have hStart : ∀ᵐ ω ∂(p.law x.val).law, (p.law x.val).path 0 ω 0 = x.val :=
    ((p.dynamics x.val x.property).2).mono fun ω hω => hω.1
  rw [p.coordinateKernel_apply t x.val x.property,
    ← HasTransitions.scalar_marginal p (p.markov x.val x.property) x.property hStart t,
    Measure.map_map (measurable_pi_apply 0)
      (((p.law x.val).adapted t).mono ((p.law x.val).filtration.le t)).measurable]
  exact scalarCoordinateMarginal_eq_actual_of_brownianFamily h i H hNull
    (p.law x.val) x W hW G hWa hInd hNullP S hPath t

end Actual

#print axioms scalarLifetime_trajectory_identDistrib
#print axioms scalarTrajectoryLaw_eq_actual_of_brownianFamily
#print axioms backwardFlowMartingale_of_brownianFamily
#print axioms scalarCoordinateMarginal_eq_actual_of_brownianFamily
#print axioms ScalarTransitions.coordinateKernel_eq_actual_of_brownianFamily

end ExactSolIPS
