import ConstructedScalarTransitionsConsumer

/-! Exact remaining intrinsic-to-Brownian law-identification obligation.
These are explicit conditional results, not representation axioms. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

universe u

/-- An actual Brownian interior-family realization of the receiving scalar
coordinate, on a filtration that may enlarge its original natural filtration.
Only ambient-measurable null sets are required at time zero here. -/
def HasScalarBrownianFamilyRepresentation {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (I : Interval) (C : Coefficients) (x : ℝ) (P : Process Ω 1) : Prop :=
  ∃ W : ℝ≥0 → Ω → ℝ, ∃ hW : IsBrownianReal W P.law,
  ∃ G : Filtration ℝ≥0 mΩ, ∃ hWa : StronglyAdapted G W,
  ∃ hInd : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (G s) P.law,
  (∀ A : Set Ω, MeasurableSet A → P.law A = 0 → MeasurableSet[G 0] A) ∧
  ∃ D : ScalarInteriorExhaustion I.carrier x,
  ∃ S : ScalarInteriorFamily P.law W hW G hWa hInd C.a C.b D,
    ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 = S.path t ω

/-- Precise unproved representation target for arbitrary intrinsic
scalar solutions. Strict positivity excludes zero variance on the live interval. -/
def IntrinsicScalarBrownianRepresentationGoal (I : Interval) (C : Coefficients) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {x : ℝ}, x ∈ I.carrier →
    ∀ P : Process Ω 1, IsScalarDiffusion I C x P → HasScalarBrownianFamilyRepresentation I C x P

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {N : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
  (h : Standing I C N) (i : Fin N)
  (H : LifetimeScalarKernelFamily (C.atLevel N (i.val+1)).a
    (C.atLevel N (i.val+1)).b E hB F hBa hind)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
  (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)

/-- The exact missing representation target suffices for scalar path-law
identification against the fully constructed receiving scalar transitions. -/
theorem scalarPathLawIdentification_of_brownianRepresentation
    (hRep : IntrinsicScalarBrownianRepresentationGoal.{u} I (C.atLevel N (i.val+1))) :
    ScalarPathLawIdentification.{u} I (C.atLevel N (i.val+1))
      (constructedScalarTransitions h i H hNull hc hk) := by
  intro Ξ mΞ x hx P hP
  obtain ⟨W,hW,G,hWa,hInd,hNullP,D,S,hPath⟩ := hRep hx P hP
  have hLaw := scalarTrajectoryLaw_eq_actual_of_brownianFamily h i H
    (fun A _ hA => hNull A hA) P ⟨x,hx⟩ W hW G hWa hInd hNullP S hPath
  change P.law.map P.trajectory = (actualCanonicalScalarLaw h i H hc x).law.map
    (actualCanonicalScalarLaw h i H hc x).trajectory
  rw [actualCanonicalScalarLaw_of_mem h i H hc x hx]
  exact hLaw.trans ((nonarrivingFamilyProcess (H.interior ⟨x,hx⟩)
    (levelLifetime_eq_top_of_standing h i (H.interior ⟨x,hx⟩))).canonicalScalarProcess_trajectoryLaw hNull).symm

include h H hNull in
/-- The same representation target closes Proposition 3.5 for every intrinsic
realization, with no independent density or Markov identification hypothesis. -/
theorem backwardFlowMartingale_of_scalarBrownianRepresentation
    (hRep : IntrinsicScalarBrownianRepresentationGoal.{u} I (C.atLevel N (i.val+1))) :
    BackwardFlowMartingale.{u} I (C.atLevel N (i.val+1)) := by
  intro Ξ mΞ f x hx P hP
  obtain ⟨W,hW,G,hWa,hInd,hNullP,D,S,hPath⟩ := hRep hx P hP
  exact backwardFlowMartingale_of_brownianFamily h i H (fun A _ hA => hNull A hA)
    P ⟨x,hx⟩ W hW G hWa hInd hNullP S hPath f

#print axioms scalarPathLawIdentification_of_brownianRepresentation
#print axioms backwardFlowMartingale_of_scalarBrownianRepresentation

end ExactSolIPS
