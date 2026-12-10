import ActualVandermondeMarkovProcessConsumer
import ConstructedPaperProcessesConsumer
import CanonicalContourConsumer

open Filter Set MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

/-- The path and correlation conclusions from the actual entrance Markov
law. Their proof uses the exact chronological FDD, so the local dynamics
can be identified separately on the same process. -/
def HasVandermondePathAndCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p)
    (x : Fin N → ℝ) (P : Process Ω N) : Prop :=
  (∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω)) ∧
  HasTransitions P Q.transition ∧
  ∀ {M : ℕ}, 0 < M → ∀ (times : Fin M → ℝ≥0), StrictMono times → (∀ a, 0 < times a) →
    ∀ (pC : DensityExtension p) (γ : Fin M → ℝ → Contour),
    (∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y)) →
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2)

theorem HasTransitions.hasVandermondePathAndCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : HasTransitions P Q.transition)
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω = x ∧ ∀ t > 0, strictChamber I (P.path t ω))
    (hx : Direction.up.chamber I x) (hN : 0 < N)
    (hDet : ∀ t > 0, ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p) (hCK : ScalarDensityChapmanKolmogorov I p.density) :
    HasVandermondePathAndCorrelations Q x P := by
  refine ⟨hPath,hP,?_⟩
  intro M hM
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  intro times ht hpos pC γ hγ
  obtain ⟨F,hF⟩ := p.exists_confluentNewtonRows x hx.1 (fun a => (times a : ℝ))
    (fun a => by exact_mod_cast hpos a)
  have hGrid := Q.hasGridCorrelations_confluentNewton hN (Nat.succ_pos m) x hx times ht hpos F hF
    (fun z hz => Q.hasNewtonGridCorrelations z hz times ht hpos hDet hMoment hCK)
  have hNewton := HasDeterminantalCorrelations.of_gridLaw times _
    (hP.finiteObservationArray_entranceLaw hPath hx times ht hpos) hGrid
  exact hNewton.admissibleContour_of_confluentNewton pC x hx times ht hpos F hF γ hγ

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- The continuous Markov realization of (24), including all mixed starts,
has the exact corrected (28) at every admissible contour. The scalar rows
are constructed from Standing, with no additional law-identification input. -/
theorem exists_constructedVandermondePathAndCorrelations
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C (n+1) p),
      ∀ x, Direction.up.chamber I x → ∃ P : Process C(ℝ≥0,Fin (n+1) → ℝ) (n+1),
        HasVandermondePathAndCorrelations Q x P := by
  let i : Fin (n+1) := Fin.last n
  let D := ipsEdgeSourceData_of_standing h
  let p := (ipsEdge_constructedLevelTransitions h) i
  let H := constructedRankFamily D i
  let hNull := (constructedBrownianDrivers_contract (Fin (n+1))).2.2.2.2.2
  have hLaw (t : ℝ≥0) (z : I.carrier) : p.coordinateKernel t z.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel (n+1) (i.val+1)) h.1) (z,t) :=
    constructedScalarTransitions_coordinateKernel h i H hNull D.anchor_mem one_pos t z
  have hL1 := canonicalScalar_startDerivativeLocalL1_of_coordinateLaw h i p H hNull
    D.anchor_mem one_pos (fun t _ z => hLaw t z)
  obtain ⟨hDet,hMoment,hCK⟩ := canonicalScalar_newtonInputs_of_coordinateLaw (N := n+1) h i p H hNull
    D.anchor_mem one_pos (fun t _ z => hLaw t z)
  obtain ⟨Q,hQ⟩ := ipsEdge_constructedLevel_positiveTimeDoobPaths (N := n) h i
  have hGoal :
      ∃ (q : ScalarTransitions I (C.atLevel (n+1) (i.val+1)))
        (Q : NoncollidingSemigroup I (C.atLevel (n+1) (i.val+1)) (n+1) q),
         ∀ x, Direction.up.chamber I x → ∃ P : Process C(ℝ≥0,Fin (n+1) → ℝ) (n+1),
           HasVandermondePathAndCorrelations Q x P := by
    refine ⟨p,Q,?_⟩
    intro x hx
    have hContinuous := (hQ x hx).attachZero hx hL1 hMoment (Nat.succ_pos n) hDet
    obtain ⟨P,hPath,hMarkov⟩ := hContinuous.exists_markovProcess hx
    exact ⟨P,hMarkov.hasVandermondePathAndCorrelations hPath hx (Nat.succ_pos n) hDet hMoment hCK⟩
  have hTop : C.atLevel (n+1) (i.val+1) = C := by
    cases C
    simp [i,Coefficients.atLevel]
  rwa [hTop] at hGoal

#print axioms HasTransitions.hasVandermondePathAndCorrelations
#print axioms exists_constructedVandermondePathAndCorrelations

end ExactSolIPS
