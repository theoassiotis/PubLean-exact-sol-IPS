import ExactSolIPS.NewtonEntranceContour
import NewtonGridConsumer

open MeasureTheory Set
open scoped NNReal

namespace ExactSolIPS
noncomputable section

/-- The real form of (89) for any weakly ordered physical start, including
multiple clusters of coinciding particles. The sign, moment and convolution
inputs refer to the same scalar density as the process law. -/
theorem IsNoncolliding.hasConfluentNewtonCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N m : ℕ}
    (hN : 0 < N) {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (hx : Direction.up.chamber I x) (times : Fin (m+1) → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (hDet : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density) :
    ∃ F, HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F ∧
      HasDeterminantalCorrelations I P times (fun u v =>
        (newtonSpaceTimeKernelWithRows p x (fun a => (times a : ℝ)) F u v : ℂ)) := by
  obtain ⟨F,hF⟩ := p.exists_confluentNewtonRows x hx.1 (fun a => (times a : ℝ))
    (fun i => by exact_mod_cast hpos i)
  refine ⟨F,hF,hP.hasDeterminantalCorrelations_of_entranceGrid hx times ht hpos _ ?_⟩
  apply Q.hasGridCorrelations_confluentNewton hN (Nat.succ_pos m) x hx times ht hpos F hF
  intro z hz
  exact Q.hasNewtonGridCorrelations z hz times ht hpos hDet hMoment hCK

/-- The corrected Theorem 1.9 formula on positively oriented analytic
circles, for every weakly ordered physical start of the system. -/
theorem IsNoncolliding.hasPositiveCircleNewtonCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N m : ℕ}
    (hN : 0 < N) {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (hx : Direction.up.chamber I x) (times : Fin (m+1) → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (hDet : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (pC : DensityExtension p) (c : Fin (m+1) → ℝ → ℂ) (R : Fin (m+1) → ℝ → ℝ)
    (hR : ∀ a y, y ∈ I.carrier → 0 < R a y)
    (hDisc : ∀ a y, y ∈ I.carrier → Metric.closedBall (c a y) (R a y) ⊆ pC.region (times a) y)
    (hNodes : ∀ a y, y ∈ I.carrier → ∀ j, (x j : ℂ) ∈ Metric.ball (c a y) (R a y)) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (positiveCircleContour (c u.1 u.2) (R u.1 u.2))
        (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨F,hF,hNewton⟩ := hP.hasConfluentNewtonCorrelations hN hx times ht hpos hDet hMoment hCK
  exact HasDeterminantalCorrelations.positiveCircleContour_of_confluentNewton
    pC x hx times ht hpos F hF c R hR hDisc hNodes hNewton

/-- Theorem 1.9 in the contour convention, conditional on the
precise arbitrary-contour residue theorem and the three scalar law inputs. -/
theorem IsNoncolliding.hasContourNewtonCorrelations_of_residues
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N m : ℕ}
    (hN : 0 < N) {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (hx : Direction.up.chamber I x) (times : Fin (m+1) → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (hDet : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (pC : DensityExtension p) (γ : Fin (m+1) → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y))
    (hRes : ∀ F, HasConfluentNewtonRows p x (fun a => (times a : ℝ)) F →
      HasConfluentNewtonPrefixResidueIdentities pC x times γ F) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨F,hF,hNewton⟩ := hP.hasConfluentNewtonCorrelations hN hx times ht hpos hDet hMoment hCK
  apply HasDeterminantalCorrelations.contourKernel_of_confluentNewton
    pC x times ht F γ hγ _ (hRes F hF) hNewton
  intro a y hy i
  exact contourIntegrable_prefix_of_admissible pC (times a) (by exact_mod_cast hpos a)
    y hy x (γ a y) (hγ a y hy) i

#print axioms IsNoncolliding.hasConfluentNewtonCorrelations
#print axioms IsNoncolliding.hasPositiveCircleNewtonCorrelations
#print axioms IsNoncolliding.hasContourNewtonCorrelations_of_residues

end
end ExactSolIPS
