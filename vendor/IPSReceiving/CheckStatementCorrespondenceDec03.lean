import CheckPrivateEndpoints
import CheckSection6Standing
import ConfluentObservationDensityConsumer
import ExactSolIPS.PolynomialFlowUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Type consumers and axiom diagnostics for the mathematical correspondence.
The public verification entry point is `scripts/verify.sh`. -/

open ExactSolIPS ExactSolIPS.Reuse MeasureTheory Polynomial
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped Interval

universe u

example : Theorem1_3.{u} := theorem1_3_intrinsic
example : Theorem1_5.{u} := theorem1_5_intrinsic
example : Theorem1_6.{u} := theorem1_6_intrinsic
example : Theorem1_9_proposed.{u} := theorem1_9_proposed_of_intrinsicScalarLaw

noncomputable section

/-- Test the literal oriented-integral representation (8) independently of
the triangular characterization of the polynomial. -/
private def nestedSourcePolynomialIntegral (x : ℕ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun z => ∫ y in z..(x n), nestedSourcePolynomialIntegral x (n - 1) k y

private theorem qPolynomial_eq_nestedSourceIntegral (x : ℕ → ℝ) (n k : ℕ) (z : ℝ) :
    (qPolynomial x n k).eval z = nestedSourcePolynomialIntegral x n k z := by
  induction k generalizing n z with
  | zero => simp [nestedSourcePolynomialIntegral]
  | succ k ih =>
    let p := qPolynomial x (n - 1) k
    let F := polynomialPrimitive p
    have hInt : IntervalIntegrable (fun y => p.eval y) volume z (x n) :=
      p.continuous.intervalIntegrable _ _
    have hDeriv (y : ℝ) : HasDerivAt (fun y => F.eval y) (p.eval y) y := by
      convert F.hasDerivAt (x := y) using 1
      simp [F]
    rw [nestedSourcePolynomialIntegral]
    simp_rw [← ih]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hDeriv y) hInt]
    simp [qPolynomial, F, p]

end

#print Coefficients.atLevel
#print Standing
#print IsReflected
#print HasDynamics
#print HasTransitions
#print ScalarTransitions
#print ScalarSample
#print HasFredholmValue
#print reflectedKernel
#print Theorem1_3
#print Theorem1_5
#print Theorem1_6
#print KilledBesselTransitions
#print besselHitFlow
#print besselKernel
#print besselKernelViaDiagonal
#print NoncollidingSemigroup
#print IsNoncolliding
#print CorrelationTest
#print factorialObservable
#print DensityExtension
#print AdmissibleContour
#print HasDeterminantalCorrelations
#print Theorem1_9With
#print contourKernel
#print HasStrongCanonicalRepulsiveRealization
#print Section6StandingReference
#print GTProposition31Conclusion

#check @ipsEdge_constructedLevelTransitions
#check @ipsEdge_constructed_determinantLaw
#check @ipsEdge_constructed_isReflected_fredholm_of_standing
#check @intrinsicLevelTransitions_coordinateKernel
#check @ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
#check @qPolynomial_existsUnique
#check @polynomialFlow_tendstoUniformlyOn_compact
#check @canonicalPolynomialDensityMoment_of_standing
#check @polynomialFlow_composition
#check @backwardFlowMartingale_of_standing
#check @actualEdge_reflectedAdjacentKernelIdentity_of_coordinateLaw
#check @integral_reflectedArrayDensity_rightEdge_borel
#check @integral_reflectedArrayDensity_leftEdge_borel
#check @reflectedPsi62Representation_of_adjacentIdentity
#check @reflectedBiorthogonality_of_localDomination
#check @bessel_standing
#check @intrinsicKilledBessel_coordinateLaw
#check @intrinsicKilledBessel_critical_hitPotential_jet
#check @theorem1_6_constructed
#check @vectorGenerator_vandermonde
#check @exists_constructedVandermonde_strongSDE
#check @NoncollidingSemigroup.entranceObservationLaw_strictNewtonDensity
#check @IsNoncolliding.exists_finiteObservationArray_confluentNewtonDensity_of_standing
#check @NoncollidingSemigroup.tendsto_entranceObservationLaw_integral
#check @NoncollidingSemigroup.hasNewtonGridCorrelations
#check @IsNoncolliding.hasConfluentNewtonCorrelations
#check @theorem1_9_exists_common_contour
#check @section6_existsStandingReference
#check @section6_proposition65_of_standing
#check @section6_lemma66_actualGibbs_of_standing
#check @section6_equation104_of_standing
#check @section6_proposition67_of_standing
#check @section6_proposition67_cancelled_of_standing
#check @section6_corollary68_same_array_of_standing

#print axioms theorem1_3_intrinsic
#print axioms theorem1_5_intrinsic
#print axioms theorem1_6_intrinsic
#print axioms theorem1_9_proposed_of_intrinsicScalarLaw
#print axioms backwardFlowMartingale_of_standing
#print axioms ipsEdge_constructed_isReflected_fredholm_of_standing
#print axioms ipsEdge_constructed_determinantLaw
#print axioms theorem1_6_constructed
#print axioms exists_constructedVandermonde_strongSDE
#print axioms IsNoncolliding.exists_finiteObservationArray_confluentNewtonDensity_of_standing
#print axioms qPolynomial_eq_nestedSourceIntegral
#print axioms ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
#print axioms theorem1_9_exists_common_contour
#print axioms section6_existsStandingReference
#print axioms section6_proposition65_of_standing
#print axioms section6_lemma66_actualGibbs_of_standing
#print axioms section6_equation104_of_standing
#print axioms section6_proposition67_of_standing
#print axioms section6_proposition67_cancelled_of_standing
#print axioms section6_corollary68_same_array_of_standing
