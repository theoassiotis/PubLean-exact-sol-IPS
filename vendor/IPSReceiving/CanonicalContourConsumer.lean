import CanonicalNewtonInputsConsumer
import NewtonEntranceConsumer
import ExactSolIPS.ArbitraryNewtonContour

open Filter MeasureTheory ProbabilityTheory Set
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

noncomputable section

namespace ExactSolIPS

/-- The factorial-correlation conclusion in the Theorem 1.9,
for all weak starts and all admissible contours. The three scalar inputs
must refer to the same Lebesgue density used in the process semigroup. -/
theorem IsNoncolliding.hasAdmissibleContourNewtonCorrelations
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients} {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {p : ScalarTransitions I C} {Q : NoncollidingSemigroup I C N p}
    {x : Fin N → ℝ} {P : Process Ω N} (hP : IsNoncolliding Q x P)
    (hx : Direction.up.chamber I x) (times : Fin M → ℝ≥0)
    (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (hDet : ∀ t > 0, ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density)
    (pC : DensityExtension p) (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y)) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨F,hF,hNewton⟩ := hP.hasConfluentNewtonCorrelations hN hx times ht hpos hDet hMoment hCK
  exact hNewton.admissibleContour_of_confluentNewton pC x hx times ht hpos F hF γ hγ

section Canonical

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- Definition 1.1 at the top level supplies the scalar inputs for (24)
with the unshifted generator. -/
theorem canonicalScalar_topNewtonInputs_of_coordinateLaw {L N : ℕ} (hL : 0 < L)
    (h : Standing I C L) (p : ScalarTransitions I C)
    (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
      p.coordinateKernel t x.val = H.kernel (scalarRegularOfPositive I C h.1) (x,t)) :
    (∀ (t : ℝ), 0 < t → ∀ x : Fin N → ℝ, strictChamber I x →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t x) ∧
    PolynomialDensityAgreement I C p ∧ ScalarDensityChapmanKolmogorov I p.density := by
  let i : Fin L := ⟨L-1,by omega⟩
  have hIndex : i.val+1 = L := by dsimp [i]; omega
  have hTop : C.atLevel L (i.val+1) = C := by
    rw [hIndex]
    cases C
    simp [Coefficients.atLevel]
  let D := C.atLevel L (i.val+1)
  have hInput : ∀ (hD : ∀ x ∈ I.carrier, 0 < D.a x) (q : ScalarTransitions I D)
      (K : LifetimeScalarKernelFamily D.a D.b E hB F hBa hind),
      (∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier,
        q.coordinateKernel t x.val = K.kernel (scalarRegularOfPositive I D hD) (x,t)) →
      (∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
        0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant q.density t z) ∧
      PolynomialDensityAgreement I D q ∧ ScalarDensityChapmanKolmogorov I q.density := by
    intro _ q K hK
    exact canonicalScalar_newtonInputs_of_coordinateLaw h i q K hNull hc hk hK
  have he : D = C := hTop
  rw [he] at hInput
  exact hInput h.1 p H hLaw

/-- The implication of corrected Theorem 1.9 for a supplied
noncolliding realization and analytic scalar extension. The explicit
canonical coordinate-measure comparison supplies all scalar law inputs. -/
theorem theorem1_9_of_coordinateLaw
    {Ξ : Type*} [MeasurableSpace Ξ] {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (h : Standing I C N) (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p)
    (H : LifetimeScalarKernelFamily C.a C.b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ z : I.carrier,
      p.coordinateKernel t z.val = H.kernel (scalarRegularOfPositive I C h.1) (z,t))
    (x : Fin N → ℝ) (hx : Direction.up.chamber I x) (P : Process Ξ N) (hP : IsNoncolliding Q x P)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ a, 0 < times a)
    (pC : DensityExtension p) (γ : Fin M → ℝ → Contour)
    (hγ : ∀ a y, y ∈ I.carrier → AdmissibleContour x (pC.region (times a) y) (γ a y)) :
    HasDeterminantalCorrelations I P times (fun u v =>
      contourKernel pC x (newtonNumerator x) (γ u.1 u.2) (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨hDet,hMoment,hCK⟩ := canonicalScalar_topNewtonInputs_of_coordinateLaw (N := N)
    hN h p H hNull hc hk hLaw
  exact hP.hasAdmissibleContourNewtonCorrelations hN hM hx times ht hpos hDet hMoment hCK pC γ hγ

end Canonical

end ExactSolIPS

#print axioms ExactSolIPS.IsNoncolliding.hasAdmissibleContourNewtonCorrelations
#print axioms ExactSolIPS.canonicalScalar_topNewtonInputs_of_coordinateLaw
#print axioms ExactSolIPS.theorem1_9_of_coordinateLaw
