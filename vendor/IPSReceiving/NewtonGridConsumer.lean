import ExactSolIPS.NewtonEntranceCorrelation
import NewtonMarkedEstimates

open MeasureTheory Set InfiniteDyson
open scoped BigOperators NNReal ENNReal

namespace ExactSolIPS
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The semigroup's grid law is a probability measure, with no
process realization in the hypotheses. -/
theorem NoncollidingSemigroup.isProbabilityMeasure_entranceObservationLaw
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) (m : ℕ) :
    IsProbabilityMeasure (Q.entranceObservationLaw τ x m) := by
  let := Q.isProbabilityMeasure_entranceHistoryLaw τ x hx m
  change IsProbabilityMeasure (Measure.map (chainHistoryArrayEquiv N m) (Q.entranceHistoryLaw τ x m))
  exact (Measure.isProbabilityMeasure_map_iff (chainHistoryArrayEquiv N m).measurable.aemeasurable).mpr
    inferInstance

/-- Strict-start symmetrization of the actual semigroup grid measure.
All scalar sign information is the a.e. output of the killed-law producer. -/
theorem NoncollidingSemigroup.hasLabelledNewtonGridDensity
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (τ : ℕ → ℝ≥0) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (x : Fin N → ℝ) (hx : strictChamber I x) (m : ℕ)
    (hDet : ∀ (k : ℕ) (z : Fin N → ℝ), strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z) :
    HasLabelledGridDensity (Q.entranceObservationLaw τ x (m+1))
      (labelledNewtonArrayDensity I C p.density τ x) := by
  let := Q.isProbabilityMeasure_entranceObservationLaw τ x ⟨hx.1,hx.2.monotone⟩ (m+1)
  have hNonnegative (k : ℕ) (z w : Fin N → ℝ) (hz : strictChamber I z) (hw : strictChamber I w) :
      0 ≤ doobDensity C p.density (τ (k+1)-τ k) z w :=
    doobDensity_nonnegative_of_ae_determinant p _
      (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self k))) z w hz hw (hDet k z hz)
  have hLaw : Q.entranceObservationLaw τ x (m+1) =
      (Measure.pi fun _ : Fin (m+1) => orderedRowMeasure I N).withDensity
        (fun y => ENNReal.ofReal (physicalNewtonArrayDensity I C p.density τ x y)) := by
    rw [Q.entranceObservationLaw_strictNewtonDensity τ hτ hτ₀ x hx m hNonnegative]
    apply withDensity_congr_ae
    filter_upwards [ae_observationArray_strictChamber I N (m+1)] with y hy
    have hphys : ∀ k i, y k i ∈ I.carrier := fun k => (hy k).1
    simp only [physicalNewtonArrayDensity,physicalArrayDensity,ite_eq_left hphys]
  apply hasLabelledGridDensity_of_orderedLaw _ _ hLaw
    (measurable_physicalNewtonArrayDensity p τ hτ x hx.1).aemeasurable
    (ae_nonnegative_physicalNewtonArrayDensity p τ x hx hNonnegative)
    (fun σ y => physicalNewtonArrayDensity_rowPerm I C p.density τ x σ y)
  intro y hy
  classical
  simp only [physicalNewtonArrayDensity,physicalArrayDensity,ite_eq_right hy]

/-- The exact normalized real grid density is globally integrable with mass
one, established from a measure-level labelled density identity. -/
theorem integrable_integral_of_hasLabelledGridDensity {N M : ℕ}
    (μ : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (Fin M → Fin N → ℝ) → ℝ) (h : HasLabelledGridDensity μ ρ) :
    Integrable ρ ∧ (∫ y, ρ y) = 1 := by
  have hn := h (fun _ => (1:ℂ)) measurable_const ⟨1,fun _ => by simp⟩ (fun _ _ => rfl)
  have hnC : (∫ y, (ρ y : ℂ)) = 1 := by simpa using hn.symm
  have hnR : (∫ y, ρ y) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,hnC,Complex.ofReal_one]
  refine ⟨?_,hnR⟩
  by_contra hNot
  rw [integral_undef hNot] at hnR
  exact zero_ne_one hnR

/-- Strict-start Newton correlations of the actual semigroup grid,
without any strict-start SDE realization. The remaining inputs are precisely
scalar polynomial moments, scalar density composition, and killed determinant
nonnegativity. Mixed marked-chain integrability is derived by the scalar
estimates, not added as a hypothesis. -/
theorem NoncollidingSemigroup.hasNewtonGridCorrelations
    {I : Interval} {C : Coefficients} {N m : ℕ} {p : ScalarTransitions I C}
    (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) (hx : strictChamber I x)
    (times : Fin (m+1) → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (hDet : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z)
    (hMoment : PolynomialDensityAgreement I C p)
    (hCK : ScalarDensityChapmanKolmogorov I p.density) :
    HasGridCorrelations I (Q.entranceObservationLaw (finiteObservationSchedule times) x (m+1))
      (fun u v => (newtonSpaceTimeKernel p x (fun i => (times i : ℝ)) u v : ℂ)) := by
  let τ := finiteObservationSchedule times
  have hτ := strictMono_finiteObservationSchedule times ht hpos
  have hτ₀ := finiteObservationSchedule_zero times
  have hsign (k : ℕ) (z : Fin N → ℝ) (hz : strictChamber I z) :
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density (τ (k+1)-τ k) z :=
    hDet _ (sub_pos.mpr (by exact_mod_cast hτ (Nat.lt_succ_self k))) z hz
  let := Q.isProbabilityMeasure_entranceObservationLaw τ x ⟨hx.1,hx.2.monotone⟩ (m+1)
  have hLaw := Q.hasLabelledNewtonGridDensity τ hτ hτ₀ x hx m hsign
  have hρ := (integrable_integral_of_hasLabelledGridDensity _ _ hLaw).1
  have h := hasNewtonGridCorrelations_of_markedIntegrability _ x hx τ hτ hτ₀ hρ hLaw hMoment hCK
    (markedNewtonChainIntegrable_of_scalar p hMoment hCK x hx.1 τ hτ hτ₀ m)
  simpa only [τ,finiteObservationSchedule_observation] using h

#print axioms NoncollidingSemigroup.hasLabelledNewtonGridDensity
#print axioms NoncollidingSemigroup.hasNewtonGridCorrelations

end
end ExactSolIPS
