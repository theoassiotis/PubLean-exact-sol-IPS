import ActualPearsonKernelStartAnalyticConsumer
import ExactSolIPS.AdmissibleContourExistence
import VandermondeZeroDynamicsConstructedConsumer

/-! Consume the constructed analytic extension and choose the common
contour in the corrected correlation formula (28). -/

open Set MeasureTheory
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExactSolIPS

universe u

/-- Under the original model hypotheses the corrected Theorem 1.9 comes
with its holomorphic density extension and one common contour. -/
theorem theorem1_9_exists_common_contour
    {Ω : Type u} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {I : Interval} {C : Coefficients} (h : Standing I C N)
    (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ)
    (hx : Direction.up.chamber I x) (P : Process Ω N) (hP : IsNoncolliding Q x P)
    (times : Fin M → ℝ≥0) (ht : StrictMono times) (hpos : ∀ i, 0 < times i) :
    ∃ (pC : DensityExtension p) (γ : Contour),
      (∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ) ∧
      HasDeterminantalCorrelations I P times (fun u v =>
        contourKernel pC x (newtonNumerator x) γ (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨pC,hRegion⟩ := p.exists_densityExtension_region_independent_of_terminal hN h
  obtain ⟨γ,hγ⟩ := pC.exists_common_admissibleContour hRegion hN x hx.1 times hpos
  exact ⟨pC,γ,hγ,theorem1_9_proposed_of_intrinsicScalarLaw hN hM I C h p Q x hx P hP
    times ht hpos pC (fun _ _ => γ) hγ⟩

/-- Standing supplies the continuous weak-start Doob process and the
corrected correlations with a constructed extension and a common
admissible contour for each observation grid. -/
theorem exists_constructedVandermonde_with_analytic_contour
    {I : Interval} {C : Coefficients} {n : ℕ} (h : Standing I C (n+1)) :
    ∃ (p : ScalarTransitions I C) (Q : NoncollidingSemigroup I C (n+1) p)
      (pC : DensityExtension p), ∀ x, Direction.up.chamber I x →
        ∃ S : Set C(ℝ≥0,Fin (n+1) → ℝ), ∃ P : Process S (n+1),
          IsNoncolliding Q x P ∧
          ∀ {M : ℕ}, 0 < M → ∀ times : Fin M → ℝ≥0, StrictMono times → (∀ i, 0 < times i) →
            ∃ γ : Contour,
              (∀ i y, y ∈ I.carrier → AdmissibleContour x (pC.region (times i) y) γ) ∧
              HasDeterminantalCorrelations I P times (fun u v =>
                contourKernel pC x (newtonNumerator x) γ (times u.1) u.2 (times v.1) v.2) := by
  obtain ⟨p,Q,hPQ⟩ := exists_constructedVandermondeNoncollidingAndCorrelations h
  obtain ⟨pC,hRegion⟩ := p.exists_densityExtension_region_independent_of_terminal (Nat.succ_pos n) h
  refine ⟨p,Q,pC,fun x hx => ?_⟩
  obtain ⟨S,P,hP,_⟩ := hPQ x hx
  refine ⟨S,P,hP,fun {M} hM times ht hpos => ?_⟩
  obtain ⟨γ,hγ⟩ := pC.exists_common_admissibleContour hRegion (Nat.succ_pos n) x hx.1 times hpos
  exact ⟨γ,hγ,theorem1_9_proposed_of_intrinsicScalarLaw (Nat.succ_pos n) hM I C h p Q x hx P hP
    times ht hpos pC (fun _ _ => γ) hγ⟩

#print axioms theorem1_9_exists_common_contour
#print axioms exists_constructedVandermonde_with_analytic_contour

end ExactSolIPS
