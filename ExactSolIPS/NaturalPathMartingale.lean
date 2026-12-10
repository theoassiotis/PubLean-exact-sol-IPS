module

public import ExactSolIPS.PolynomialDynkin

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ExactSolIPS

noncomputable section

/-- The whole trajectory, equipped with the product measurable space on its range. -/
def Process.trajectory {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (ω : Ω) (t : ℝ≥0) : Fin N → ℝ := P.path t ω

theorem Process.measurable_trajectory {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) : Measurable P.trajectory :=
  Measurable.of_eval fun t => ((P.adapted t).mono (P.filtration.le t)).measurable

/-- Equality in law of whole trajectories transfers a current-state martingale
on the natural filtration. The test can vary with time. -/
theorem Process.naturalMartingale_of_trajectoryLaw_eq
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (P : Process Ω N) (Q : Process Ξ N)
    (hLaw : P.law.map P.trajectory = Q.law.map Q.trajectory)
    (g : ℝ≥0 → (Fin N → ℝ) → E) (hg : ∀ t, StronglyMeasurable (g t))
    (hQ : Martingale (fun t ω => g t (Q.path t ω)) Q.naturalFiltration Q.law) :
    Martingale (fun t ω => g t (P.path t ω)) P.naturalFiltration P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let : IsProbabilityMeasure Q.law := Q.probabilityLaw
  let G (t : ℝ≥0) (z : ℝ≥0 → Fin N → ℝ) := g t (z t)
  have hG (t) : StronglyMeasurable (G t) := (hg t).comp_measurable (measurable_pi_apply t)
  have hInt (t) : Integrable (fun ω => g t (P.path t ω)) P.law := by
    apply (integrable_map_measure (g := G t) (hG t).aestronglyMeasurable
      P.measurable_trajectory.aemeasurable).mp
    rw [hLaw]
    exact (integrable_map_measure (hG t).aestronglyMeasurable
      Q.measurable_trajectory.aemeasurable).mpr (hQ.integrable t)
  have hAdapted : StronglyAdapted P.naturalFiltration (fun t ω => g t (P.path t ω)) :=
    fun t => (hg t).comp_measurable (P.naturalFiltration_stronglyAdapted t).measurable
  have hSet (t) {D : Set (ℝ≥0 → Fin N → ℝ)} (hD : MeasurableSet D) :
      (∫ ω in P.trajectory ⁻¹' D, g t (P.path t ω) ∂P.law) =
        ∫ ω in Q.trajectory ⁻¹' D, g t (Q.path t ω) ∂Q.law := by
    calc
      _ = ∫ z in D, G t z ∂(P.law.map P.trajectory) :=
        (setIntegral_map hD (hG t).aestronglyMeasurable P.measurable_trajectory.aemeasurable).symm
      _ = ∫ z in D, G t z ∂(Q.law.map Q.trajectory) := by rw [hLaw]
      _ = _ := setIntegral_map hD (hG t).aestronglyMeasurable Q.measurable_trajectory.aemeasurable
  refine ⟨hAdapted, fun s t hst => Filter.EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (P.naturalFiltration.le s) (hInt t)
    (fun _ _ _ => (hInt s).integrableOn) _ (hAdapted s).aestronglyMeasurable
  intro A hA _
  rw [Process.naturalFiltration, Filtration.natural_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let D : Set (ℝ≥0 → Fin N → ℝ) := (fun z (j : Iic s) => z j) ⁻¹' B
  have hD : MeasurableSet D := (Measurable.of_eval fun j : Iic s => measurable_pi_apply j.val) hB
  have hPast : MeasurableSet[Q.naturalFiltration s] (Q.trajectory ⁻¹' D) := by
    rw [Process.naturalFiltration, Filtration.natural_eq_comap]
    exact ⟨B, hB, rfl⟩
  exact (hSet s hD).trans ((hQ.setIntegral_eq hst hPast).trans (hSet t hD).symm)

universe u

/-- Scalar weak uniqueness on the whole path space, relative to the chosen
canonical family. -/
def ScalarPathLawIdentification (I : Interval) (C : Coefficients)
    (p : ScalarTransitions I C) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {x : ℝ}, x ∈ I.carrier →
    ∀ (P : Process Ω 1), IsScalarDiffusion I C x P →
      P.law.map P.trajectory = (p.law x).law.map (p.law x).trajectory

/-- Proposition 3.5 for every realization, assuming the polynomial Dynkin law
on the canonical family and scalar weak uniqueness on path space. -/
theorem backwardFlowMartingale_of_dynkin_and_pathLaw
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (hDynkin : PolynomialDynkinLaw p) (hLaw : ScalarPathLawIdentification.{u} I C p) :
    BackwardFlowMartingale.{u} I C := by
  intro Ω _ f x hx P hP
  exact P.naturalMartingale_of_trajectoryLaw_eq (p.law x) (hLaw hx P hP)
    (fun t y => (polynomialFlow C (-(t : ℝ) : ℂ) f).eval (y 0 : ℂ))
    (fun t => (polynomial_test_continuous _).stronglyMeasurable)
    (p.backwardFlow_martingale_of_dynkin hDynkin x hx f)

end
end ExactSolIPS
