module

public import ExactSolIPS.PolynomialMilestone
public import ExactSolIPS.TransitionExpectations
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ExactSolIPS

noncomputable section

theorem polynomial_test_continuous (f : Polynomial ℂ) :
    Continuous (fun y : Fin 1 → ℝ => f.eval (y 0 : ℂ)) :=
  f.continuous.comp (Complex.continuous_ofReal.comp (continuous_apply 0))

/-- A real nonnegative weight converts the actual density-measure moment
into the complex polynomial-weighted Bochner integral. -/
theorem polynomial_integral_withDensity (μ : Measure ℝ) (d : ℝ → ℝ)
    (hMeas : AEMeasurable d μ) (hNonneg : 0 ≤ᵐ[μ] d) (f : Polynomial ℂ) :
    let g := fun y : ℝ => f.eval (y : ℂ)
    let ν := μ.withDensity (fun y => ENNReal.ofReal (d y))
    (Integrable g ν ↔ Integrable (fun y => (d y : ℂ) * g y) μ) ∧
      (∫ y, g y ∂ν) = ∫ y, (d y : ℂ) * g y ∂μ := by
  dsimp only
  let g : ℝ → ℂ := fun y => f.eval (y : ℂ)
  let ρ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (d y)
  have hρ : AEMeasurable ρ μ := hMeas.ennreal_ofReal
  have hρTop : ∀ᵐ y ∂μ, ρ y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hWeight : (fun y => (ρ y).toReal • g y) =ᵐ[μ] fun y => (d y : ℂ) * g y := by
    filter_upwards [hNonneg] with y hy
    rw [show (ρ y).toReal = d y from ENNReal.toReal_ofReal hy]
    rfl
  constructor
  · rw [integrable_withDensity_iff_integrable_smul₀' hρ hρTop]
    exact integrable_congr hWeight
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hρ hρTop]
    exact integral_congr_ae hWeight

theorem ScalarTransitions.polynomial_integral_eq_density
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : x ∈ I.carrier) (f : Polynomial ℂ) :
    let g := fun y : ℝ => f.eval (y : ℂ)
    let fₓ := fun y : ℝ => (p.density t x y : ℂ) * g y
    (Integrable (fun z : Fin 1 → ℝ => g (z 0)) (p.transition t (fun _ => x)) ↔
      IntegrableOn fₓ I.carrier volume) ∧
    (∫ z : Fin 1 → ℝ, g (z 0) ∂(p.transition t (fun _ => x))) =
      ∫ y in I.carrier, fₓ y := by
  dsimp only
  let g : ℝ → ℂ := fun y => f.eval (y : ℂ)
  have htR : 0 < (t : ℝ) := ht
  have hCont : ContinuousOn (fun y => p.density t x y) I.carrier :=
    (p.smooth t htR).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx, hy⟩)
  have hNonneg : 0 ≤ᵐ[volume.restrict I.carrier] (fun y => p.density t x y) :=
    (ae_restrict_mem I.measurableSet_carrier (μ := volume)).mono fun y hy => p.nonnegative t htR x hx y hy
  have hWeight := polynomial_integral_withDensity (volume.restrict I.carrier) (p.density t x)
    (hCont.aemeasurable I.measurableSet_carrier) hNonneg f
  have hG : Continuous g := f.continuous.comp Complex.continuous_ofReal
  have hCoord : Measurable (fun z : Fin 1 → ℝ => z 0) := measurable_pi_apply 0
  constructor
  · change Integrable (g ∘ fun z : Fin 1 → ℝ => z 0) (p.transition t (fun _ => x)) ↔ _
    rw [← integrable_map_measure (g := g) hG.aestronglyMeasurable hCoord.aemeasurable,
      p.densityFormula t ht x hx]
    exact hWeight.1
  · rw [← integral_map hCoord.aemeasurable (f := g) hG.aestronglyMeasurable,
      p.densityFormula t ht x hx]
    exact hWeight.2

theorem Process.naturalFiltration_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (t : ℝ≥0) : P.naturalFiltration t ≤ P.filtration t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (P.path s) inferInstance) ≤ P.filtration t
  exact iSup₂_le fun s hst =>
    ((P.adapted s).measurable.mono (P.filtration.mono hst) le_rfl).comap_le

theorem Process.naturalFiltration_stronglyAdapted {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) : StronglyAdapted P.naturalFiltration P.path :=
  Filtration.stronglyAdapted_natural (fun t => (P.adapted t).mono (P.filtration.le t))

/-- Proposition 3.5 for a realization identified with the scalar transition
law. Its stochastic inputs are exactly the Markov identity and Lemma 3.3. -/
theorem backwardFlow_martingale_of_transitions
    {Ω : Type*} [MeasurableSpace Ω] {I : Interval} {C : Coefficients}
    (p : ScalarTransitions I C) (hDensity : PolynomialDensityAgreement I C p)
    (hComp : PolynomialFlowComposition C)
    {x : ℝ} (hx : x ∈ I.carrier) {P : Process Ω 1}
    (hPath : ∀ᵐ ω ∂P.law, P.path 0 ω 0 = x ∧ ∀ t, P.path t ω 0 ∈ I.carrier)
    (hTransitions : HasTransitions P p.transition) (f : Polynomial ℂ) :
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow C (-(t : ℝ) : ℂ) f).eval (P.path t ω 0 : ℂ))
      P.naturalFiltration P.law := by
  let : IsProbabilityMeasure P.law := P.probabilityLaw
  let q : ℝ≥0 → Polynomial ℂ := fun t => polynomialFlow C (-(t : ℝ) : ℂ) f
  let M : ℝ≥0 → Ω → ℂ := fun t ω => (q t).eval (P.path t ω 0 : ℂ)
  have hStart : ∀ᵐ ω ∂P.law, P.path 0 ω 0 = x := hPath.mono (fun _ h => h.1)
  have hInterior : ∀ᵐ ω ∂P.law, ∀ t, P.path t ω 0 ∈ I.carrier := hPath.mono (fun _ h => h.2)
  have hAdapted : StronglyAdapted P.naturalFiltration M := fun t =>
    (polynomial_test_continuous (q t)).comp_stronglyMeasurable
      (P.naturalFiltration_stronglyAdapted t)
  have hInt (t : ℝ≥0) : Integrable (M t) P.law := by
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
    · subst t
      refine (integrable_const ((q 0).eval (x : ℂ))).congr ?_
      filter_upwards [hStart] with ω hω using by simp only [M, hω]
    · have h := (p.polynomial_integral_eq_density t ht x hx (q t)).1.mpr
        (hDensity (q t) t ht x hx).1
      rw [← hTransitions.scalar_marginal p hx hStart t] at h
      exact (integrable_map_measure (polynomial_test_continuous (q t)).measurable.aestronglyMeasurable
        (((P.adapted t).measurable.mono (P.filtration.le t) le_rfl).aemeasurable)).mp h
  refine ⟨hAdapted, ?_⟩
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hst'
  · rw [condExp_of_stronglyMeasurable (P.naturalFiltration.le s) (hAdapted s) (hInt s)]
  have hgap : 0 < t - s := tsub_pos_of_lt hst'
  have hgap' : s + (t - s) = t := add_tsub_cancel_of_le hst
  have htm : condExp (P.filtration s) P.law (M t) =ᵐ[P.law] M s := by
    have hmarkov := hTransitions.scalar_condExp p hInterior s (t - s)
      (polynomial_test_continuous (q t)).measurable.stronglyMeasurable
      (f := fun y => (q t).eval (y 0 : ℂ)) (by simpa only [hgap', M] using hInt t)
    rw [hgap'] at hmarkov
    refine hmarkov.trans ?_
    filter_upwards [hInterior] with ω hω
    have hState : P.path s ω = (fun _ => P.path s ω 0) := by
      ext i
      rw [Fin.eq_zero i]
    have hgapR : 0 < ((t - s : ℝ≥0) : ℝ) := hgap
    rw [hState, (p.polynomial_integral_eq_density (t - s) hgap _ (hω s) (q t)).2,
      ← (hDensity (q t) ((t - s : ℝ≥0) : ℝ) hgapR _ (hω s)).2]
    have htime : ((t - s : ℝ≥0) : ℝ) + -(t : ℝ) = -(s : ℝ) := by
      rw [NNReal.coe_sub hst]
      ring
    change (polynomialFlow C ((t - s : ℝ≥0) : ℝ)
      (polynomialFlow C (-(t : ℝ) : ℂ) f)).eval (P.path s ω 0 : ℂ) =
        (polynomialFlow C (-(s : ℝ) : ℂ) f).eval (P.path s ω 0 : ℂ)
    rw [hComp]
    norm_cast
    rw [htime]
  refine (condExp_condExp_of_le (P.naturalFiltration_le s) (P.filtration.le s)
    (μ := P.law) (f := M t)).symm.trans ?_
  refine (condExp_congr_ae htm).trans ?_
  rw [condExp_of_stronglyMeasurable (P.naturalFiltration.le s) (hAdapted s) (hInt s)]

/-- Proposition 3.5 for the canonical scalar realization, conditional on
Lemma 3.3 and the polynomial flow composition law. -/
theorem ScalarTransitions.backwardFlow_martingale
    {I : Interval} {C : Coefficients} (p : ScalarTransitions I C)
    (hDensity : PolynomialDensityAgreement I C p) (hComp : PolynomialFlowComposition C)
    (x : ℝ) (hx : x ∈ I.carrier) (f : Polynomial ℂ) :
    Martingale (fun (t : ℝ≥0) ω =>
      (polynomialFlow C (-(t : ℝ) : ℂ) f).eval ((p.law x).path t ω 0 : ℂ))
      (p.law x).naturalFiltration (p.law x).law :=
  backwardFlow_martingale_of_transitions p hDensity hComp hx (p.dynamics x hx).2 (p.markov x hx) f

end
end ExactSolIPS
