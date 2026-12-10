import LocalMartingaleTransportConsumer
import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock

/-! A bounded stopped test depends only on a finite continuous prefix.
Agreement on that exact prefix transports the earlier-event martingale
identity to the assembled all-time path law. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The natural filtration of the ambient continuous positions. -/
def continuousPositionFiltration (E : Type*) [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0,E)) :=
  Filtration.natural (fun t (p : C(ℝ≥0,E)) => p t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

theorem continuousPositionFiltration_adapted :
    StronglyAdapted (continuousPositionFiltration E) (fun t (p : C(ℝ≥0,E)) => p t) :=
  Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- A continuous path map that reads only the available positions is
measurable from the source past to the canonical past. -/
theorem continuousPositionFiltration_map_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (f : Ω → C(ℝ≥0,E)) (hF : StronglyAdapted F (fun t ω => f ω t)) (t : ℝ≥0) :
    @Measurable Ω C(ℝ≥0,E) (F t) (continuousPositionFiltration E t) f := by
  rw [continuousPositionFiltration,Filtration.natural_eq_comap]
  apply measurable_iff_comap_le.mpr
  rw [MeasurableSpace.comap_comp]
  apply measurable_iff_comap_le.mp
  change @Measurable Ω (Iic t → E) (F t) _ (fun ω r => f ω r.val)
  exact @Measurable.of_eval Ω (Iic t) (fun _ => E) (F t) (fun _ => inferInstance)
    _ fun r => ((hF r).mono (F.mono r.property)).measurable

/-- Equal finite-prefix laws preserve a bounded-prefix martingale. The
earlier event remains an observation in its genuine natural filtration. -/
theorem martingale_of_equal_continuous_prefix_law
    {μ ν : Measure C(ℝ≥0,E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (hLaw : μ.map (restrict n) = ν.map (restrict n))
    {U : ℝ≥0 → C(ℝ≥0,E) → ℝ}
    (hPrefix : ∀ t p q, (∀ r : ℝ≥0, r ≤ n → p r = q r) → U t p = U t q)
    (hLate : ∀ t ≥ (n : ℝ≥0), ∀ p, U t p = U n p)
    (hM : Martingale U (continuousPositionFiltration E) μ) :
    Martingale U (continuousPositionFiltration E) ν := by
  let e := extendByConstant (H := E) (n : ℝ≥0) ∘ restrict n
  have hm : Measurable e := (measurable_extendByConstant (n : ℝ≥0)).comp (measurable_restrict n)
  have hmeq : μ.map e = ν.map e := by
    unfold e
    rw [← Measure.map_map (measurable_extendByConstant (n : ℝ≥0)) (measurable_restrict n),hLaw,
      Measure.map_map (measurable_extendByConstant (n : ℝ≥0)) (measurable_restrict n)]
  have he (p : C(ℝ≥0,E)) (r : ℝ≥0) (hr : r ≤ n) : e p r = p r := by
    exact (extendByConstant_apply_of_le _ hr).trans rfl
  have hφ {φ : C(ℝ≥0,E) → ℝ} (hmφ : Measurable φ) (heφ : ∀ p, φ (e p) = φ p) :
      (Integrable φ μ ↔ Integrable φ ν) ∧ (∫ p, φ p ∂μ) = ∫ p, φ p ∂ν := by
    have heq : φ ∘ e = φ := funext heφ
    have hi (ξ : Measure C(ℝ≥0,E)) : Integrable φ (ξ.map e) ↔ Integrable φ ξ := by
      have h := integrable_map_measure (μ := ξ) hmφ.aestronglyMeasurable hm.aemeasurable
      rw [heq] at h
      exact h
    have hI (ξ : Measure C(ℝ≥0,E)) : (∫ p, φ p ∂ξ.map e) = ∫ p, φ p ∂ξ := by
      calc
        _ = ∫ p, (φ ∘ e) p ∂ξ := integral_map hm.aemeasurable hmφ.aestronglyMeasurable
        _ = _ := by rw [heq]
    exact ⟨(hi μ).symm.trans (hmeq ▸ (hi ν)), (hI μ).symm.trans (hmeq ▸ hI ν)⟩
  let G := continuousPositionFiltration E
  have hUa := hM.stronglyAdapted
  have hUm (t : ℝ≥0) : Measurable (U t) := ((hUa t).mono (G.le t)).measurable
  have hUi (t : ℝ≥0) : Integrable (U t) ν :=
    (hφ (hUm t) fun p => hPrefix t (e p) p (he p)).1.mp (hM.integrable t)
  refine ⟨hUa,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (G.le s) (hUi t)
    (fun _ _ _ => (hUi s).integrableOn) ?_ (hUa s).aestronglyMeasurable
  intro A hA _
  by_cases hs : s ≤ (n : ℝ≥0)
  · have hmA : MeasurableSet A := G.le s _ hA
    have hA' := hA
    change MeasurableSet[continuousPositionFiltration E s] A at hA'
    rw [continuousPositionFiltration,Filtration.natural_eq_comap] at hA'
    obtain ⟨V,_,hV⟩ := hA'
    have hAe (p : C(ℝ≥0,E)) : e p ∈ A ↔ p ∈ A := by
      rw [← hV]
      change (fun r : Iic s => e p r) ∈ V ↔ (fun r : Iic s => p r) ∈ V
      rw [show (fun r : Iic s => e p r) = (fun r : Iic s => p r) from
        funext fun r => he p r (r.property.trans hs)]
    have hI (u : ℝ≥0) : (∫ p in A, U u p ∂μ) = ∫ p in A, U u p ∂ν := by
      rw [← integral_indicator hmA,← integral_indicator hmA]
      apply (hφ ((hUm u).indicator hmA) ?_).2
      intro p
      by_cases hp : p ∈ A
      · rw [indicator_of_mem ((hAe p).mpr hp),indicator_of_mem hp]
        exact hPrefix u (e p) p (he p)
      · rw [indicator_of_notMem (fun h => hp ((hAe p).mp h)),indicator_of_notMem hp]
    rw [← hI s,← hI t]
    exact hM.setIntegral_eq hst hA
  · have hsn : (n : ℝ≥0) ≤ s := le_of_not_ge hs
    simp only [hLate s hsn,hLate t (hsn.trans hst)]

#print axioms martingale_of_equal_continuous_prefix_law

end ExactSolIPS
