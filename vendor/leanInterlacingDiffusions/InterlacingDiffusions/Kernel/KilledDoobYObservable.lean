module

public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Kernel.IndependentTiltFunctional
public import InterlacingDiffusions.Stochastic.IndependentTiltBrownian

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- The survival-gated density is a function of the lower observation
once the joint clock and the lower clock agree. -/
theorem nnrealKilledDoobMeasure_eq_Y_observable_tilt {Ω A Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] {S : Set A}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → A) (τ : Ω → WithTop ℝ≥0)
    (v : S → Y) (H : Y → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (Yobs : Ω → Bool × Y)
    (hGate : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω ↔ (Yobs ω).1 = true)
    (hObs : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω →
      v (liveCarrierPath z₀ Z T ω) = (Yobs ω).2) :
    let wt (u : Bool × Y) := if u.1 = true then ((η T)⁻¹/H (v z₀))*H u.2 else 0
    nnrealKilledDoobMeasure P z₀ Z τ (H ∘ v) η T = P.withDensity (wt ∘ Yobs) := by
  intro wt
  unfold nnrealKilledDoobMeasure
  apply withDensity_congr_ae
  filter_upwards [hGate,hObs] with ω hm hy
  by_cases h : (T : WithTop ℝ≥0) < τ ω
  · have hmem : ω ∈ {ω | (T : WithTop ℝ≥0) < τ ω} := h
    simp only [indicator_of_mem hmem,Function.comp_apply,wt,hm.mp h,ite_true,hy h]
  · have hmem : ω ∉ {ω | (T : WithTop ℝ≥0) < τ ω} := h
    simp only [indicator_of_notMem hmem,Function.comp_apply,wt,ite_eq_right (h ∘ hm.mpr)]

/-- A checked unit-mass lower-only tilt preserves the original law of
the full independent X-noise observation. -/
theorem map_driver_eq_of_probability_Y_observable_tilt {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Xobs : Ω → X) (Yobs : Ω → Y) (hX : Measurable Xobs) (hY : Measurable Yobs)
    (w : Y → ℝ≥0∞) (hw : Measurable w) (hInd : IndepFun Xobs Yobs P)
    (hQ : Q = P.withDensity (w ∘ Yobs)) :
    Q.map Xobs = P.map Xobs ∧ IndepFun Xobs Yobs Q := by
  have hmass : ∫⁻ y, w y ∂P.map Yobs = 1 := by
    rw [lintegral_map hw hY]
    have hm := measure_univ (μ := Q)
    rw [hQ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
    exact hm
  refine ⟨?_,?_⟩
  · rw [hQ]
    exact independent_tilt_first_law P Xobs Yobs w hX hY hw hInd hmass
  · rw [hQ]
    exact independent_tilt_indepFun P Xobs Yobs w hX hY hw hInd hmass

end InterlacingDiffusions
