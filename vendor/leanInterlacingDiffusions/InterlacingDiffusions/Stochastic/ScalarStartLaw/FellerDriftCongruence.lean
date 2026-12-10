module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! Changing a drift at excluded endpoints or outside the actual domain
does not change any of the scale-speed tests or the actual absorbed path. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions

theorem ScalarDiffusionRegularOn.fellerTests_eq_of_eqOn_drift
    {a b d : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (h : EqOn b d I) {c k q : ℝ} (hc : c ∈ I) (hq : q ∈ I) :
    scalarFellerLowerSigma a b I c k q = scalarFellerLowerSigma a d I c k q ∧
    scalarFellerUpperSigma a b I c k q = scalarFellerUpperSigma a d I c k q ∧
    scalarFellerLowerN a b I c k q = scalarFellerLowerN a d I c k q ∧
    scalarFellerUpperN a b I c k q = scalarFellerUpperN a d I c k q := by
  have hs : EqOn (scalarScaleDensity a b c k) (scalarScaleDensity a d c k) I := by
    intro x hx
    have he : (∫ y in c..x, b y / a y) = ∫ y in c..x, d y / a y := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [h (R.ordConnected.uIcc_subset hc hx hy)]
    simp only [scalarScaleDensity,he]
  have hm : EqOn (scalarSpeedDensity a b c k) (scalarSpeedDensity a d c k) I := by
    intro x hx
    rw [scalarSpeedDensity,scalarSpeedDensity,hs hx]
  have hsP : EqOn (scalarScalePrimitive a b c k) (scalarScalePrimitive a d c k) I := by
    intro x hx
    apply intervalIntegral.integral_congr
    exact hs.mono (R.ordConnected.uIcc_subset hc hx)
  have hmP : EqOn (scalarSpeedPrimitive a b c k) (scalarSpeedPrimitive a d c k) I := by
    intro x hx
    apply intervalIntegral.integral_congr
    exact hm.mono (R.ordConnected.uIcc_subset hc hx)
  refine ⟨?_,?_,?_,?_⟩
  · apply setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Iic)
    intro x hx
    dsimp only
    rw [hs hx.1,hmP hq,hmP hx.1]
  · apply setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Ici)
    intro x hx
    dsimp only [scalarFellerIntegrand]
    rw [hs hx.1,hmP hq,hmP hx.1]
  · apply setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Iic)
    intro x hx
    dsimp only
    rw [hm hx.1,hsP hq,hsP hx.1]
  · apply setLIntegral_congr_fun (R.isOpen.measurableSet.inter measurableSet_Ici)
    intro x hx
    dsimp only
    rw [hm hx.1,hsP hq,hsP hx.1]

namespace Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The same actual stopped paths with a drift agreeing in the original
interior. Their Brownian integrals, clocks, and terminal trace are retained. -/
def congrDrift (h : EqOn b d I) : ScalarInteriorFamily P B hB ℱ hBa hind a d E := by
  let Q (n : ℕ) : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) d
      (E.lower n) (E.upper n) x (scalarInteriorHorizon n) := {
    F.prefix_data n with
    drift_prefix := by
      filter_upwards [(F.prefix_data n).drift_prefix] with ω hω t ht
      exact (hω t ht).trans (h (E.inside n
        ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
          (E.lower_initial n) (E.upper_initial n) ω ht)))
  }
  exact ⟨Q,F.noise_cap,F.noise_bound,F.consistent⟩

theorem congrDrift_absorbedLaw (h : EqOn b d I) (t : ℝ≥0) :
    (F.congrDrift h).absorbedLaw t = F.absorbedLaw t := rfl

end Stochastic.ScalarInteriorFamily
end InterlacingDiffusions
