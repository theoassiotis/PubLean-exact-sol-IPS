module

public import InterlacingDiffusions.Kernel.RandomInitialKilledDoob
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

theorem ae_survives_under_nnrealKilledRandomInitialDoobMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E}
    (P : Measure Ω) (z₀ : S) (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (hτ : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω}) :
    ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T,
      ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) < τ ω := by
  have hSurv : ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T,
      (T : WithTop ℝ≥0) < τ ω := by
    rw [ae_iff]
    change nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T
      {ω | (T : WithTop ℝ≥0) < τ ω}ᶜ = 0
    unfold nnrealKilledRandomInitialDoobMeasure
    rw [withDensity_apply _ hτ.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hτ.compl] with ω hw
    exact indicator_of_notMem hw _
  exact hSurv.mono fun _ hω t ht => (WithTop.coe_le_coe.mpr ht).trans_lt hω

/-- A strictly ordered upper row under the original killed law implies
that the projected upper coordinate at the observation time is the
original X coordinate under the random-start Doob measure. -/
theorem ae_physicalUpperProjection_eq_under_randomInitialDoob
    {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ} {I : Set ℝ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (hI : IsOpen I) (P : Measure Ω) (z₀ : interlacingLiveSet weak I I)
    (x₀ : interiorStrictChamber I nx)
    (Z : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin ny → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (h : interlacingLiveSet weak I I → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞)
    (t T : ℝ≥0) (htT : t ≤ T)
    (hτ : ∀ u : ℝ≥0, MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω})
    (hZ : Measurable (liveCarrierPath z₀ Z t))
    (hLive : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → Z t ω ∈ interlacingLiveSet weak I I)
    (hRow : ∀ᵐ z ∂nnrealKilledCarrierMeasure P z₀ Z τ t, z.val.1 ∈ interiorStrictChamber I nx) :
    ∀ᵐ ω ∂nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T,
      (physicalUpperProjection x₀ (liveCarrierPath z₀ Z t ω)).val = (Z t ω).1 := by
  let Q := nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hM : MeasurableSet {z : interlacingLiveSet weak I I | z.val.1 ∈ interiorStrictChamber I nx} :=
    (measurable_fst.comp measurable_subtype_coe) (isOpen_interiorStrictChamber hI nx).measurableSet
  have hRow' : ∀ᵐ ω ∂P.restrict {ω | (t : WithTop ℝ≥0) < τ ω},
      (liveCarrierPath z₀ Z t ω).val.1 ∈ interiorStrictChamber I nx := by
    unfold nnrealKilledCarrierMeasure at hRow
    simp only [Real.toNNReal_coe] at hRow
    exact (ae_map_iff hZ.aemeasurable hM).mp hRow
  have hObsStrict := (ae_restrict_iff' (hτ t)).mp hRow'
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ Z τ h η T (hτ T)
  filter_upwards [hQP.ae_le hLive,hQP.ae_le hObsStrict,hSurv] with ω hω hx hy
  have ht := hy t htT
  have hMem := hω ht
  have hActual := liveCarrierPath_coe_of_mem z₀ Z t ω (by
    simpa only [Real.toNNReal_coe] using hMem)
  have hX := physicalUpperProjection_eq_of_mem x₀ (liveCarrierPath z₀ Z t ω) (hx ht)
  rw [hX,hActual,Real.toNNReal_coe]

end InterlacingDiffusions
