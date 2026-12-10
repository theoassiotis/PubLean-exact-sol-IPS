module

public import InterlacingDiffusions.Kernel.NNRealKilledCarrierIdentification

/-! Coordinatewise actual continuity and measurability give the inputs of
the full live-carrier killed law. The reference law is the restriction of
ambient Lebesgue measure pulled back along the live subtype. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace InterlacingDiffusions

theorem twoLevelObservation_measurable {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (X : Fin nx → ℝ≥0 → Ω → ℝ) (Y : Fin ny → ℝ≥0 → Ω → ℝ)
    (hX : ∀ i t, Measurable (X i t)) (hY : ∀ j t, Measurable (Y j t)) (t : ℝ≥0) :
    Measurable (fun ω => ((fun i => X i t ω), (fun j => Y j t ω))) :=
  (Measurable.of_eval (fun i => hX i t)).prodMk (Measurable.of_eval (fun j => hY j t))

theorem twoLevelObservation_continuousAt_before_killing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {nx ny : ℕ} (τ : Ω → WithTop ℝ≥0)
    (X : Fin nx → ℝ≥0 → Ω → ℝ) (Y : Fin ny → ℝ≥0 → Ω → ℝ)
    (hX : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => X i s ω) t)
    (hY : ∀ j, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => Y j s ω) t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => ((fun i => X i s ω), (fun j => Y j s ω))) t := by
  filter_upwards [ae_all_iff.mpr hX, ae_all_iff.mpr hY] with ω hx hy t ht
  exact (continuousAt_pi.mpr (fun i => hx i t ht)).prodMk
    (continuousAt_pi.mpr (fun j => hy j t ht))

/-- Lebesgue measure on the physical interlacing carrier is the pullback
of the ambient product measure by its subtype embedding. -/
def interlacingLiveVolume {nx ny : ℕ} (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (I J : Set ℝ) :
    Measure (interlacingLiveSet weak I J) :=
  volume.comap Subtype.val

theorem interlacingLiveVolume_finite_on_compacts {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} {I J : Set ℝ}
    (hw : IsClosed weak) (hI : IsLocallyClosed I) (hJ : IsLocallyClosed J) :
    IsFiniteMeasureOnCompacts (interlacingLiveVolume weak I J) :=
  IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
    (MeasurableEmbedding.subtype_coe (interlacingLiveSet_measurableSet hw hI hJ))

end InterlacingDiffusions
