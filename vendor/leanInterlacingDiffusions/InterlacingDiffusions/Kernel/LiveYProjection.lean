module

public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import Mathlib.Probability.Kernel.Composition.CompMap

/-! The lower-level observation of the live two-level carrier, with values
in its strict physical chamber. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace InterlacingDiffusions

variable {nx ny : ℕ} {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} {I J : Set ℝ}

/-- Observe the strictly ordered surviving Y row. -/
def liveYProjection (z : interlacingLiveSet weak I J) : interiorStrictChamber J ny :=
  ⟨z.val.2, z.property.2.1,z.property.2.2.2⟩

theorem measurable_liveYProjection :
    Measurable (liveYProjection (weak := weak) (I := I) (J := J)) :=
  (measurable_snd.comp measurable_subtype_coe).subtype_mk

/-- The deterministic kernel Ψ of the surviving Y observation. -/
def liveYProjectionKernel (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))) (I J : Set ℝ) :
    Kernel (interlacingLiveSet weak I J) (interiorStrictChamber J ny) :=
  Kernel.deterministic liveYProjection measurable_liveYProjection

theorem liveYProjectionKernel_comp_eq_of_ambient_map
    (hJ : IsOpen J)
    (Q : Kernel (interlacingLiveSet weak I J) (interlacingLiveSet weak I J))
    (K : Kernel (interiorStrictChamber J ny) (interiorStrictChamber J ny))
    (h : ∀ z : interlacingLiveSet weak I J,
      Measure.map (fun u : interlacingLiveSet weak I J => u.val.2) (Q z) =
        Measure.map Subtype.val (K (liveYProjection z))) :
    liveYProjectionKernel weak I J ∘ₖ Q = K ∘ₖ liveYProjectionKernel weak I J := by
  unfold liveYProjectionKernel
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
  ext z A hA
  rw [Kernel.map_apply _ measurable_liveYProjection, Kernel.comap_apply]
  have he := (MeasurableEmbedding.subtype_coe
    (isOpen_interiorStrictChamber hJ ny).measurableSet).map_injective
  have hr : (Q z).map liveYProjection = K (liveYProjection z) := by
    apply he
    rw [Measure.map_map measurable_subtype_coe measurable_liveYProjection]
    exact h z
  rw [hr]

end InterlacingDiffusions
