module

public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Kernel.ActualFellerWeightedFibreKernel
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.Normalization

/-! The normalized lower link has a common Lebesgue dominating measure
on the typed lower chamber. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InterlacingDiffusions

/-- All normalized lower fibres of the actual source weighted link are
dominated by the same sigma-finite chamber volume. -/
theorem exists_sigmaFinite_domination_normalizedPhysicalWeightedFibre
    {nx ny : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    (w : ℝ → ℝ≥0∞) (hm : Measurable w) (hf : ∀ y, w y ≠ ∞)
    (h : interlacingLiveSet weak I I → ℝ≥0∞) :
    ∃ base : Measure (interiorStrictChamber I ny), SigmaFinite base ∧
      ∀ x : interiorStrictChamber I nx,
        letI := physicalWeightedFibreKernel_isSFinite hI hw hf
        ((normalizedLink (physicalWeightedFibreKernel hI hw w) h x).map liveYProjection) ≪ base := by
  let Y := interiorStrictChamber I ny
  let e : Y → (Fin ny → ℝ) := Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber hI ny).measurableSet
  let base := (volume : Measure (Fin ny → ℝ)).comap e
  let Γ := physicalWeightedFibreKernel hI hw w
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  have hσ : SigmaFinite (base.map e) := by
    rw [show base.map e = volume.restrict (range e) from he.map_comap volume]
    infer_instance
  refine ⟨base,SigmaFinite.of_map base he.measurable.aemeasurable hσ,?_⟩
  intro x
  apply Measure.AbsolutelyContinuous.mk
  intro U hU hNull
  have hImage : MeasurableSet (e '' U) := he.measurableSet_image.mpr hU
  have hZero : (volume : Measure (Fin ny → ℝ)) (e '' U) = 0 := by
    have hBase : base U = volume (e '' U) := Measure.comap_apply e he.injective
      (fun S hS => he.measurableSet_image.mpr hS) volume hU
    rwa [hBase] at hNull
  have hPre : (liveYProjection ⁻¹' U : Set (interlacingLiveSet weak I I)) =
      Subtype.val ⁻¹' (Prod.snd ⁻¹' (e '' U)) := by
    ext p
    change liveYProjection p ∈ U ↔ p.val.2 ∈ e '' U
    constructor
    · intro hp
      exact ⟨liveYProjection p,hp,rfl⟩
    · rintro ⟨v,hv,hev⟩
      have hvp : v = liveYProjection p := he.injective hev
      exact hvp ▸ hv
  rw [Measure.map_apply measurable_liveYProjection hU]
  apply normalizedLink_absolutelyContinuous Γ h x
  have hMk : Measurable (Prod.mk x.val : (Fin ny → ℝ) → (Fin nx → ℝ) × (Fin ny → ℝ)) :=
    measurable_const.prodMk measurable_id
  rw [hPre,← Measure.map_apply measurable_subtype_coe (measurable_snd hImage),
    map_physicalWeightedFibreKernel hI hw hm hf x,
    Measure.map_apply hMk (measurable_snd hImage)]
  change (((volume : Measure (Fin ny → ℝ)).restrict
    (physicalLiveYFibre (weak := weak) x)).withDensity (fun y => ∏ i, w (y i))) (e '' U) = 0
  exact ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict) hZero

end InterlacingDiffusions
