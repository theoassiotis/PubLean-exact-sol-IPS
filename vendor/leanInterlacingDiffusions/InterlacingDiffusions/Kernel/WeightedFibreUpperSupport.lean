module

public import InterlacingDiffusions.Kernel.ActualFellerWeightedFibreKernel
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.Normalization

/-! The literal weighted fibre normalization and the upper observation
under the normalized initial law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InterlacingDiffusions

variable {nx ny : ℕ} {I : Set ℝ}
  {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
  (hI : IsOpen I) (hw : IsClosed weak)
  {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ y, w y ≠ ∞)

local notation "X" => interiorStrictChamber I nx
local notation "Y" => interiorStrictChamber I ny
local notation "S" => interlacingLiveSet weak I I
local notation "L" => physicalWeightedFibreKernel hI hw w

include hm hf in
/-- The weighted fibre transition keeps the upper point fixed, exactly
at the level of the kernel's measure on the full live pair. -/
theorem ae_physicalWeightedFibreKernel_upper (x : X) :
    ∀ᵐ z ∂L x, z.val.1 = x.val := by
  have hLift : Measurable (Prod.mk x.val : (Fin ny → ℝ) → _) :=
    measurable_const.prodMk measurable_id
  have hMap : ∀ᵐ z ∂Measure.map (Subtype.val : S → _) (L x), z.1 = x.val := by
    rw [map_physicalWeightedFibreKernel hI hw hm hf x]
    have hE : MeasurableSet {z : (Fin nx → ℝ) × (Fin ny → ℝ) | z.1 = x.val} :=
      measurableSet_eq_fun measurable_fst measurable_const
    exact (ae_map_iff hLift.aemeasurable (p := fun z => z.1 = x.val) hE).mpr
      (ae_of_all _ (fun _ => rfl))
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

include hm in
/-- The normalized link is supported on the same fixed upper fibre. -/
theorem ae_normalizedPhysicalWeightedFibreKernel_upper {h : S → ℝ≥0∞}
    (hh : Measurable h) (x : X) :
    letI := physicalWeightedFibreKernel_isSFinite hI hw hf
    ∀ᵐ z ∂normalizedLink L h x, z.val.1 = x.val := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  rw [normalizedLink_apply L hh]
  exact (ae_physicalWeightedFibreKernel_upper hI hw hm hf x).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

include hm hf in
/-- The actual normalizer is the integral over the literal initial
fibre of the lifted weight times the coordinate speed product. -/
theorem kernelNormalizer_physicalWeightedFibreKernel_eq_lintegral
    {g : (Fin nx → ℝ) × (Fin ny → ℝ) → ℝ≥0∞} (hg : Measurable g) (x : X) :
    kernelNormalizer L (fun z => g z.val) x =
      ∫⁻ y in physicalLiveYFibre (weak := weak) x, (∏ i, w (y i)) * g (x.val,y) := by
  have hLift : Measurable (Prod.mk x.val : (Fin ny → ℝ) → _) :=
    measurable_const.prodMk measurable_id
  have hwY : Measurable (fun y : Fin ny → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
  unfold kernelNormalizer
  rw [← lintegral_map hg measurable_subtype_coe, map_physicalWeightedFibreKernel hI hw hm hf x,
    lintegral_map hg hLift]
  exact lintegral_withDensity_eq_lintegral_mul _ hwY (hg.comp hLift)

include hm hf in
/-- A Y-weight on the strict physical chamber has a measurable extension;
the actual normalizing integral uses only that chamber because of the
literal live fibre restriction. -/
theorem kernelNormalizer_physicalWeightedFibreKernel_Y
    {h : Y → ℝ≥0∞} (hh : Measurable h) :
    ∃ hbar : (Fin ny → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : Y, hbar y.val = h y) ∧
      ∀ x : X, kernelNormalizer L (h ∘ liveYProjection) x =
        ∫⁻ y in physicalLiveYFibre (weak := weak) x, (∏ i, w (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Y → (Fin ny → ℝ)) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber hI ny).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  have he : h ∘ (liveYProjection : S → Y) = fun z => hbar z.val.2 :=
    funext fun z => (congrFun hbarH (liveYProjection z)).symm
  rw [he]
  exact kernelNormalizer_physicalWeightedFibreKernel_eq_lintegral hI hw hm hf
    (hbarM.comp measurable_snd) x

/-- A total strict-chamber upper coordinate for the Markov-functions
argument. Its value off the strict upper chamber is set to a fixed point. -/
def physicalUpperProjection (x₀ : X) (z : S) : X := by
  classical
  exact if h : z.val.1 ∈ X then ⟨z.val.1,h⟩ else x₀

include hI in
theorem measurable_physicalUpperProjection (x₀ : X) :
    Measurable (physicalUpperProjection (weak := weak) x₀) := by
  classical
  have hx : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
  let A : Set S := (fun z : S => z.val.1) ⁻¹' X
  have hs : MeasurableSet A := ((isOpen_interiorStrictChamber hI nx).measurableSet).preimage hx
  have hPiece : Measurable (A.piecewise (fun z : S => z.val.1) (fun _ => x₀.val)) :=
    hx.piecewise hs measurable_const
  have hm : Measurable (fun z : S => (physicalUpperProjection x₀ z).val) := by
    convert hPiece using 1
    funext z
    by_cases h : z.val.1 ∈ X <;> simp [physicalUpperProjection,A,h]
  exact hm.subtype_mk

theorem physicalUpperProjection_eq_of_mem (x₀ : X) (z : S) (hz : z.val.1 ∈ X) :
    (physicalUpperProjection x₀ z).val = z.val.1 := by
  simp [physicalUpperProjection,hz]

include hm in
/-- The normalized link is supported on the graph of the strict upper
observation, including when the total observation is extended on weak faces. -/
theorem ae_normalizedPhysicalWeightedFibreKernel_projection {h : S → ℝ≥0∞}
    (hh : Measurable h) (x₀ x : X) :
    letI := physicalWeightedFibreKernel_isSFinite hI hw hf
    ∀ᵐ z ∂normalizedLink L h x, physicalUpperProjection x₀ z = x := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  filter_upwards [ae_normalizedPhysicalWeightedFibreKernel_upper hI hw hm hf hh x] with z hz
  apply Subtype.ext
  exact (physicalUpperProjection_eq_of_mem x₀ z (hz ▸ x.property)).trans hz

end InterlacingDiffusions
