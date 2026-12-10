module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import Mathlib.Probability.Kernel.Composition.CompMap

/-! Restrict an invariant kernel to its interior observation carrier.
The embedding retains the physical wall in the original carrier. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InterlacingDiffusions

section Restrict

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {i : A → B} (hi : MeasurableEmbedding i)

/-- Restriction in both arguments along a measurable embedding. -/
def kernelOnEmbeddedCarrier (K : Kernel B B) : Kernel A A :=
  (K.comap i hi.measurable).comapRight hi

theorem kernelOnEmbeddedCarrier_isFinite (K : Kernel B B) [IsFiniteKernel K] :
    IsFiniteKernel (kernelOnEmbeddedCarrier hi K) := by
  refine ⟨⟨K.bound,K.bound_lt_top,?_⟩⟩
  intro x
  rw [kernelOnEmbeddedCarrier,Kernel.comapRight_apply' _ _ _ MeasurableSet.univ,Kernel.comap_apply]
  exact Kernel.measure_le_bound K (i x) _

theorem map_kernelOnEmbeddedCarrier (K : Kernel B B) (x : A)
    (hSupp : ∀ᵐ y ∂K (i x), y ∈ range i) :
    Measure.map i (kernelOnEmbeddedCarrier hi K x) = K (i x) := by
  rw [kernelOnEmbeddedCarrier,Kernel.comapRight_apply,Kernel.comap_apply,hi.map_comap,
    Measure.restrict_eq_self_of_ae_mem hSupp]

theorem deterministic_comp_kernelOnEmbeddedCarrier (K : Kernel B B)
    (hSupp : ∀ x, ∀ᵐ y ∂K (i x), y ∈ range i) :
    Kernel.deterministic i hi.measurable ∘ₖ kernelOnEmbeddedCarrier hi K =
      K ∘ₖ Kernel.deterministic i hi.measurable := by
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ hi.measurable,Kernel.comap_apply]
  exact map_kernelOnEmbeddedCarrier hi K x (hSupp x)

private theorem deterministic_comp_injective :
    Function.Injective (fun K : Kernel A A => Kernel.deterministic i hi.measurable ∘ₖ K) := by
  intro K L h
  simp_rw [Kernel.deterministic_comp_eq_map] at h
  apply Kernel.ext
  intro x
  apply hi.map_injective
  have hx := congrArg (fun K : Kernel A B => K x) h
  rw [Kernel.map_apply _ hi.measurable, Kernel.map_apply _ hi.measurable] at hx
  exact hx

@[simp] theorem kernelOnEmbeddedCarrier_id :
    kernelOnEmbeddedCarrier hi Kernel.id = Kernel.id := by
  apply deterministic_comp_injective hi
  change Kernel.deterministic i hi.measurable ∘ₖ kernelOnEmbeddedCarrier hi Kernel.id =
    Kernel.deterministic i hi.measurable ∘ₖ Kernel.id
  rw [deterministic_comp_kernelOnEmbeddedCarrier hi Kernel.id (fun x => ?_),Kernel.id_comp,Kernel.comp_id]
  rw [Kernel.id_apply]
  exact (ae_dirac_iff (hi.measurableSet_range)).mpr (mem_range_self x)

theorem kernelOnEmbeddedCarrier_comp (K L : Kernel B B)
    (hK : ∀ x, ∀ᵐ y ∂K (i x), y ∈ range i)
    (hL : ∀ x, ∀ᵐ y ∂L (i x), y ∈ range i)
    (hKL : ∀ x, ∀ᵐ y ∂(L ∘ₖ K) (i x), y ∈ range i) :
    kernelOnEmbeddedCarrier hi (L ∘ₖ K) =
      kernelOnEmbeddedCarrier hi L ∘ₖ kernelOnEmbeddedCarrier hi K := by
  apply deterministic_comp_injective hi
  let D := Kernel.deterministic i hi.measurable
  change D ∘ₖ kernelOnEmbeddedCarrier hi (L ∘ₖ K) =
    D ∘ₖ (kernelOnEmbeddedCarrier hi L ∘ₖ kernelOnEmbeddedCarrier hi K)
  calc
    _ = (L ∘ₖ K) ∘ₖ D := deterministic_comp_kernelOnEmbeddedCarrier hi _ hKL
    _ = L ∘ₖ (K ∘ₖ D) := Kernel.comp_assoc L K D
    _ = L ∘ₖ (D ∘ₖ kernelOnEmbeddedCarrier hi K) := by
      rw [deterministic_comp_kernelOnEmbeddedCarrier hi K hK]
    _ = (L ∘ₖ D) ∘ₖ kernelOnEmbeddedCarrier hi K := (Kernel.comp_assoc _ _ _).symm
    _ = (D ∘ₖ kernelOnEmbeddedCarrier hi L) ∘ₖ kernelOnEmbeddedCarrier hi K := by
      rw [deterministic_comp_kernelOnEmbeddedCarrier hi L hL]
    _ = _ := Kernel.comp_assoc _ _ _

/-- Intertwining at starts in the invariant carrier suffices for its
restricted kernel. -/
theorem link_intertwining_kernelOnEmbeddedCarrier_of_rows (Λ : Kernel B C)
    (K : Kernel B B) (Q : Kernel C C)
    (hSupp : ∀ x, ∀ᵐ y ∂K (i x), y ∈ range i)
    (hLink : ∀ x, (Λ ∘ₖ K) (i x) = (Q ∘ₖ Λ) (i x)) :
    Λ.comap i hi.measurable ∘ₖ kernelOnEmbeddedCarrier hi K =
      Q ∘ₖ Λ.comap i hi.measurable := by
  have hOn : (Λ ∘ₖ K).comap i hi.measurable =
      (Q ∘ₖ Λ).comap i hi.measurable := by
    apply Kernel.ext
    simpa only [Kernel.comap_apply] using hLink
  rw [← Kernel.comp_deterministic_eq_comap Λ hi.measurable]
  let D := Kernel.deterministic i hi.measurable
  calc
    _ = Λ ∘ₖ (D ∘ₖ kernelOnEmbeddedCarrier hi K) := Kernel.comp_assoc _ _ _
    _ = Λ ∘ₖ (K ∘ₖ D) := by rw [deterministic_comp_kernelOnEmbeddedCarrier hi K hSupp]
    _ = (Λ ∘ₖ K) ∘ₖ D := (Kernel.comp_assoc _ _ _).symm
    _ = (Q ∘ₖ Λ) ∘ₖ D := by
      simpa only [D, Kernel.comp_deterministic_eq_comap] using hOn
    _ = Q ∘ₖ (Λ ∘ₖ D) := Kernel.comp_assoc _ _ _

/-- A link on the original carrier restricts to the invariant carrier on
its initial argument, with the same target kernel. -/
theorem link_intertwining_kernelOnEmbeddedCarrier (Λ : Kernel B C)
    (K : Kernel B B) (Q : Kernel C C)
    (hSupp : ∀ x, ∀ᵐ y ∂K (i x), y ∈ range i)
    (hLink : Λ ∘ₖ K = Q ∘ₖ Λ) :
    Λ.comap i hi.measurable ∘ₖ kernelOnEmbeddedCarrier hi K =
      Q ∘ₖ Λ.comap i hi.measurable :=
  link_intertwining_kernelOnEmbeddedCarrier_of_rows hi Λ K Q hSupp
    (fun x => congrArg (fun M : Kernel B C => M (i x)) hLink)

end Restrict

section Upper

variable {I : Set ℝ} {wall : ℝ} {m : ℕ}

local notation "Xi" => interiorStrictChamber I m
local notation "Xw" => interiorStrictChamber (insert wall I) m

/-- Interior strict observations embed into the strict chamber that
includes the regular reflecting endpoint. -/
def regularInteriorUpperInclusion (x : Xi) : Xw :=
  ⟨x.val,x.property.1,fun i => mem_insert_of_mem wall (x.property.2 i)⟩

@[simp] theorem regularInteriorUpperInclusion_apply (x : Xi) :
    (regularInteriorUpperInclusion (wall := wall) x).val = x.val := rfl

theorem measurable_regularInteriorUpperInclusion :
    Measurable (regularInteriorUpperInclusion (I := I) (wall := wall) (m := m)) :=
  measurable_subtype_coe.subtype_mk

theorem range_regularInteriorUpperInclusion :
    range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := m)) =
      (Subtype.val : Xw → (Fin m → ℝ)) ⁻¹' (Xi : Set (Fin m → ℝ)) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hz
    exact ⟨⟨z.val,hz⟩,rfl⟩

theorem measurableEmbedding_regularInteriorUpperInclusion (hI : IsOpen I) :
    MeasurableEmbedding (regularInteriorUpperInclusion (I := I) (wall := wall) (m := m)) := by
  let i := regularInteriorUpperInclusion (I := I) (wall := wall) (m := m)
  let cp : Xw → (Fin m → ℝ) := Subtype.val
  have he : MeasurableEmbedding (cp ∘ i) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber hI m).measurableSet
  refine ⟨he.injective.of_comp,measurable_regularInteriorUpperInclusion,fun A hA => ?_⟩
  have hImage : i '' A = cp ⁻¹' ((cp ∘ i) '' A) := by
    ext z
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,congrArg cp he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,Subtype.val_injective he⟩⟩
  rw [hImage]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

/-- Interior observation kernel of the full upper chamber transition. -/
def regularInteriorUpperKernel (hI : IsOpen I) (K : Kernel Xw Xw) : Kernel Xi Xi :=
  kernelOnEmbeddedCarrier (measurableEmbedding_regularInteriorUpperInclusion hI) K

theorem regularInteriorUpperKernel_isFinite (hI : IsOpen I) (K : Kernel Xw Xw) [IsFiniteKernel K] :
    IsFiniteKernel (regularInteriorUpperKernel hI K) :=
  kernelOnEmbeddedCarrier_isFinite (measurableEmbedding_regularInteriorUpperInclusion hI) K

/-- The literal interior Lebesgue reference measure gives full mass to
the range of the interior embedding in a positive-time upper row. -/
theorem ae_regularInteriorUpperInclusion_of_density (hI : IsOpen I) (K : Kernel Xw Xw)
    (x : Xw) (d : (Fin m → ℝ) → ℝ≥0∞)
    (hRow : Measure.map Subtype.val (K x) = (volume.restrict (Xi : Set (Fin m → ℝ))).withDensity d) :
    ∀ᵐ z ∂K x, z ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := m)) := by
  rw [range_regularInteriorUpperInclusion]
  have hXi := (isOpen_interiorStrictChamber hI m).measurableSet
  apply (ae_map_iff measurable_subtype_coe.aemeasurable (p := fun z => z ∈ (Xi : Set (Fin m → ℝ))) hXi).mp
  rw [hRow]
  exact (ae_restrict_mem hXi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Read a strict interior upper coordinate from an ambient pair. The
fallback makes the observation measurable on the entire pair carrier. -/
def interiorUpperObservationFst {B : Type*} {S : Set ((Fin m → ℝ) × B)}
    (x₀ : Xi) (z : S) : Xi := by
  classical
  exact if h : z.val.1 ∈ (Xi : Set (Fin m → ℝ)) then ⟨z.val.1,h⟩ else x₀

theorem interiorUpperObservationFst_eq_of_mem {B : Type*} {S : Set ((Fin m → ℝ) × B)}
    (x₀ : Xi) (z : S) (hz : z.val.1 ∈ (Xi : Set (Fin m → ℝ))) :
    (interiorUpperObservationFst x₀ z).val = z.val.1 := by
  simp [interiorUpperObservationFst, hz]

theorem measurable_interiorUpperObservationFst
    {B : Type*} [MeasurableSpace B] {S : Set ((Fin m → ℝ) × B)}
    (hI : IsOpen I) (x₀ : Xi) : Measurable (interiorUpperObservationFst (S := S) x₀) := by
  classical
  have hx : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
  let A : Set S := (fun z : S => z.val.1) ⁻¹' (Xi : Set (Fin m → ℝ))
  have hs : MeasurableSet A := ((isOpen_interiorStrictChamber hI m).measurableSet).preimage hx
  have hPiece : Measurable (A.piecewise (fun z : S => z.val.1) (fun _ => x₀.val)) :=
    hx.piecewise hs measurable_const
  have hm : Measurable (fun z : S => (interiorUpperObservationFst x₀ z).val) := by
    convert hPiece using 1
    funext z
    by_cases hz : z.val.1 ∈ (Xi : Set (Fin m → ℝ)) <;>
      simp [interiorUpperObservationFst, A, hz]
  exact hm.subtype_mk

end Upper

end InterlacingDiffusions
