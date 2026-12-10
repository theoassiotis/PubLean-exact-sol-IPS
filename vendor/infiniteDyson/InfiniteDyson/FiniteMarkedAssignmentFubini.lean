module

public import InfiniteDyson.FiniteMarkedMeasureExpansion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
Exactly-once marked assignments as injections into particle slots, and actual
coordinate insertion/Fubini for their Dirac assignment measures. Coordinates
not selected by a mark retain Lebesgue measure.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
namespace InfiniteDyson

/-- The unique slot carrying each mark in an exactly-once assignment. -/
def markedAssignmentSlot {α ℓ : Type*} (f : α → Option ℓ)
    (hf : ∀ j, ∃! a, f a = some j) : ℓ ↪ α where
  toFun j := (hf j).exists.choose
  inj' j k h := Option.some.inj (by
    have hj := (hf j).exists.choose_spec
    have hk := (hf k).exists.choose_spec
    change f ((hf j).exists.choose) = some j at hj
    change f ((hf k).exists.choose) = some k at hk
    exact hj.symm.trans ((congrArg f h).trans hk))

theorem markedAssignmentSlot_spec {α ℓ : Type*} (f : α → Option ℓ)
    (hf : ∀ j, ∃! a, f a = some j) (j : ℓ) : f (markedAssignmentSlot f hf j) = some j :=
  (hf j).exists.choose_spec

theorem markedAssignmentSlot_eq_iff {α ℓ : Type*} (f : α → Option ℓ)
    (hf : ∀ j, ∃! a, f a = some j) (j : ℓ) (a : α) :
    markedAssignmentSlot f hf j = a ↔ f a = some j := by
  constructor
  · intro h; rw [← h]; exact markedAssignmentSlot_spec f hf j
  · intro h
    exact ((hf j).unique (markedAssignmentSlot_spec f hf j) h)

/-- Coordinates not assigned to any mark. -/
abbrev MarkedUnassignedSlots {α ℓ : Type*} (slot : ℓ ↪ α) := {a : α // a ∉ Set.range slot}

/-- Split full particle coordinates into marked and unassigned coordinates.
The construction uses only coordinate permutations and the standard Pi split. -/
def markedSlotInsertionEquiv {α ℓ : Type*} (slot : ℓ ↪ α) :
    ((ℓ → ℝ) × (MarkedUnassignedSlots slot → ℝ)) ≃ᵐ (α → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Set.range slot => ℝ)
      (Equiv.ofInjective slot slot.injective)).prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) (fun a => a ∈ Set.range slot)).symm

def markedSlotInsertion {α ℓ : Type*} (slot : ℓ ↪ α) (z : ℓ → ℝ)
    (y : MarkedUnassignedSlots slot → ℝ) : α → ℝ := markedSlotInsertionEquiv slot (z, y)

@[simp] theorem markedSlotInsertion_mark {α ℓ : Type*} (slot : ℓ ↪ α)
    (z : ℓ → ℝ) (y : MarkedUnassignedSlots slot → ℝ) (j : ℓ) :
    markedSlotInsertion slot z y (slot j) = z j := by
  change (if h : slot j ∈ Set.range slot then
      (MeasurableEquiv.piCongrLeft (fun _ : Set.range slot => ℝ)
        (Equiv.ofInjective slot slot.injective)) z ⟨slot j, h⟩ else y ⟨slot j, h⟩) = z j
  rw [dite_eq_left (show slot j ∈ Set.range slot from ⟨j, rfl⟩)]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Set.range slot => ℝ)
    (Equiv.ofInjective slot slot.injective) z j

@[simp] theorem markedSlotInsertion_unassigned {α ℓ : Type*} (slot : ℓ ↪ α)
    (z : ℓ → ℝ) (y : MarkedUnassignedSlots slot → ℝ) (a : MarkedUnassignedSlots slot) :
    markedSlotInsertion slot z y a = y a := by
  change (if h : (a : α) ∈ Set.range slot then
      (MeasurableEquiv.piCongrLeft (fun _ : Set.range slot => ℝ)
        (Equiv.ofInjective slot slot.injective)) z ⟨a, h⟩ else y ⟨a, h⟩) = y a
  rw [dite_eq_right a.property]

/-- Coordinate insertion preserves actual product Lebesgue measure. -/
theorem measurePreserving_markedSlotInsertionEquiv {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (slot : ℓ ↪ α) : MeasurePreserving (markedSlotInsertionEquiv slot) := by
  let : Fintype (Set.range slot) := Subtype.fintype (fun a : α => a ∈ Set.range slot)
  have hleft := volume_measurePreserving_piCongrLeft (fun _ : Set.range slot => ℝ)
    (Equiv.ofInjective slot slot.injective)
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) (fun a => a ∈ Set.range slot))
      volume ((volume : Measure (Set.range slot → ℝ)).prod
        (volume : Measure (MarkedUnassignedSlots slot → ℝ))) := by
    simpa only [← volume_pi] using
      measurePreserving_piEquivPiSubtypeProd (fun _ : α => (volume : Measure ℝ))
        (fun a => a ∈ Set.range slot)
  have h := (hsplit.symm _).comp (hleft.prod (MeasurePreserving.id
    (volume : Measure (MarkedUnassignedSlots slot → ℝ))))
  rw [Measure.volume_eq_prod]
  convert h using 1
  rw [markedSlotInsertionEquiv, MeasurableEquiv.coe_trans]
  congr 1
  funext p
  rcases p with ⟨z, y⟩
  funext a
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

/-- Integrating the insertion section against all mark coordinates restores
the original full-coordinate integral, with the test on the selected slots. -/
theorem integral_markedSlotInsertion_fubini {α ℓ V : Type*} [Fintype α] [Fintype ℓ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (slot : ℓ ↪ α) (H : (α → ℝ) → V) (g : (ℓ → ℝ) → ℝ)
    (hint : Integrable (fun x : α → ℝ => g (x ∘ slot) • H x)) :
    (∫ z : ℓ → ℝ, g z • ∫ y : MarkedUnassignedSlots slot → ℝ,
      H (markedSlotInsertion slot z y)) =
      ∫ x : α → ℝ, g (x ∘ slot) • H x := by
  let W : (α → ℝ) → V := fun x => g (x ∘ slot) • H x
  have he := measurePreserving_markedSlotInsertionEquiv slot
  have hcomp : ∀ p : (ℓ → ℝ) × (MarkedUnassignedSlots slot → ℝ),
      W (markedSlotInsertionEquiv slot p) = g p.1 • H (markedSlotInsertion slot p.1 p.2) := by
    intro p
    have hsel : markedSlotInsertion slot p.1 p.2 ∘ slot = p.1 := by
      funext j
      exact markedSlotInsertion_mark slot p.1 p.2 j
    change g (markedSlotInsertion slot p.1 p.2 ∘ slot) • _ = _
    rw [hsel]
    simp only [markedSlotInsertion, Prod.eta]
  have hw := he.integrable_comp_of_integrable hint
  change Integrable (fun p => W (markedSlotInsertionEquiv slot p)) volume at hw
  rw [Measure.volume_eq_prod] at hw
  have hi := he.integral_comp' W
  rw [Measure.volume_eq_prod, integral_prod _ hw] at hi
  simp_rw [hcomp, integral_smul] at hi
  exact hi

/-- A finite product of actual Dirac measures is the Dirac at the full vector. -/
theorem finite_pi_dirac_real {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    Measure.pi (fun j => Measure.dirac (z j)) = Measure.dirac z := by
  apply Measure.pi_eq
  intro A hA
  rw [Measure.dirac_apply' z (MeasurableSet.univ_pi hA)]
  by_cases hz : ∀ j, z j ∈ A j
  · rw [Set.indicator_of_mem (Set.mem_pi.mpr (fun j _ => hz j)), Pi.one_apply]
    symm
    exact Finset.prod_eq_one (fun j _ => Measure.dirac_apply_of_mem (hz j))
  · rw [Set.indicator_of_notMem (fun h => hz (fun j => Set.mem_pi.mp h j (Set.mem_univ j)))]
    symm
    obtain ⟨j, hj⟩ := not_forall.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Measure.dirac_apply, Set.indicator_of_notMem hj])

/-- At each fixed mark vector, insertion pushes unassigned Lebesgue
coordinates to the actual exactly-once Dirac assignment product. -/
theorem measurePreserving_markedAssignmentInsertion {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (f : α → Option ℓ) (hf : ∀ j, ∃! a, f a = some j) (z : ℓ → ℝ) :
    MeasurePreserving (markedSlotInsertion (markedAssignmentSlot f hf) z)
      volume (markedAssignmentMeasure (fun _ : α => (volume : Measure ℝ))
        (fun _ j => Measure.dirac (z j)) f) := by
  let slot := markedAssignmentSlot f hf
  let M : α → Measure ℝ := fun a =>
    markedSlotMeasure (fun _ : α => (volume : Measure ℝ)) (fun _ j => Measure.dirac (z j)) a (f a)
  have : ∀ a, SigmaFinite (M a) := fun a => by
    cases h : f a <;> simp only [M, h, markedSlotMeasure] <;> infer_instance
  let : Fintype (Set.range slot) := Subtype.fintype (fun a : α => a ∈ Set.range slot)
  have hm (j : ℓ) : M (slot j) = Measure.dirac (z j) := by
    dsimp only [M, slot]
    rw [markedAssignmentSlot_spec f hf j]
    rfl
  have hu (a : MarkedUnassignedSlots slot) : M a = volume := by
    cases h : f a with
    | none => simp only [M, h, markedSlotMeasure]
    | some j =>
        have he := (markedAssignmentSlot_eq_iff f hf j a).mpr h
        exact (a.property ⟨j, he⟩).elim
  let e := MeasurableEquiv.piCongrLeft (fun _ : Set.range slot => ℝ)
    (Equiv.ofInjective slot slot.injective)
  have hleft : MeasurePreserving e (Measure.dirac z)
      (Measure.pi (fun a : Set.range slot => M a)) := by
    have h := measurePreserving_piCongrLeft (fun a : Set.range slot => M a)
      (Equiv.ofInjective slot slot.injective)
    change MeasurePreserving e (Measure.pi (fun j => M (slot j))) _ at h
    simpa only [hm, finite_pi_dirac_real] using h
  let s := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) (fun a => a ∈ Set.range slot)
  have hsplit : MeasurePreserving s (Measure.pi M)
      ((Measure.pi (fun a : Set.range slot => M a)).prod
        (volume : Measure (MarkedUnassignedSlots slot → ℝ))) := by
    have h := measurePreserving_piEquivPiSubtypeProd M (fun a => a ∈ Set.range slot)
    simpa only [hu, ← volume_pi] using h
  have hp := (hsplit.symm s).comp (hleft.prod (MeasurePreserving.id
    (volume : Measure (MarkedUnassignedSlots slot → ℝ))))
  have hc : MeasurePreserving (Prod.mk z)
      (volume : Measure (MarkedUnassignedSlots slot → ℝ))
      ((Measure.dirac z).prod volume) :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod z).symm⟩
  have h := hp.comp hc
  change MeasurePreserving _ volume (Measure.pi M)
  convert h using 1
  funext y a
  change markedSlotInsertion slot z y a = s.symm (e z, y) a
  by_cases ha : a ∈ Set.range slot
  · obtain ⟨j, rfl⟩ := ha
    rw [markedSlotInsertion_mark]
    simp only [s, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      dite_eq_left (show slot j ∈ Set.range slot from ⟨j, rfl⟩)]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Set.range slot => ℝ)
      (Equiv.ofInjective slot slot.injective) z j).symm
  · rw [show markedSlotInsertion slot z y a = y ⟨a, ha⟩ from
      markedSlotInsertion_unassigned slot z y ⟨a, ha⟩]
    simp only [s, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right ha]

/-- Every fixed-z assignment integral is literally the integral of its insertion section. -/
theorem integral_markedAssignmentMeasure_eq_insertion {α ℓ V : Type*}
    [Fintype α] [Fintype ℓ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : α → Option ℓ) (hf : ∀ j, ∃! a, f a = some j) (z : ℓ → ℝ)
    (H : (α → ℝ) → V) :
    (∫ x, H x ∂markedAssignmentMeasure (fun _ : α => (volume : Measure ℝ))
      (fun _ j => Measure.dirac (z j)) f) =
      ∫ y : MarkedUnassignedSlots (markedAssignmentSlot f hf) → ℝ,
        H (markedSlotInsertion (markedAssignmentSlot f hf) z y) := by
  have he := measurePreserving_markedAssignmentInsertion f hf z
  have hm : MeasurableEmbedding (markedSlotInsertion (markedAssignmentSlot f hf) z) := by
    have he := (markedSlotInsertionEquiv (markedAssignmentSlot f hf)).measurableEmbedding
    have hc : MeasurableEmbedding (Prod.mk z :
        (MarkedUnassignedSlots (markedAssignmentSlot f hf) → ℝ) →
          (ℓ → ℝ) × (MarkedUnassignedSlots (markedAssignmentSlot f hf) → ℝ)) :=
      measurableEmbedding_prodMk_left z
    exact he.comp hc
  exact (he.integral_comp hm H).symm

/-- The marked-to-factorial Fubini identity for one exactly-once assignment. -/
theorem integral_markedAssignmentMeasure_fubini {α ℓ V : Type*}
    [Fintype α] [Fintype ℓ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : α → Option ℓ) (hf : ∀ j, ∃! a, f a = some j)
    (H : (α → ℝ) → V) (g : (ℓ → ℝ) → ℝ)
    (hint : Integrable (fun x : α → ℝ => g (x ∘ markedAssignmentSlot f hf) • H x)) :
    (∫ z : ℓ → ℝ, g z • ∫ x, H x ∂markedAssignmentMeasure
      (fun _ : α => (volume : Measure ℝ)) (fun _ j => Measure.dirac (z j)) f) =
      ∫ x : α → ℝ, g (x ∘ markedAssignmentSlot f hf) • H x := by
  simp_rw [integral_markedAssignmentMeasure_eq_insertion f hf]
  exact integral_markedSlotInsertion_fubini (markedAssignmentSlot f hf) H g hint

/-- A forbidden slot/mark pairing has zero assignment measure whenever its
marked measure is zero, as for a mark inserted at the wrong observation time. -/
theorem markedAssignmentMeasure_eq_zero_of_marked_zero {α ℓ E : Type*}
    [Fintype α] [MeasurableSpace E] (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (f : α → Option ℓ) (a : α) (j : ℓ) (hf : f a = some j) (hν : ν a j = 0) :
    markedAssignmentMeasure μ ν f = 0 := by
  have : ∀ b, SigmaFinite (markedSlotMeasure μ ν b (f b)) := fun b => by
    cases f b <;> dsimp [markedSlotMeasure] <;> infer_instance
  apply Measure.measure_univ_eq_zero.mp
  rw [markedAssignmentMeasure, Measure.pi_univ]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [hf, markedSlotMeasure, hν]

/-- The corresponding integral vanishes without any integrability premise. -/
theorem integral_markedAssignmentMeasure_eq_zero_of_marked_zero {α ℓ E V : Type*}
    [Fintype α] [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (f : α → Option ℓ) (a : α) (j : ℓ) (hf : f a = some j) (hν : ν a j = 0)
    (H : (α → E) → V) : (∫ x, H x ∂markedAssignmentMeasure μ ν f) = 0 := by
  rw [markedAssignmentMeasure_eq_zero_of_marked_zero μ ν f a j hf hν]
  exact integral_zero_measure H

/-- The inverse encoding: selected slots carry their mark, and all other
slots carry the base measure. -/
def markedAssignmentOfSlot {α ℓ : Type*} (slot : ℓ ↪ α) (a : α) : Option ℓ :=
  if h : a ∈ Set.range slot then
    some ((Equiv.ofInjective slot slot.injective).symm ⟨a, h⟩) else none

@[simp] theorem markedAssignmentOfSlot_mark {α ℓ : Type*} (slot : ℓ ↪ α) (j : ℓ) :
    markedAssignmentOfSlot slot (slot j) = some j := by
  unfold markedAssignmentOfSlot
  rw [dite_eq_left (show slot j ∈ Set.range slot from ⟨j, rfl⟩)]
  exact congrArg some ((Equiv.ofInjective slot slot.injective).symm_apply_apply j)

theorem markedAssignmentOfSlot_eq_some_iff {α ℓ : Type*} (slot : ℓ ↪ α) (a : α) (j : ℓ) :
    markedAssignmentOfSlot slot a = some j ↔ slot j = a := by
  by_cases ha : a ∈ Set.range slot
  · obtain ⟨k, rfl⟩ := ha
    rw [markedAssignmentOfSlot_mark]
    simp only [Option.some.injEq, slot.injective.eq_iff, eq_comm]
  · rw [markedAssignmentOfSlot, dite_eq_right ha]
    constructor
    · intro h; cases h
    · intro h; exact (ha ⟨j, h⟩).elim

theorem markedAssignmentOfSlot_exactlyOnce {α ℓ : Type*} (slot : ℓ ↪ α) :
    ∀ j, ∃! a, markedAssignmentOfSlot slot a = some j := by
  intro j
  refine ⟨slot j, markedAssignmentOfSlot_mark slot j, fun a ha => ?_⟩
  exact ((markedAssignmentOfSlot_eq_some_iff slot a j).mp ha).symm

theorem markedAssignmentOfSlot_assignmentSlot {α ℓ : Type*} (f : α → Option ℓ)
    (hf : ∀ j, ∃! a, f a = some j) :
    markedAssignmentOfSlot (markedAssignmentSlot f hf) = f := by
  funext a
  cases h : f a with
  | none =>
      have hn : a ∉ Set.range (markedAssignmentSlot f hf) := by
        rintro ⟨j, hj⟩
        have hh := markedAssignmentSlot_spec f hf j
        rw [hj, h] at hh
        cases hh
      simp only [markedAssignmentOfSlot, dite_eq_right hn]
  | some j =>
      have he := (markedAssignmentSlot_eq_iff f hf j a).mpr h
      rw [← he, markedAssignmentOfSlot_mark]

theorem markedAssignmentSlot_assignmentOfSlot {α ℓ : Type*} (slot : ℓ ↪ α) :
    markedAssignmentSlot (markedAssignmentOfSlot slot) (markedAssignmentOfSlot_exactlyOnce slot) = slot := by
  apply Function.Embedding.ext
  intro j
  exact ((markedAssignmentOfSlot_eq_some_iff slot _ j).mp
    (markedAssignmentSlot_spec _ _ j)).symm

/-- Exactly-once assignments are in bijection with labelled injective slot
choices, the indexing used in a labelled factorial moment sum. -/
def markedSlotAssignmentEquiv (α ℓ : Type*) :
    (ℓ ↪ α) ≃ {f : α → Option ℓ // ∀ j, ∃! a, f a = some j} where
  toFun slot := ⟨markedAssignmentOfSlot slot, markedAssignmentOfSlot_exactlyOnce slot⟩
  invFun f := markedAssignmentSlot f.1 f.2
  left_inv := markedAssignmentSlot_assignmentOfSlot
  right_inv f := Subtype.ext (markedAssignmentOfSlot_assignmentSlot f.1 f.2)

@[simp] theorem markedSlotInsertion_comp_slot {α ℓ : Type*} (slot : ℓ ↪ α)
    (z : ℓ → ℝ) (y : MarkedUnassignedSlots slot → ℝ) :
    markedSlotInsertion slot z y ∘ slot = z := by
  funext j
  exact markedSlotInsertion_mark slot z y j

/-- The same full weighted integrability premise supplies outer integrability
of the insertion section, for later finite-sum integration. -/
theorem integrable_markedSlotInsertion_section {α ℓ V : Type*} [Fintype α] [Fintype ℓ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (slot : ℓ ↪ α) (H : (α → ℝ) → V) (g : (ℓ → ℝ) → ℝ)
    (hint : Integrable (fun x : α → ℝ => g (x ∘ slot) • H x)) :
    Integrable (fun z : ℓ → ℝ => g z • ∫ y : MarkedUnassignedSlots slot → ℝ,
      H (markedSlotInsertion slot z y)) := by
  have hw := (measurePreserving_markedSlotInsertionEquiv slot).integrable_comp_of_integrable hint
  rw [Measure.volume_eq_prod] at hw
  have hp : Integrable (fun p : (ℓ → ℝ) × (MarkedUnassignedSlots slot → ℝ) =>
      g p.1 • H (markedSlotInsertion slot p.1 p.2)) (volume.prod volume) := by
    apply hw.congr
    exact Filter.Eventually.of_forall (fun ⟨z, y⟩ => by
      change g (markedSlotInsertion slot z y ∘ slot) • H (markedSlotInsertion slot z y) = _
      rw [markedSlotInsertion_comp_slot])
  simpa only [integral_smul] using hp.integral_prod_left

/-- Integrability of the Dirac assignment coefficient section follows from the
same full weighted integrability used in the factorial Fubini identity. -/
theorem integrable_markedAssignmentMeasure_section {α ℓ V : Type*}
    [Fintype α] [Fintype ℓ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : α → Option ℓ) (hf : ∀ j, ∃! a, f a = some j)
    (H : (α → ℝ) → V) (g : (ℓ → ℝ) → ℝ)
    (hint : Integrable (fun x : α → ℝ => g (x ∘ markedAssignmentSlot f hf) • H x)) :
    Integrable (fun z : ℓ → ℝ => g z • ∫ x, H x ∂markedAssignmentMeasure
      (fun _ : α => (volume : Measure ℝ)) (fun _ j => Measure.dirac (z j)) f) := by
  simp_rw [integral_markedAssignmentMeasure_eq_insertion f hf]
  exact integrable_markedSlotInsertion_section (markedAssignmentSlot f hf) H g hint

end InfiniteDyson
