module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import InfiniteDyson.FiniteAlternatingSupersets

/-!
Finite marked-measure expansion for continuous Eynard–Mehta coefficient
extraction. Every term remains an actual integral of the original observable.
The proof uses finite product measures and inclusion–exclusion; it introduces
no quadrature or spatial discretization. Zero marked measures are allowed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators Classical

namespace InfiniteDyson

/-- `none` chooses the unmarked base measure; `some j` chooses marked measure j. -/
def markedSlotMeasure {α ℓ E : Type*} [MeasurableSpace E]
    (μ : α → Measure E) (ν : α → ℓ → Measure E) (a : α) : Option ℓ → Measure E
  | none => μ a
  | some j => ν a j

/-- Every slot is integrated against its assigned actual measure. -/
def markedAssignmentMeasure {α ℓ E : Type*} [Fintype α] [MeasurableSpace E]
    (μ : α → Measure E) (ν : α → ℓ → Measure E) (f : α → Option ℓ) : Measure (α → E) :=
  Measure.pi (fun a => markedSlotMeasure μ ν a (f a))

def markedOptions {ℓ : Type*} (S : Finset ℓ) : Finset (Option ℓ) :=
  insert none (S.image some)

def markedAssignments {α ℓ : Type*} [Fintype α] (S : Finset ℓ) : Finset (α → Option ℓ) :=
  Fintype.piFinset (fun _ => markedOptions S)

def markedProductMeasure {α ℓ E : Type*} [Fintype α] [MeasurableSpace E]
    (μ : α → Measure E) (ν : α → ℓ → Measure E) (S : Finset ℓ) : Measure (α → E) :=
  Measure.pi (fun a => μ a + ∑ j ∈ S, ν a j)

theorem sum_markedOptions_measure {α ℓ E : Type*} [MeasurableSpace E]
    (μ : α → Measure E) (ν : α → ℓ → Measure E) (a : α) (S : Finset ℓ) :
    (∑ o ∈ markedOptions S, markedSlotMeasure μ ν a o) = μ a + ∑ j ∈ S, ν a j := by
  rw [markedOptions, Finset.sum_insert (by simp)]
  simp only [markedSlotMeasure]
  congr 1
  exact Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)

theorem mem_markedAssignments {α ℓ : Type*} [Fintype α] {S : Finset ℓ} {f : α → Option ℓ} :
    f ∈ markedAssignments (α := α) S ↔ ∀ a j, f a = some j → j ∈ S := by
  simp only [markedAssignments, Fintype.mem_piFinset, markedOptions, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · intro h a j hj
    rcases h a with hn | ⟨k, hk, he⟩
    · simp [hj] at hn
    · have := Option.some.inj (he.trans hj)
      simpa only [this] using hk
  · intro h a
    cases ho : f a with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j, h a j ho, rfl⟩

/-- The measure-level finite expansion, before any integration. -/
theorem markedProductMeasure_eq_sum_assignments {α ℓ E : Type*}
    [Fintype α] [MeasurableSpace E]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)] (S : Finset ℓ) :
    markedProductMeasure μ ν S = ∑ f ∈ markedAssignments (α := α) S, markedAssignmentMeasure μ ν f := by
  have : ∀ a o, SigmaFinite (markedSlotMeasure μ ν a o) := fun a o => by
    cases o <;> dsimp [markedSlotMeasure] <;> infer_instance
  have hsum (a : α) : SigmaFinite (∑ j ∈ S, ν a j) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; infer_instance
    | @insert j S hj ih =>
        have := ih
        rw [Finset.sum_insert hj]
        infer_instance
  have : ∀ a, SigmaFinite (∑ j ∈ S, ν a j) := hsum
  unfold markedProductMeasure markedAssignmentMeasure markedAssignments
  apply Measure.pi_eq
  intro A hA
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.pi_pi]
  have hprod := Finset.prod_univ_sum (fun _ : α => markedOptions S)
    (fun a o => markedSlotMeasure μ ν a o (A a))
  rw [← hprod]
  apply Finset.prod_congr rfl
  intro a _
  have h := congrArg (fun η : Measure E => η (A a)) (sum_markedOptions_measure μ ν a S)
  simpa only [Measure.finsetSum_apply, Measure.add_apply] using h

/-- Integrability under a finite sum of measures supplies every summand and
makes the actual integral expand as the finite sum of assignment integrals. -/
theorem integral_markedProductMeasure {α ℓ E V : Type*}
    [Fintype α] [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (S : Finset ℓ) (H : (α → E) → V) (hH : Integrable H (markedProductMeasure μ ν S)) :
    (∫ x, H x ∂markedProductMeasure μ ν S) =
      ∑ f ∈ markedAssignments (α := α) S, ∫ x, H x ∂markedAssignmentMeasure μ ν f := by
  rw [markedProductMeasure_eq_sum_assignments] at hH ⊢
  exact integral_finsetSum_measure (integrable_finsetSum_measure.mp hH)

/-- The finite set of marks actually used by an assignment. -/
def markedAssignmentSupport {α ℓ : Type*} [Fintype ℓ] (f : α → Option ℓ) : Finset ℓ :=
  Finset.univ.filter (fun j => ∃ a, f a = some j)

@[simp] theorem mem_markedAssignmentSupport {α ℓ : Type*} [Fintype ℓ]
    (f : α → Option ℓ) (j : ℓ) : j ∈ markedAssignmentSupport f ↔ ∃ a, f a = some j := by
  simp [markedAssignmentSupport]

theorem markedAssignmentSupport_eq_univ_iff {α ℓ : Type*} [Fintype ℓ]
    (f : α → Option ℓ) : markedAssignmentSupport f = Finset.univ ↔ ∀ j, ∃ a, f a = some j := by
  simp only [Finset.eq_univ_iff_forall, mem_markedAssignmentSupport]

theorem mem_markedAssignments_iff_support {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (S : Finset ℓ) (f : α → Option ℓ) :
    f ∈ markedAssignments (α := α) S ↔ markedAssignmentSupport f ⊆ S := by
  rw [mem_markedAssignments]
  constructor
  · intro h j hj
    obtain ⟨a, ha⟩ := (mem_markedAssignmentSupport f j).mp hj
    exact h a j ha
  · intro h a j hj
    exact h ((mem_markedAssignmentSupport f j).mpr ⟨a, hj⟩)

@[simp] theorem markedAssignments_univ {α ℓ : Type*} [Fintype α] [Fintype ℓ] :
    markedAssignments (α := α) (Finset.univ : Finset ℓ) = Finset.univ := by
  ext f
  simp only [mem_markedAssignments_iff_support, Finset.mem_univ, iff_true]
  exact Finset.subset_univ _

theorem sum_markedAssignments_eq_sum_ite {α ℓ V : Type*} [Fintype α] [Fintype ℓ]
    [AddCommMonoid V] (S : Finset ℓ) (F : (α → Option ℓ) → V) :
    (∑ f ∈ markedAssignments (α := α) S, F f) =
      ∑ f, if markedAssignmentSupport f ⊆ S then F f else 0 := by
  have he : markedAssignments (α := α) S =
      Finset.univ.filter (fun f : α → Option ℓ => markedAssignmentSupport f ⊆ S) := by
    ext f
    simp only [mem_markedAssignments_iff_support, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he, Finset.sum_filter]

/-- Assignments which use every finite mark at least once. -/
def markedCoveringAssignments {α ℓ : Type*} [Fintype α] [Fintype ℓ] : Finset (α → Option ℓ) :=
  Finset.univ.filter (fun f => ∀ j, ∃ a, f a = some j)

/-- Pure coefficient extraction, independently of the actual assignment integrals. -/
theorem alternating_sum_markedAssignments {α ℓ V : Type*} [Fintype α] [Fintype ℓ]
    [AddCommGroup V] [Module ℝ V] (F : (α → Option ℓ) → V) :
    (∑ S ∈ (Finset.univ : Finset ℓ).powerset,
      (-1 : ℝ) ^ (Fintype.card ℓ - S.card) • ∑ f ∈ markedAssignments (α := α) S, F f) =
      ∑ f ∈ markedCoveringAssignments (α := α) (ℓ := ℓ), F f := by
  simp_rw [sum_markedAssignments_eq_sum_ite, Finset.smul_sum]
  rw [Finset.sum_comm]
  unfold markedCoveringAssignments
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [smul_ite, smul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  rw [show Fintype.card ℓ = (Finset.univ : Finset ℓ).card by simp,
    sum_alternating_supersets_real _ _ (Finset.subset_univ _)]
  by_cases hf : markedAssignmentSupport f = Finset.univ
  · simp [hf, (markedAssignmentSupport_eq_univ_iff f).mp hf]
  · simp only [hf, ite_false, zero_smul,
      not_iff_not.mpr (markedAssignmentSupport_eq_univ_iff f) |>.mp hf]

/-- Full marked-product integrability implies every assignment integral is legitimate. -/
theorem integrable_markedAssignmentMeasure {α ℓ E V : Type*}
    [Fintype α] [Fintype ℓ] [MeasurableSpace E] [NormedAddCommGroup V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (H : (α → E) → V) (hH : Integrable H (markedProductMeasure μ ν Finset.univ))
    (f : α → Option ℓ) : Integrable H (markedAssignmentMeasure μ ν f) := by
  apply hH.mono_measure
  rw [markedProductMeasure_eq_sum_assignments, markedAssignments_univ]
  exact Finset.single_le_sum (fun _ _ => Measure.zero_le _) (Finset.mem_univ f)

/-- The only integrability premise is that for the full marked product. -/
theorem integrable_markedProductMeasure_of_full {α ℓ E V : Type*}
    [Fintype α] [Fintype ℓ] [MeasurableSpace E] [NormedAddCommGroup V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (H : (α → E) → V) (hH : Integrable H (markedProductMeasure μ ν Finset.univ))
    (S : Finset ℓ) : Integrable H (markedProductMeasure μ ν S) := by
  rw [markedProductMeasure_eq_sum_assignments]
  exact integrable_finsetSum_measure.mpr
    (fun f _ => integrable_markedAssignmentMeasure μ ν H hH f)

/-- Full inclusion–exclusion extracts precisely the actual assignment integrals
which cover every mark at least once. This works for real or complex observables. -/
theorem alternating_integral_markedProductMeasure {α ℓ E V : Type*}
    [Fintype α] [Fintype ℓ] [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (H : (α → E) → V) (hH : Integrable H (markedProductMeasure μ ν Finset.univ)) :
    (∑ S ∈ (Finset.univ : Finset ℓ).powerset,
      (-1 : ℝ) ^ (Fintype.card ℓ - S.card) • ∫ x, H x ∂markedProductMeasure μ ν S) =
      ∑ f ∈ markedCoveringAssignments (α := α) (ℓ := ℓ),
        ∫ x, H x ∂markedAssignmentMeasure μ ν f := by
  simp_rw [integral_markedProductMeasure μ ν _ H
    (integrable_markedProductMeasure_of_full μ ν H hH _)]
  exact alternating_sum_markedAssignments _

/-- Each mark is used by exactly one particle slot. -/
def markedExactlyOnceAssignments {α ℓ : Type*} [Fintype α] [Fintype ℓ] : Finset (α → Option ℓ) :=
  Finset.univ.filter (fun f => ∀ j, ∃! a, f a = some j)

/-- Two distinct slots use the same marked measure. -/
def MarkedAssignmentDuplicate {α ℓ : Type*} (f : α → Option ℓ) : Prop :=
  ∃ j a b, a ≠ b ∧ f a = some j ∧ f b = some j

theorem markedExactlyOnceAssignments_subset_covering {α ℓ : Type*} [Fintype α] [Fintype ℓ] :
    markedExactlyOnceAssignments (α := α) (ℓ := ℓ) ⊆ markedCoveringAssignments := by
  intro f hf
  have he := (Finset.mem_filter.mp hf).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (he j).exists⟩

theorem duplicate_of_covering_not_exactlyOnce {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (f : α → Option ℓ) (hf : f ∈ markedCoveringAssignments)
    (hn : f ∉ markedExactlyOnceAssignments) : MarkedAssignmentDuplicate f := by
  by_contra hdup
  apply hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun j => ?_⟩
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hf).2 j
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hba
  exact hdup ⟨j, a, b, Ne.symm hba, ha, hb⟩

/-- Duplicate marked slots disappear when the original integrand vanishes
almost everywhere under their actual assignment product measures. -/
theorem alternating_integral_markedProductMeasure_exactlyOnce {α ℓ E V : Type*}
    [Fintype α] [Fintype ℓ] [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : α → Measure E) (ν : α → ℓ → Measure E)
    [∀ a, SigmaFinite (μ a)] [∀ a j, SigmaFinite (ν a j)]
    (H : (α → E) → V) (hH : Integrable H (markedProductMeasure μ ν Finset.univ))
    (hdup : ∀ f : α → Option ℓ, MarkedAssignmentDuplicate f →
      ∀ᵐ x ∂markedAssignmentMeasure μ ν f, H x = 0) :
    (∑ S ∈ (Finset.univ : Finset ℓ).powerset,
      (-1 : ℝ) ^ (Fintype.card ℓ - S.card) • ∫ x, H x ∂markedProductMeasure μ ν S) =
      ∑ f ∈ markedExactlyOnceAssignments (α := α) (ℓ := ℓ),
        ∫ x, H x ∂markedAssignmentMeasure μ ν f := by
  rw [alternating_integral_markedProductMeasure μ ν H hH]
  symm
  apply Finset.sum_subset markedExactlyOnceAssignments_subset_covering
  intro f hf hn
  exact integral_eq_zero_of_ae (hdup f (duplicate_of_covering_not_exactlyOnce f hf hn))

end InfiniteDyson
