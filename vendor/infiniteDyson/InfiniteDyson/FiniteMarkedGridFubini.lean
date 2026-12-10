module

public import InfiniteDyson.FiniteMarkedDysonArray
public import InfiniteDyson.FiniteMarkedAssignmentFubini

/-! Exact integration of the Dirac coefficients on a fixed vector of
observation times. A labelled slot can only carry a mark at its own time. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal BigOperators Classical

namespace InfiniteDyson

variable {ι : Type*} [Fintype ι] {m n : ℕ}

/-- Every selected slot has the observation level of the corresponding mark. -/
def gridMarkCompatible (level : ι → Fin m) (e : ι ↪ Fin m × Fin n) : Prop :=
  ∀ i, (e i).1 = level i

/-- The density obtained by inserting each mark into a distinct compatible
particle slot and integrating all remaining coordinates. -/
def gridMarkedFibreSum (level : ι → Fin m) (H : ((Fin m × Fin n) → ℝ) → ℝ)
    (z : ι → ℝ) : ℝ :=
  ∑ e : ι ↪ Fin m × Fin n, if gridMarkCompatible level e then
    ∫ x, H x ∂markedAssignmentMeasure (fun _ => volume)
      (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e)
  else 0

theorem gridMarkedFibreSum_nonneg (level : ι → Fin m) (H : ((Fin m × Fin n) → ℝ) → ℝ)
    (hH : ∀ x, 0 ≤ H x) (z : ι → ℝ) : 0 ≤ gridMarkedFibreSum level H z := by
  unfold gridMarkedFibreSum
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact integral_nonneg hH
  · exact le_rfl

private theorem markedDysonSlotAssignment_eq_dirac {level : ι → Fin m} (z : ι → ℝ)
    (e : ι ↪ Fin m × Fin n) (he : gridMarkCompatible level e) :
    markedAssignmentMeasure markedDysonSlotBase (markedDysonSlotMark level z) (markedAssignmentOfSlot e) =
      markedAssignmentMeasure (fun _ => volume) (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e) := by
  unfold markedAssignmentMeasure
  congr 1
  funext a
  cases hf : markedAssignmentOfSlot e a with
  | none => rfl
  | some j =>
    have ha := (markedAssignmentOfSlot_eq_some_iff e a j).mp hf
    have ht : a.1 = level j := ha ▸ he j
    simp only [markedSlotMeasure, markedDysonSlotMark, ite_eq_left ht]

private theorem ae_gridSlot_eq_of_marked {level : ι → Fin m} (z : ι → ℝ)
    (f : Fin m × Fin n → Option ι) (a : Fin m × Fin n) (i : ι)
    (hf : f a = some i) (ht : a.1 = level i) :
    ∀ᵐ x ∂markedAssignmentMeasure markedDysonSlotBase (markedDysonSlotMark level z) f, x a = z i := by
  let μ b := markedSlotMeasure markedDysonSlotBase (markedDysonSlotMark level z) b (f b)
  let : ∀ b, SigmaFinite (μ b) := fun b => by
    dsimp only [μ]
    cases f b <;> dsimp only [markedSlotMeasure] <;> infer_instance
  have hm : μ a = Measure.dirac (z i) := by
    simp only [μ, hf, markedSlotMeasure, markedDysonSlotMark, ite_eq_left ht]
  have hμ : ∀ᵐ u ∂μ a, u = z i := by
    rw [hm, ae_dirac_eq]
    simp
  change ∀ᵐ x ∂Measure.pi μ, Function.eval a x = z i
  exact (Measure.quasiMeasurePreserving_eval μ a).ae hμ

private theorem ae_gridMark_duplicate_zero (level : ι → Fin m) (z : ι → ℝ)
    (H : ((Fin m × Fin n) → ℝ) → ℝ)
    (hcollision : ∀ y k i j, i ≠ j → y (k,i) = y (k,j) → H y = 0)
    (f : Fin m × Fin n → Option ι) (hf : MarkedAssignmentDuplicate f) :
    ∀ᵐ x ∂markedAssignmentMeasure markedDysonSlotBase (markedDysonSlotMark level z) f, H x = 0 := by
  obtain ⟨i, a, b, hab, ha, hb⟩ := hf
  by_cases hla : a.1 = level i
  · by_cases hlb : b.1 = level i
    · filter_upwards [ae_gridSlot_eq_of_marked z f a i ha hla,
        ae_gridSlot_eq_of_marked z f b i hb hlb] with x hxa hxb
      rcases a with ⟨k,u⟩
      rcases b with ⟨l,v⟩
      have hkl : k=l := hla.trans hlb.symm
      subst l
      exact hcollision x k u v (fun h => hab (Prod.ext rfl h)) (hxa.trans hxb.symm)
    · have hz := markedAssignmentMeasure_eq_zero_of_marked_zero markedDysonSlotBase
        (markedDysonSlotMark level z) f b i hb (ite_eq_right hlb)
      simp only [hz, ae_zero, Filter.eventually_bot]
  · have hz := markedAssignmentMeasure_eq_zero_of_marked_zero markedDysonSlotBase
      (markedDysonSlotMark level z) f a i ha (ite_eq_right hla)
    simp only [hz, ae_zero, Filter.eventually_bot]

/-- Extracting all marks from the physical row product gives exactly the
finite slot-insertion sum. Repeated use of a mark forces a collision or a
zero measure at an incompatible level. -/
theorem alternating_markedDyson_integral_eq_fibre (level : ι → Fin m) (z : ι → ℝ)
    (H : ((Fin m × Fin n) → ℝ) → ℝ)
    (hcollision : ∀ y k i j, i ≠ j → y (k,i) = y (k,j) → H y = 0)
    (hH : Integrable H (markedProductMeasure markedDysonSlotBase
      (markedDysonSlotMark level z) Finset.univ)) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ)^(Fintype.card ι-S.card) •
      ∫ x, H x ∂markedProductMeasure markedDysonSlotBase (markedDysonSlotMark level z) S) =
      gridMarkedFibreSum level H z := by
  rw [alternating_integral_markedProductMeasure_exactlyOnce _ _ _ hH
    (ae_gridMark_duplicate_zero level z H hcollision)]
  let A := markedExactlyOnceAssignments (α:=Fin m × Fin n) (ℓ:=ι)
  let F (f : Fin m × Fin n → Option ι) := ∫ x, H x ∂markedAssignmentMeasure
    markedDysonSlotBase (markedDysonSlotMark level z) f
  let e := markedSlotAssignmentEquiv (Fin m × Fin n) ι
  let hco : (↥A : Type _) ≃ {f : Fin m × Fin n → Option ι // ∀ j, ∃! a, f a = some j} :=
    Equiv.subtypeEquivRight (fun f => by simp [A, markedExactlyOnceAssignments])
  calc
    _ = ∑ f : A, F f.val := (Finset.sum_coe_sort A F).symm
    _ = ∑ g : ι ↪ Fin m × Fin n, F (markedAssignmentOfSlot g) := by
      refine ((e.trans hco.symm).sum_comp (fun f : A => F f.val)).symm.trans ?_
      apply Finset.sum_congr rfl
      intro g _
      rfl
    _ = _ := by
      unfold gridMarkedFibreSum
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : gridMarkCompatible level g
      · rw [ite_eq_left hg]
        unfold F
        rw [markedDysonSlotAssignment_eq_dirac z g hg]
      · rw [ite_eq_right hg]
        obtain ⟨j, hj⟩ := not_forall.mp hg
        exact integral_markedAssignmentMeasure_eq_zero_of_marked_zero _ _ _ (g j) j
          (markedAssignmentOfSlot_mark g j) (ite_eq_right hj) H

private theorem integrable_bounded_gridSlot_weight (e : ι ↪ Fin m × Fin n)
    (H : ((Fin m × Fin n) → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun y => g (y ∘ e) • H y) := by
  have hgm : Measurable (fun y : (Fin m × Fin n) → ℝ => g (y ∘ e)) :=
    hg.comp (Measurable.of_eval fun j => measurable_pi_apply (e j))
  apply (hH.norm.const_mul C).mono' (hgm.aestronglyMeasurable.smul hH.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖g (y ∘ e) • H y‖ ≤ C * ‖H y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem integrable_gridMarkedFibreSum_mul (level : ι → Fin m)
    (H : ((Fin m × Fin n) → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => g z • gridMarkedFibreSum level H z) := by
  simp_rw [gridMarkedFibreSum, Finset.smul_sum]
  apply integrable_finsetSum
  intro e _
  by_cases he : gridMarkCompatible level e
  · simp only [ite_eq_left he]
    have h := integrable_markedAssignmentMeasure_section (markedAssignmentOfSlot e)
      (markedAssignmentOfSlot_exactlyOnce e) H g (by
        simpa only [markedAssignmentSlot_assignmentOfSlot] using
          integrable_bounded_gridSlot_weight e H hH g hg C hC)
    exact h
  · simp only [ite_eq_right he, smul_zero]
    exact integrable_zero _ _ _

/-- Testing the inserted density integrates exactly the labelled compatible
factorial sum against the ordinary full Gaussian-row weight. -/
theorem integral_gridMarkedFibreSum_mul (level : ι → Fin m)
    (H : ((Fin m × Fin n) → ℝ) → ℝ) (hH : Integrable H)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C) :
    (∫ z, g z • gridMarkedFibreSum level H z) =
      ∫ y, (∑ e : ι ↪ Fin m × Fin n, if gridMarkCompatible level e then g (y ∘ e) else 0) • H y := by
  have hf (e : ι ↪ Fin m × Fin n) (he : gridMarkCompatible level e) :=
    integral_markedAssignmentMeasure_fubini (markedAssignmentOfSlot e)
      (markedAssignmentOfSlot_exactlyOnce e) H g (by
        simpa only [markedAssignmentSlot_assignmentOfSlot] using
          integrable_bounded_gridSlot_weight e H hH g hg C hC)
  have hi (e : ι ↪ Fin m × Fin n) : Integrable (fun z => g z •
      (if gridMarkCompatible level e then ∫ x, H x ∂markedAssignmentMeasure
        (fun _ => volume) (fun _ i => Measure.dirac (z i)) (markedAssignmentOfSlot e) else 0)) := by
    by_cases he : gridMarkCompatible level e
    · simp only [ite_eq_left he]
      exact integrable_markedAssignmentMeasure_section (markedAssignmentOfSlot e)
        (markedAssignmentOfSlot_exactlyOnce e) H g (by
          simpa only [markedAssignmentSlot_assignmentOfSlot] using
            integrable_bounded_gridSlot_weight e H hH g hg C hC)
    · simp only [ite_eq_right he, smul_zero]
      exact integrable_zero _ _ _
  have hj (e : ι ↪ Fin m × Fin n) : Integrable (fun y =>
      (if gridMarkCompatible level e then g (y ∘ e) else 0) • H y) := by
    by_cases he : gridMarkCompatible level e
    · simpa only [ite_eq_left he] using integrable_bounded_gridSlot_weight e H hH g hg C hC
    · simp only [ite_eq_right he, zero_smul]
      exact integrable_zero _ _ _
  simp_rw [gridMarkedFibreSum, Finset.smul_sum, Finset.sum_smul]
  rw [integral_finsetSum _ (fun e _ => hi e), integral_finsetSum _ (fun e _ => hj e)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : gridMarkCompatible level e
  · simpa only [ite_eq_left he, markedAssignmentSlot_assignmentOfSlot] using hf e he
  · simp only [ite_eq_right he, smul_zero, zero_smul, integral_zero]

end InfiniteDyson
