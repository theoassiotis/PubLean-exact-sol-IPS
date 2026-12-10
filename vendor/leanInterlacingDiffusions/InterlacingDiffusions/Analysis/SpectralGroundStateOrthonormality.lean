module

public import InterlacingDiffusions.Analysis.SpectralGroundState
public import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-! Actual ordered-chamber L² normalization and orthonormality for increasing
finite selections from a supplied scalar orthonormal family. No completeness,
spectral ordering or positivity of the selected determinants is asserted. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace InterlacingDiffusions

theorem integrable_spectralDeterminant_mul {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (φ ψ : Fin n → ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun y => φ i y * ψ j y) μ) :
    Integrable (fun y => spectralDeterminant φ y * spectralDeterminant ψ y)
      (orderedSpectralMeasure μ n) :=
  integrableOn_ordered_andreief μ φ ψ hint

/-- Scalar L² functions give an actual chamber L² determinant. -/
theorem memLp_spectralDeterminant {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, Measurable (φ i))
    (hLp : ∀ i, MemLp (φ i) 2 μ) :
    MemLp (spectralDeterminant φ) 2 (orderedSpectralMeasure μ n) := by
  apply (memLp_two_iff_integrable_sq (measurable_spectralDeterminant φ hφ).aestronglyMeasurable).mpr
  simpa only [pow_two] using
    integrable_spectralDeterminant_mul μ φ φ (fun i j => (hLp i).integrable_mul (hLp j))

/-- Distinct increasing selections of equal finite size miss an index. -/
lemma increasing_spectralSelection_exists_missing {n : ℕ} {κ : Type*} [LinearOrder κ]
    {a b : Fin n → κ} (ha : StrictMono a) (hb : StrictMono b) (hab : a ≠ b) :
    ∃ i, ∀ j, a i ≠ b j := by
  by_contra! h
  have hs : Finset.univ.image a ⊆ Finset.univ.image b := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i,_,rfl⟩
    rcases h i with ⟨j,hj⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
  have hi : Finset.univ.image a = Finset.univ.image b := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injective _ ha.injective,
      Finset.card_image_of_injective _ hb.injective]
  have hr : Set.range a = Set.range b := by
    ext y
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using
      (Iff.of_eq (congrArg (fun s => y ∈ s) hi))
  exact hab (ha.eq_of_range_eq hb hr)

/-- Ordered-chamber determinant orthogonality for increasing selections.
The scalar family is supplied by its actual L² and Gram relations. -/
theorem integral_increasing_spectralDeterminant_mul {n : ℕ} {κ : Type*} [LinearOrder κ]
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (φ : κ → ℝ → ℝ) (hLp : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂μ = if i = j then 1 else 0)
    (a b : Fin n → κ) (ha : StrictMono a) (hb : StrictMono b) :
    (∫ y, spectralDeterminant (fun i => φ (a i)) y *
      spectralDeterminant (fun i => φ (b i)) y ∂orderedSpectralMeasure μ n) =
      if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simpa [pow_two] using
      integral_selected_spectralDeterminant_sq_eq_one μ φ a ha.injective
        (fun i j => (hLp i).integrable_mul (hLp j)) horth
  · rw [ite_eq_right hab,integral_spectralDeterminant_mul μ _ _
      (fun i j => (hLp (a i)).integrable_mul (hLp (b j)))]
    rcases increasing_spectralSelection_exists_missing ha hb hab with ⟨i,hi⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.of_apply,horth,ite_eq_right (hi j)]

/-- The actual L² class of a selected determinant. -/
def spectralDeterminantL2 {n : ℕ} {κ : Type*} (μ : Measure ℝ) [SigmaFinite μ]
    (φ : κ → ℝ → ℝ) (hφ : ∀ i, Measurable (φ i)) (hLp : ∀ i, MemLp (φ i) 2 μ)
    (a : Fin n → κ) : Lp ℝ 2 (orderedSpectralMeasure μ n) :=
  (memLp_spectralDeterminant μ (fun i => φ (a i)) (fun i => hφ (a i))
    (fun i => hLp (a i))).toLp (spectralDeterminant (fun i => φ (a i)))

lemma spectralDeterminantL2_ae_eq {n : ℕ} {κ : Type*} (μ : Measure ℝ) [SigmaFinite μ]
    (φ : κ → ℝ → ℝ) (hφ : ∀ i, Measurable (φ i)) (hLp : ∀ i, MemLp (φ i) 2 μ)
    (a : Fin n → κ) :
    spectralDeterminantL2 μ φ hφ hLp a =ᵐ[orderedSpectralMeasure μ n]
      spectralDeterminant (fun i => φ (a i)) :=
  MemLp.coeFn_toLp _

/-- True Hilbert-space orthonormality on the ordered chamber, indexed by
strictly increasing selections from the supplied scalar orthonormal family. -/
theorem orthonormal_spectralDeterminantL2 {n : ℕ} {κ : Type*} [LinearOrder κ]
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (φ : κ → ℝ → ℝ) (hφ : ∀ i, Measurable (φ i)) (hLp : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ y, φ i y * φ j y ∂μ = if i = j then 1 else 0) :
    Orthonormal ℝ (fun a : {a : Fin n → κ // StrictMono a} =>
      spectralDeterminantL2 μ φ hφ hLp a.val) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [L2.inner_def]
  calc
    _ = ∫ y, spectralDeterminant (fun i => φ (a.val i)) y *
        spectralDeterminant (fun i => φ (b.val i)) y ∂orderedSpectralMeasure μ n := by
      apply integral_congr_ae
      filter_upwards [spectralDeterminantL2_ae_eq μ φ hφ hLp a.val,
        spectralDeterminantL2_ae_eq μ φ hφ hLp b.val] with y hay hby
      rw [hay,hby]
      simp only [RCLike.inner_apply,conj_trivial]
      exact mul_comm _ _
    _ = _ := by
      simpa only [Subtype.val_inj] using
        integral_increasing_spectralDeterminant_mul μ φ hLp horth a.val b.val a.property b.property

end InterlacingDiffusions
