module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactTest

/-! The compact weak-chamber carrier used by the stopped block tests,
transported to the sum ordering of the determinant columns. -/

@[expose] public section
noncomputable section

open Set Matrix MeasureTheory
open scoped BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {nx ny m : ℕ}

/-- Reorder merged terminal ranks as upper and lower determinant columns. -/
def rankedProductTerminalEquiv (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    (Fin m → ℝ) ≃ᵐ ((Fin nx ⊕ Fin ny) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) r

@[simp] theorem rankedProductTerminalEquiv_apply (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (z : Fin m → ℝ) (i : Fin nx ⊕ Fin ny) :
    rankedProductTerminalEquiv r z i = z (r.symm i) := by
  simpa only [rankedProductTerminalEquiv,Equiv.apply_symm_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply r (β := fun _ => ℝ) z (r.symm i))


@[simp] theorem rankedProductTerminalEquiv_symm_apply (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (z : (Fin nx ⊕ Fin ny) → ℝ) (i : Fin m) :
    (rankedProductTerminalEquiv r).symm z i = z (r i) := by
  have h := rankedProductTerminalEquiv_apply r ((rankedProductTerminalEquiv r).symm z) (r i)
  simpa only [MeasurableEquiv.apply_symm_apply,Equiv.symm_apply_apply] using h.symm

theorem continuous_rankedProductTerminalEquiv_symm (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    Continuous (rankedProductTerminalEquiv r).symm := by
  apply continuous_pi
  intro i
  simpa only [rankedProductTerminalEquiv_symm_apply] using continuous_apply (r i)

/-- Product Lebesgue measure restricted to the transported compact
weak-chamber carrier. -/
def rankedProductTerminalMeasure (r : Fin m ≃ Fin nx ⊕ Fin ny) (K : Set (Fin m → ℝ)) :
    Measure ((Fin nx ⊕ Fin ny) → ℝ) :=
  volume.restrict (rankedProductTerminalEquiv r '' (K ∩ weakChamber m))

/-- A common compact interior carrier for every terminal coordinate. -/
theorem exists_rankedProductTerminalBox (r : Fin m ≃ Fin nx ⊕ Fin ny)
    {I : Set ℝ} {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m) :
    ∃ H : Set ℝ, IsCompact H ∧ H ⊆ I ∧
      rankedProductTerminalMeasure r K ≤ volume.restrict (blockTerminalBox nx ny H H) := by
  let H := ⋃ i : Fin m, (fun z : Fin m → ℝ => z i) '' K
  have hH : IsCompact H := isCompact_iUnion fun i => hK.image (continuous_apply i)
  have hHI : H ⊆ I := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := hi
    exact hKI hw i
  refine ⟨H,hH,hHI,Measure.restrict_mono ?_ le_rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  apply mem_univ_pi.mpr
  intro i
  have hi : z (r.symm i) ∈ H := mem_iUnion.mpr ⟨r.symm i,z,hz.1,rfl⟩
  cases i <;> simpa only [rankedProductTerminalEquiv_apply,Sum.elim_inl,Sum.elim_inr] using hi

/-- The ranked compact terminal integral is preserved exactly by
reordering its coordinate indices. -/
theorem integral_rankedCompactTerminalMeasure_eq_product
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (g : ((Fin nx ⊕ Fin ny) → ℝ) → ℝ) :
    (∫ z : K, g (rankedProductTerminalEquiv r z.val) ∂rankedCompactTerminalMeasure K) =
      ∫ z, g z ∂rankedProductTerminalMeasure r K := by
  let e := rankedProductTerminalEquiv r
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) r
  have hMap := e.restrict_map (volume : Measure (Fin m → ℝ)) (e '' (K ∩ weakChamber m))
  rw [he.map_eq,e.injective.preimage_image] at hMap
  change (∫ z : K, (g ∘ e) z.val ∂rankedCompactTerminalMeasure K) = ∫ z, g z ∂_
  rw [rankedCompactTerminalMeasure,integral_subtype_comap hK.measurableSet,← volume_pi,
    Measure.restrict_restrict hK.measurableSet]
  change (∫ x in K ∩ weakChamber m, g (e x)) = _
  rw [← integral_map_equiv (μ := volume.restrict (K ∩ weakChamber m)) e g,← hMap]
  rfl

/-- The product-carrier test is exactly the integrated ranked test
used in the stopped martingale identities. -/
theorem productBlockTest_rankedProductTerminalMeasure
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (p cdf phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (f : (Fin m → ℝ) → ℝ)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    productBlockTest (rankedProductTerminalMeasure r K) rank p cdf phat mhat
      (fun z => f ((rankedProductTerminalEquiv r).symm z)) t w =
      ∫ z : K, f z.val * C12Block.test rank p cdf phat mhat
        (fun i => z.val (r.symm (.inl i))) (fun j => z.val (r.symm (.inr j))) t w
        ∂rankedCompactTerminalMeasure K := by
  unfold productBlockTest
  rw [← integral_rankedCompactTerminalMeasure_eq_product r hK]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [MeasurableEquiv.symm_apply_apply,C12Block.test_eq_rowKernelDet,
    productBlockMatrix,rankedProductTerminalEquiv_apply,rowKernelDet]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
