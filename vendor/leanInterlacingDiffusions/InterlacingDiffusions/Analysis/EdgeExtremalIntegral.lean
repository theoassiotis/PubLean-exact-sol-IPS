module

public import InterlacingDiffusions.Analysis.EdgeOrderedIntegral
public import InterlacingDiffusions.Analysis.EdgeTerminalPrimitive
import InterlacingDiffusions.Analysis.EdgeDeterminantDensityData

set_option backward.isDefEq.respectTransparency false

/-! The two ordered terminal integrals of Corollary 4.3 of
arXiv:1607.07182v3. The upper-tail signs follow from spatial reflection
of the literal entries. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace InterlacingDiffusions

private theorem matrix_of_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix.of M = M := by
  ext i j
  exact Matrix.of_apply M i j

/-- The left-edge terminal region from Corollary 4.3, in descending
edge rank order. -/
def edgeUpperTerminalRegion {n : ℕ} (I : Set ℝ) (z : ℝ) : Set (Fin n → ℝ) :=
  {y | StrictAnti y ∧ ∀ j, y j ∈ I ∩ Ici z}

/-- The determinant in Corollary 4.3. On the left edge the displayed
minus is applied to every matrix entry. -/
def edgeExtremalDeterminant {n : ℕ} (upper : Bool) (I : Set ℝ)
    (p : Fin n → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n =>
    if upper then -edgeUpperScalarEntry I (p i) ((i.val : ℤ) - j.val + 1) t (x i) z
    else edgeLowerScalarEntry I (p i) ((i.val : ℤ) - j.val + 1) t (x i) z).det

/-- Genuine smoothness, and scalar moments at the terminal end, suffice
for the lower ordered integral when the signed determinant is integrable
on the region. -/
theorem integral_edgeLowerDeterminant_terminal {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p : Fin n → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Fin n → ℝ) {z : ℝ} (hz : z ∈ I)
    (hp : ∀ i, Measurable (p i t (x i)))
    (hc : ∀ i, ContDiffOn ℝ ∞ (p i t (x i)) I)
    (hmom : ∀ i d, ∀ y ∈ I, IntegrableOn (fun w => edgePrimitiveWeight d y w * p i t (x i) w)
      (I ∩ Iic y))
    (hInt : IntegrableOn (edgeDeterminant (fun i => edgeLowerScalarEntry I (p i)) t x)
      (edgeLowerTerminalRegion I z)) :
    (∫ y in edgeLowerTerminalRegion I z,
      edgeDeterminant (fun i => edgeLowerScalarEntry I (p i)) t x y) =
      edgeExtremalDeterminant false I p t x z := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion hI hIC hz
  let F (i : Fin n) (k : ℤ) := edgeLowerScalarEntry I (p i) k t (x i)
  have hD (i : Fin n) (k : ℤ) (u : ℝ) (hu : u ∈ I) :
      HasDerivAt (F i (k+1)) (F i k u) u :=
    hasDerivAt_edgeLowerScalarEntry_terminal hI hIC (p i) t (x i) (hp i) (hc i) (hmom i) k hu
  have hC (i : Fin n) (k : ℤ) : ContinuousOn (F i k) I := by
    have h := HasDerivAt.continuousOn (fun u hu => hD i (k-1) u hu)
    rwa [sub_add_cancel] at h
  have hTail (i : Fin n) : Tendsto (fun m => F i ((i.val : ℤ)+1) (E.lower m)) atTop (𝓝 0) :=
    tendsto_edgeLowerScalarEntry_left_exhaustion hI.measurableSet E (p i) t (x i) (hp i) i.val
      (hmom i i.val z hz)
  have hh := integral_edgeDeterminant_ordered hn hIC hz E F hC hD hInt hTail
  simpa only [F,edgeDeterminant,rowKernelDet,edgeKernelRow,edgeIntegratedMatrix,
    edgeExtremalDeterminant,ite_self,Bool.false_eq_true,ite_false,matrix_of_eq] using hh

/-- The shifted upper determinant, including the source minus in each
entry, equals the shifted lower determinant under spatial reflection. -/
theorem edgeExtremalDeterminant_upper_eq_spatial_reflection {n : ℕ} (I : Set ℝ)
    (p : Fin n → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Fin n → ℝ) (z : ℝ) :
    edgeExtremalDeterminant true I p t x z =
      edgeExtremalDeterminant false ((fun w : ℝ => -w) ⁻¹' I)
        (fun i => edgeReflectDensity (p i)) t (-x) (-z) := by
  let J := (fun w : ℝ => -w) ⁻¹' I
  let S (i : Fin n) (m : ℤ) (t x y : ℝ) := -edgeUpperScalarEntry I (p i) (m+1) t x y
  let R (i : Fin n) (m : ℤ) := edgeLowerScalarEntry J (edgeReflectDensity (p i)) (m+1)
  have h := edgeDeterminant_eq_of_reflected_entries S R t x (fun _ => z) (by
    intro i j
    dsimp only [S,R,J]
    rw [edgeUpperScalarEntry_eq_reflected I (p i), zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num),
      zpow_one]
    ring)
  simpa only [edgeExtremalDeterminant,S,R,J,edgeDeterminant,rowKernelDet,edgeKernelRow,
    ite_true,Bool.false_eq_true,ite_false,Pi.neg_apply,matrix_of_eq] using h

private theorem preimage_edgeLowerTerminalRegion_neg {n : ℕ} (I : Set ℝ) (z : ℝ) :
    (fun y : Fin n → ℝ => -y) ⁻¹' edgeLowerTerminalRegion
      ((fun w : ℝ => -w) ⁻¹' I) (-z) = edgeUpperTerminalRegion I z := by
  ext y
  change (StrictMono (-y) ∧ ∀ j, -y j ∈ ((fun w : ℝ => -w) ⁻¹' I) ∩ Iic (-z)) ↔
    (StrictAnti y ∧ ∀ j, y j ∈ I ∩ Ici z)
  simp only [mem_preimage, mem_inter_iff, mem_Iic, mem_Ici, neg_neg, neg_le_neg_iff,
    StrictMono, StrictAnti, Pi.neg_apply, neg_lt_neg_iff]

/-- The decreasing terminal integral uses the same ordered Fubini
identity after spatial reflection. -/
theorem integral_edgeUpperDeterminant_terminal {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsOpen I) (hIC : OrdConnected I)
    (p : Fin n → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Fin n → ℝ) {z : ℝ} (hz : z ∈ I)
    (hp : ∀ i, Measurable (p i t (x i)))
    (hc : ∀ i, ContDiffOn ℝ ∞ (p i t (x i)) I)
    (hmom : ∀ i d, ∀ y ∈ I, IntegrableOn (fun w => edgePrimitiveWeight d w y * p i t (x i) w)
      (I ∩ Ici y))
    (hInt : IntegrableOn (edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) t x)
      (edgeUpperTerminalRegion I z)) :
    (∫ y in edgeUpperTerminalRegion I z,
      edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) t x y) =
      edgeExtremalDeterminant true I p t x z := by
  let J := (fun w : ℝ => -w) ⁻¹' I
  let pr (i : Fin n) := edgeReflectDensity (p i)
  let f : (Fin n → ℝ) → ℝ :=
    edgeDeterminant (fun i => edgeLowerScalarEntry J (pr i)) t (-x)
  have hJ : IsOpen J := hI.preimage continuous_neg
  have hJC : OrdConnected J := hIC.preimage_anti (fun _ _ h => neg_le_neg h)
  have hz' : -z ∈ J := by simpa [J] using hz
  have hp' (i : Fin n) : Measurable (pr i t ((-x) i)) := by
    change Measurable (fun w => edgeReflectDensity (p i) t ((-x) i) w)
    simpa only [J,pr,edgeReflectDensity,Pi.neg_apply,neg_neg,Function.comp_def] using
      (hp i).comp measurable_neg
  have hc' (i : Fin n) : ContDiffOn ℝ ∞ (pr i t ((-x) i)) J := by
    change ContDiffOn ℝ ∞ (fun w => edgeReflectDensity (p i) t ((-x) i) w) J
    simpa only [pr,edgeReflectDensity,Pi.neg_apply,neg_neg,Function.comp_def,id_eq] using
      (hc i).comp (contDiff_id.neg.contDiffOn : ContDiffOn ℝ ∞ (fun w : ℝ => -w) J)
        (fun _ hw => hw)
  have hMom' (i : Fin n) (d : ℕ) (y : ℝ) (hy : y ∈ J) :
      IntegrableOn (fun w => edgePrimitiveWeight d y w * pr i t ((-x) i) w) (J ∩ Iic y) :=
    integrableOn_edgePrimitiveWeight_reflected (p i) d t ((-x) i) y
      (by simpa only [Pi.neg_apply,neg_neg] using hmom i d (-y) hy)
  have hemb : MeasurableEmbedding (fun y : Fin n → ℝ => -y) :=
    (Homeomorph.neg (Fin n → ℝ)).isClosedEmbedding.measurableEmbedding
  have hpres := Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))
  have hEq : f ∘ (fun y : Fin n → ℝ => -y) =
      edgeDeterminant (fun i => edgeUpperScalarEntry I (p i)) t x := by
    funext y
    exact (edgeUpperDeterminant_eq_spatial_reflection I p t x y).symm
  have hInt' : IntegrableOn f (edgeLowerTerminalRegion J (-z)) := by
    apply (hpres.integrableOn_comp_preimage hemb).mp
    rwa [preimage_edgeLowerTerminalRegion_neg, hEq]
  have h := hpres.setIntegral_preimage_emb hemb f (edgeLowerTerminalRegion J (-z))
  change (∫ y in (fun y : Fin n → ℝ => -y) ⁻¹' edgeLowerTerminalRegion J (-z),
    (f ∘ (fun y : Fin n → ℝ => -y)) y) = _ at h
  rw [preimage_edgeLowerTerminalRegion_neg, hEq] at h
  rw [h, integral_edgeLowerDeterminant_terminal hn hJ hJC pr t (-x) hz' hp' hc' hMom' hInt',
    edgeExtremalDeterminant_upper_eq_spatial_reflection]

end InterlacingDiffusions
