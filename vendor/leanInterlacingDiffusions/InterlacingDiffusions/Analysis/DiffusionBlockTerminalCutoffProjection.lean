module

public import InterlacingDiffusions.Analysis.DiffusionTerminalClippedProjection

/-! The literal terminal-X projections in both interlacing conventions, proved
by compact cutoffs of the inverse fibre. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
/-- The actual unequal-size block density is integrable on the terminal inverse
fibre and projects to the dual killed determinant. Only local primitive data
and the two endpoint traces enter the compact-cutoff limit. -/
theorem integral_diffusionUnequalDensity_terminal_of_compact_cutoffs {n : ℕ}
    {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (hz : Monotone z) (hI : ∀ j, z j ∈ I)
    (hp : ∀ i, J.PrimitiveData (p (x i)) (F (x i)))
    (hC : ∀ i, J.PrimitiveData (diffusionTerminalC p mhat (y i))
      (diffusionTerminalPrimitive F mhat (y i)))
    (hFl : ∀ i, Tendsto (fun k => F (x i) (J.left k)) atTop (𝓝 0))
    (hFr : ∀ i, Tendsto (fun k => F (x i) (J.right k)) atTop (𝓝 1))
    (hGl : ∀ i, Tendsto (fun k => diffusionTerminalPrimitive F mhat (y i) (J.left k))
      atTop (𝓝 0))
    (hGr : ∀ i, Tendsto (fun k => diffusionTerminalPrimitive F mhat (y i) (J.right k))
      atTop (𝓝 0))
    (hm : ∀ i, mhat (y i) ≠ 0)
    (hderiv : ∀ i j, deriv (fun r => F r (z j)) (y i) = -phat (z j) (y i))
    (hsym : ∀ i j, phat (z j) (y i) * mhat (z j) = phat (y i) (z j) * mhat (y i))
    (hnonneg : ∀ᵐ xp ∂((Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)).restrict
      (inverseFibre z)), 0 ≤ BlockFormula.unequalDensity p F phat mhat x xp y z) :
    IntegrableOn (fun xp => BlockFormula.unequalDensity p F phat mhat x xp y z)
      (inverseFibre z) (Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) ∧
    (∫ xp in inverseFibre z, BlockFormula.unequalDensity p F phat mhat x xp y z
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) = determinantKernel phat y z := by
  simp_rw [BlockFormula.unequalDensity_eq_diffusionBlockDensity] at hnonneg ⊢
  simp only [IntegrableOn, inverseFibre_eq_pi, Measure.restrict_pi_pi] at hnonneg ⊢
  let U : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of (fun i j => F (x i) (z j))
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => diffusionTerminalPrimitive F mhat (y i) (z j))
  let A := Matrix.fromRows (columnDifferences (Matrix.of (fun i => Fin.snoc (U i) 1)))
    (columnDifferences (Matrix.of (fun i => Fin.snoc (G i) 0)))
  let b : Matrix (Fin (n + 1)) (Fin n) ℝ := fun i j => if i.val ≤ j.val then 1 else 0
  have hA : ∀ i j, Tendsto (fun k => ∫ u in inverseFibreInterval z j,
      diffusionTerminalColumns p mhat x y i j u ∂(volume.restrict (J.interval k)))
      atTop (𝓝 (A i j)) := by
    intro i j
    cases i with
    | inl i =>
      have ht := tendsto_unequal_terminalIntervalIntegral_of_compact_cutoffs
        J (hp i) z hz hI j (hFl i) (hFr i)
      have hUrow : U i = (fun j => F (x i) (z j)) := by
        funext j
        exact Matrix.of_apply _ _ _
      simpa only [diffusionTerminalColumns, Sum.elim_inl, sub_zero, A,
        Matrix.fromRows_apply_inl, columnDifferences, Matrix.of_apply, hUrow] using ht
    | inr i =>
      have ht := tendsto_unequal_terminalIntervalIntegral_of_compact_cutoffs
        J (hC i) z hz hI j (hGl i) (hGr i)
      have hGrow : G i = (fun j => diffusionTerminalPrimitive F mhat (y i) (z j)) := by
        funext j
        exact Matrix.of_apply _ _ _
      simpa only [diffusionTerminalColumns, Sum.elim_inr, sub_zero, A,
        Matrix.fromRows_apply_inr, columnDifferences, Matrix.of_apply, hGrow] using ht
  obtain ⟨hi, heq⟩ := integral_diffusionBlockDensity_terminal_of_compact_cutoffs
    J (inverseFibreInterval z) b p F phat mhat x y z (fun i => (hp i).integrableOn)
    (fun i => (hC i).integrableOn) A hA hnonneg
  refine ⟨hi, heq.trans ?_⟩
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => mhat (z j) * G i j)
  have hW : W = BlockFormula.D phat y z := by
    ext i j
    exact diffusionTerminalPrimitive_speed F phat mhat (y i) (z j) (hm i) (hderiv i j) (hsym i j)
  have hright : diffusionTerminalFixedColumns b F phat mhat x y z =
      Matrix.fromRows (Matrix.of (fun i j => mhat (z j) * (U i j - interlacingStep n i j))) W := by
    rw [hW]
    rfl
  rw [hright]
  unfold A
  rw [Matrix.fromCols_fromRows_eq_fromBlocks, det_integrated_diffusion_block U G (fun j => mhat (z j))]
  change W.det = _
  rw [hW]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual equal-size block density is integrable on the terminal inverse
fibre and projects to the dual killed determinant. The CDFs include whatever
left atom is already present. The limit uses no left trace. -/
theorem integral_diffusionEqualDensity_terminal_of_compact_cutoffs {n : ℕ}
    {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x y z : Fin n → ℝ)
    (hz : Monotone z) (hI : ∀ j, z j ∈ I)
    (hp : ∀ i, J.PrimitiveData (p (x i)) (F (x i)))
    (hC : ∀ i, J.PrimitiveData (diffusionTerminalC p mhat (y i))
      (diffusionTerminalPrimitive F mhat (y i)))
    (hFr : ∀ i, Tendsto (fun k => F (x i) (J.right k)) atTop (𝓝 1))
    (hGr : ∀ i, Tendsto (fun k => diffusionTerminalPrimitive F mhat (y i) (J.right k))
      atTop (𝓝 0))
    (hm : ∀ i, mhat (y i) ≠ 0)
    (hderiv : ∀ i j, deriv (fun r => F r (z j)) (y i) = -phat (z j) (y i))
    (hsym : ∀ i j, phat (z j) (y i) * mhat (z j) = phat (y i) (z j) * mhat (y i))
    (hnonneg : ∀ᵐ xp ∂((Measure.pi (fun _ : Fin n => volume.restrict I)).restrict
      (equalInverseFibre z)), 0 ≤ BlockFormula.equalDensity p F phat mhat x xp y z) :
    IntegrableOn (fun xp => BlockFormula.equalDensity p F phat mhat x xp y z)
      (equalInverseFibre z) (Measure.pi (fun _ : Fin n => volume.restrict I)) ∧
    (∫ xp in equalInverseFibre z, BlockFormula.equalDensity p F phat mhat x xp y z
      ∂Measure.pi (fun _ : Fin n => volume.restrict I)) = determinantKernel phat y z := by
  simp_rw [BlockFormula.equalDensity_eq_diffusionBlockDensity] at hnonneg ⊢
  simp only [IntegrableOn, equalInverseFibre_eq_pi, Measure.restrict_pi_pi] at hnonneg ⊢
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => F (x i) (z j))
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => diffusionTerminalPrimitive F mhat (y i) (z j))
  let A := Matrix.fromRows ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - U) * suffixTransition n)
    ((-G) * suffixTransition n)
  let b : Matrix (Fin n) (Fin n) ℝ := fun i j => if i.val < j.val then 1 else 0
  have hA : ∀ i j, Tendsto (fun k => ∫ u in equalInverseFibreInterval z j,
      diffusionTerminalColumns p mhat x y i j u ∂(volume.restrict (J.interval k)))
      atTop (𝓝 (A i j)) := by
    intro i j
    cases i with
    | inl i =>
      have ht := tendsto_equal_terminalIntervalIntegral_of_compact_cutoffs J (hp i) z hz hI j (hFr i)
      simpa only [diffusionTerminalColumns, Sum.elim_inl, A, Matrix.fromRows_apply_inl,
        Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply, U] using ht
    | inr i =>
      have ht := tendsto_equal_terminalIntervalIntegral_of_compact_cutoffs J (hC i) z hz hI j (hGr i)
      simpa only [diffusionTerminalColumns, Sum.elim_inr, A, Matrix.fromRows_apply_inr,
        Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, G, zero_sub] using ht
  obtain ⟨hi, heq⟩ := integral_diffusionBlockDensity_terminal_of_compact_cutoffs
    J (equalInverseFibreInterval z) b p F phat mhat x y z (fun i => (hp i).integrableOn)
    (fun i => (hC i).integrableOn) A hA hnonneg
  refine ⟨hi, heq.trans ?_⟩
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => mhat (z j) * G i j)
  have hW : W = BlockFormula.D phat y z := by
    ext i j
    exact diffusionTerminalPrimitive_speed F phat mhat (y i) (z j) (hm i) (hderiv i j) (hsym i j)
  have hright : diffusionTerminalFixedColumns b F phat mhat x y z =
      Matrix.fromRows (Matrix.of (fun i j => mhat (z j) * (U i j - equalInterlacingStep n i j))) W := by
    rw [hW]
    rfl
  rw [hright]
  unfold A
  rw [Matrix.fromCols_fromRows_eq_fromBlocks,
    det_integrated_diffusion_equal_block U G (fun j => mhat (z j))]
  change W.det = _
  rw [hW]
  rfl

end InterlacingDiffusions
