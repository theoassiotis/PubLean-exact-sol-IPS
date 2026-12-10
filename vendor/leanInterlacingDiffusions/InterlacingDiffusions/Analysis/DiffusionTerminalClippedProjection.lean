module

public import InterlacingDiffusions.Analysis.DiffusionTerminalClippedLimits
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrability and projection of the nonnegative terminal-X block density
from its compact-cutoff determinant integrals. -/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
/-- If the integrals of the actual varying columns on compact cuts tend to
the entries of `A`, the nonnegative determinant integrates to the determinant
with those limiting columns. Rowwise integrability on the full fibre is
unnecessary. -/
theorem integral_diffusionBlockDensity_terminal_of_compact_cutoffs {nx ny : ℕ}
    {I : Set ℝ} (J : DiffusionTerminalCompactExhaustion I) (D : Fin nx → Set ℝ)
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y z : Fin ny → ℝ)
    (hp : ∀ i k, IntegrableOn (p (x i)) (J.interval k))
    (hC : ∀ i k, IntegrableOn (diffusionTerminalC p mhat (y i)) (J.interval k))
    (A : Matrix (Fin nx ⊕ Fin ny) (Fin nx) ℝ)
    (hA : ∀ i j, Tendsto
      (fun k => ∫ u in D j, diffusionTerminalColumns p mhat x y i j u
        ∂(volume.restrict (J.interval k))) atTop (𝓝 (A i j)))
    (hnonneg : ∀ᵐ xp ∂(Measure.pi fun j => (volume.restrict I).restrict (D j)),
      0 ≤ diffusionBlockDensity b p F phat mhat x xp y z) :
    Integrable (fun xp => diffusionBlockDensity b p F phat mhat x xp y z)
      (Measure.pi fun j => (volume.restrict I).restrict (D j)) ∧
    (∫ xp, diffusionBlockDensity b p F phat mhat x xp y z
      ∂(Measure.pi fun j => (volume.restrict I).restrict (D j))) =
      (Matrix.fromCols A (diffusionTerminalFixedColumns b F phat mhat x y z)).det := by
  let q (xp : Fin nx → ℝ) := diffusionBlockDensity b p F phat mhat x xp y z
  let μ : Measure (Fin nx → ℝ) := Measure.pi fun j => (volume.restrict I).restrict (D j)
  let φ (k : ℕ) : Set (Fin nx → ℝ) := univ.pi fun _ => J.interval k
  let μk (k : ℕ) (j : Fin nx) := (volume.restrict (J.interval k)).restrict (D j)
  have hrestrict (k : ℕ) : μ.restrict (φ k) = Measure.pi (μk k) := by
    rw [show φ k = univ.pi (fun _ : Fin nx => J.interval k) by rfl, Measure.restrict_pi_pi]
    congr 1
    funext j
    rw [Measure.restrict_comm (show MeasurableSet (J.interval k) from measurableSet_Icc),
      Measure.restrict_restrict_of_subset (J.interval_subset k)]
  have hcoord : ∀ᵐ xp ∂μ, ∀ j, xp j ∈ I :=
    Filter.eventually_all.mpr fun j =>
      Measure.tendsto_eval_ae_ae.eventually
        (ae_mono Measure.restrict_le_self (ae_restrict_mem J.measurableSet))
  have hcover : AECover μ atTop φ := by
    refine ⟨hcoord.mono (fun xp hxp => ?_), fun _ => MeasurableSet.univ_pi (fun _ =>
      measurableSet_Icc)⟩
    exact (Filter.eventually_all.mpr fun j => J.eventually_mem (hxp j)).mono
      (fun _ h _ _ => h _)
  have hfi (k : ℕ) : IntegrableOn q (φ k) μ := by
    rw [IntegrableOn, hrestrict k]
    exact integrable_diffusionBlockDensity_terminal (μk k) b p F phat mhat x y z
      (fun i _ => Integrable.restrict (hp i k)) (fun i _ => Integrable.restrict (hC i k))
  let Ak (k : ℕ) : Matrix (Fin nx ⊕ Fin ny) (Fin nx) ℝ :=
    Matrix.of (fun i j => ∫ u, diffusionTerminalColumns p mhat x y i j u ∂(μk k j))
  have hAk : Tendsto Ak atTop (𝓝 A) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hA i))
  let B := diffusionTerminalFixedColumns b F phat mhat x y z
  have hdet : Continuous (fun M : Matrix (Fin nx ⊕ Fin ny) (Fin nx) ℝ =>
      (Matrix.fromCols M B).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases j with
    | inl j => exact continuous_id.matrix_elem i j
    | inr j => exact continuous_const
  have ht : Tendsto (fun k => ∫ xp in φ k, q xp ∂μ) atTop
      (𝓝 ((Matrix.fromCols A B).det)) := by
    apply (hdet.continuousAt.tendsto.comp hAk).congr'
    exact Eventually.of_forall fun k => by
      change (Matrix.fromCols (Ak k) B).det = ∫ xp in φ k, q xp ∂μ
      rw [hrestrict k]
      exact (integral_diffusionBlockDensity_terminal (μk k) b p F phat mhat x y z
        (fun i _ => Integrable.restrict (hp i k)) (fun i _ => Integrable.restrict (hC i k))).symm
  have hi := hcover.integrable_of_integral_tendsto_of_nonneg_ae _ hfi hnonneg ht
  exact ⟨hi, hcover.integral_eq_of_tendsto _ hi ht⟩

end InterlacingDiffusions
