module

public import InterlacingDiffusions.Analysis.TwoRegularNeumannGraphPrimitives

/-! Joint continuity of the two-wall spatial jet for continuous families
of actual generator readouts, including starts on either physical wall. -/

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Interval Topology

namespace InterlacingDiffusions.Analysis

variable {P : Type*} [TopologicalSpace P] {l r : ℝ}

private theorem continuous_parametric_interval_primitive (hlr : l ≤ r)
    {f : P → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (fun q : P × Icc l r => ∫ z in l..q.2.val, f q.1 z) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let A (q : P × Icc l r) : ℝ := ∫ z in l..q.2.val, f q.1 z
  let B (q : P × Icc l r) : ℝ := ∫ z in l..q.2.val, f q₀.1 z
  have hSlice (p : P) : Continuous (f p) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B :=
    (intervalIntegral.differentiable_integral_of_continuous (a := l)
      (hSlice q₀.1)).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hDiff : Tendsto (fun q => A q - B q) (𝓝 q₀) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (r-l+1)
    have hDen : 0 < r-l+1 := by linarith
    have hδ : 0 < δ := div_pos hε hDen
    have hUniform : ∀ᶠ p in 𝓝 q₀.1, ∀ z ∈ Icc l r, ‖f p z - f q₀.1 z‖ < δ := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro z _
      have hc := (hf.sub ((hSlice q₀.1).comp continuous_snd)).norm
      exact hc.continuousAt (x := (q₀.1,z)) (Iio_mem_nhds (by simpa using hδ))
    filter_upwards [continuousAt_fst hUniform] with q hq
    let x := q.2.val
    have hx : x ∈ Icc l r := q.2.property
    have hSub : Ι l x ⊆ Icc l r :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl,hlr⟩ hx)
    have hLe := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := l) (b := x) (fun y hy => (hq y (hSub hy)).le)
    have hAbs : |x-l| ≤ r-l := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
    have hδprod : δ * (r-l+1) = ε := div_mul_cancel₀ _ hDen.ne'
    rw [dist_zero_right]
    change ‖(∫ z in l..x, f q.1 z) - ∫ z in l..x, f q₀.1 z‖ < ε
    rw [← intervalIntegral.integral_sub ((hSlice q.1).intervalIntegrable l x)
      ((hSlice q₀.1).intervalIntegrable l x)]
    refine hLe.trans_lt ?_
    rw [← hδprod]
    exact mul_lt_mul_of_pos_left (hAbs.trans_lt (lt_add_one _)) hδ
  have hB' : Tendsto B (𝓝 q₀) (𝓝 (A q₀)) := hB.continuousAt
  change Tendsto A (𝓝 q₀) (𝓝 (A q₀))
  simpa only [sub_add_cancel,zero_add] using hDiff.add hB'

/-- The first Neumann jet is jointly continuous in the generator
parameter and the closed physical starting point. -/
theorem continuous_twoRegularSpatialJet_family
    {a b : ℝ → ℝ} (E : ScalarTwoRegularExtension a b l r) (hlr : l ≤ r)
    {w : P → ℝ → ℝ} (hw : Continuous (fun q : P × Icc l r => w q.1 q.2.val)) :
    Continuous (fun q : P × Icc l r => twoRegularSpatialJet E (w q.1) q.2.val) := by
  let c := (l+r)/2
  let s := scalarScaleDensity E.diffusion E.drift c 1
  let m := scalarSpeedDensity E.diffusion E.drift c 1
  let w₀ (p : P) (x : ℝ) := w p (projIcc l r hlr x)
  let f (p : P) (x : ℝ) := m x * w₀ p x
  have hs : Continuous s := continuousOn_univ.mp
    (E.regular.scaleDensity_continuousOn (mem_univ c) 1)
  have hm : Continuous m := continuousOn_univ.mp
    (E.regular.speedDensity_continuousOn (mem_univ c) (show (0 : ℝ) < 1 by norm_num))
  have hProj : Continuous (projIcc l r hlr) := continuous_projIcc
  have hPair : Continuous (fun q : P × ℝ => (q.1, projIcc l r hlr q.2)) :=
    continuous_fst.prodMk (hProj.comp continuous_snd)
  have hW : Continuous (uncurry w₀) := hw.comp hPair
  have hF : Continuous (uncurry f) := (hm.comp continuous_snd).mul hW
  refine ((hs.comp (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_parametric_interval_primitive hlr hF)).congr ?_
  intro q
  change s q.2.val * (∫ z in l..q.2.val, m z * w₀ q.1 z) =
    twoRegularSpatialJet E (w q.1) q.2.val
  rw [twoRegularSpatialJet, scalarSpeedIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' : y ∈ Icc l r := uIcc_subset_Icc ⟨le_rfl,hlr⟩ q.2.property hy
  change m y * w q.1 (projIcc l r hlr y).val = m y * w q.1 y
  rw [projIcc_of_mem _ hy']

end InterlacingDiffusions.Analysis
