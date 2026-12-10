module

public import InterlacingDiffusions.Kernel.ConfluentDoobComparisonEntrance

/-! Local comparisons with a prescribed tolerance at each sufficiently small time. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

/-- Uniform comparison on measurable subsets of a fixed neighborhood
transfers its short-time reference mass to the confluent Doob row. -/
theorem tendsto_confluentDoobDeterminant_event_mass_of_comparison_tolerance
    {n : ℕ} {I : Set ℝ} (μ : Measure (interiorStrictChamber I n)) [SigmaFinite μ]
    (p : ℝ≥0 → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (rate x : ℝ)
    (hh : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hp : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x)
    (hg : ∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t)))
    (hMarkov : ∀ t > 0, IsMarkovKernel (densityKernel μ
      (strictDoobDeterminantDensity (I := I) p h rate t)))
    (hSub : ∀ t > 0, confluentDoobDeterminantMeasure μ p h rate x t univ ≤ 1)
    (u : ℕ → interiorStrictChamber I n)
    (hu : Tendsto (fun j => (u j).val) atTop (coalescingStarts n x))
    {A : Set (interiorStrictChamber I n)} (hA : MeasurableSet A)
    (b : ℕ → ℝ≥0 → interiorStrictChamber I n → ℝ≥0∞)
    (g : ℝ≥0 → interiorStrictChamber I n → ℝ≥0∞)
    (hb : ∀ j t, Measurable (b j t))
    (hLimit : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ᵐ y ∂μ.restrict A,
      Tendsto (fun j => b j t y) atTop (𝓝 (g t y)) ∧ g t y ≠ ∞)
    (hComp : ∀ δ > 0, ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, ∀ᶠ j in atTop,
      ∀ S ⊆ A, MeasurableSet S → μ.withDensity (b j t) S ≤
        μ.withDensity (strictDoobDeterminantDensity (I := I) p h rate t (u j)) S + δ)
    (hRef : Tendsto (fun t => μ.withDensity (g t) A) (𝓝[Ioi 0] 0) (𝓝 1)) :
    Tendsto (fun t => confluentDoobDeterminantMeasure μ p h rate x t A) (𝓝[Ioi 0] 0) (𝓝 1) := by
  let F (j : ℕ) (t : ℝ≥0) := strictDoobDeterminantDensity (I := I) p h rate t (u j)
  let f := confluentDoobDeterminantDensity (I := I) p h rate x
  let ν := confluentDoobDeterminantMeasure μ p h rate x
  have hPos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hCompare (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, μ.withDensity (g t) A ≤ ν t A + δ := by
    filter_upwards [hPos,hLimit,hComp δ hδ] with t ht hgLim hComparison
    have hF (j : ℕ) : Measurable (F j t) := (hg t).of_uncurry_left
    have hFLim (y : interiorStrictChamber I n) : Tendsto (fun j => F j t y) atTop (𝓝 (f t y)) :=
      tendsto_strictDoobDeterminantDensity_confluent p h rate x hh hW ht (hp t ht) hu y
    have hfm : Measurable (f t) := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr hFLim)
    have hDef : ∀ᶠ j in atTop, (∫⁻ y in A, (b j t y - F j t y) ∂μ) ≤ δ := by
      filter_upwards [hComparison] with j hj
      apply density_deficit_le_of_local_comparison hA (hF j) (hb j t) ?_ hj
      let : IsMarkovKernel (densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)) := hMarkov t ht
      rw [show μ.withDensity (F j t) =
        densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t) (u j) from
        (densityKernel_apply μ (hg t) (u j)).symm]
      exact measure_ne_top _ _
    exact density_lower_mass_of_ae_limits_of_deficit hA (fun j => F j t) (fun j => b j t)
      hF (fun j => hb j t) hfm (hgLim.mono fun y hy => ⟨hFLim y,hy⟩) hDef
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,had,hd⟩ := exists_between ha
    have hpδ : 0 < d - a := tsub_pos_of_lt had
    filter_upwards [hCompare (d-a) hpδ, tendsto_const_nhds.eventually_lt hRef hd] with t hc ht
    by_contra! ht'
    have he : a + (d-a) = d := add_tsub_cancel_of_le had.le
    exact ht.not_ge (hc.trans ((add_le_add ht' le_rfl).trans_eq he))
  · intro a ha
    exact hPos.mono fun t ht => ((measure_mono (subset_univ A)).trans (hSub t ht)).trans_lt ha

end InterlacingDiffusions
