module

public import InterlacingDiffusions.Kernel.GaussianDysonLampertiDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestartMarginals
import Mathlib.MeasureTheory.Integral.Indicator

/-! Short-time concentration of the actual Gaussian entrance, transported
to a physical chart by the checked Lamperti Jacobian. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions

open Stochastic Stochastic.ScalarStartLaw Stochastic.ScalarStartLaw.BrownianGTCoalescence

/-- On any measurable neighborhood of the coincident configuration,
the Gaussian entrance places asymptotically all its mass. -/
theorem tendsto_translatedBrownianEntranceMeasure_map_apply (n : ℕ) (c : ℝ)
    {V : Set (Fin n → ℝ)} (hVm : MeasurableSet V) (hV : V ∈ 𝓝 (fun _ => c)) :
    Tendsto (fun t : ℝ≥0 => if ht : 0 < t then
      ((translatedBrownianEntranceMeasure n c ⟨t, ht⟩).map Subtype.val) V else 1)
      (𝓝[Ioi 0] 0) (𝓝 1) := by
  cases n with
  | zero =>
    have hEq : V = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y (fun _ => c)]
      exact mem_of_mem_nhds hV
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun t => by
      dsimp only
      split <;> simp_all
  | succ N =>
    let P := constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
    let X := coincidentRow N c N
    let A (t : ℝ≥0) := X t ⁻¹' V
    let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability _
    have hA (t : ℝ≥0) : MeasurableSet (A t) := hVm.preimage (measurable_coincidentRow N c N t)
    have hEv : ∀ p, ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, p ∈ A t ↔ p ∈ univ := by
      intro p
      have hl := ((continuous_coincidentRow N c N p).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
      rw [coincidentRow_zero] at hl
      filter_upwards [hl.eventually hV] with t ht
      exact iff_of_true ht (mem_univ p)
    have htend := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
      (𝓝[Ioi (0 : ℝ≥0)] 0) P hA hEv
    rw [measure_univ] at htend
    apply htend.congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[Ioi 0] 0)] with t ht
    have hpos : 0 < t := ht
    have hl := (coincidentRow_entranceLaw N c ⟨t, hpos⟩ N le_rfl).map_eq
    rw [coincidentTopEntrance, Measure.map_map measurable_subtype_coe
      (fullLineBrownianChamberEquiv (N+1)).symm.measurable] at hl
    have he : Subtype.val ∘ (fullLineBrownianChamberEquiv (N+1)).symm =
        (Subtype.val : StrictY (N+1) → Fin (N+1) → ℝ) := rfl
    rw [he] at hl
    rw [dite_eq_left hpos, ← hl, Measure.map_apply (measurable_coincidentRow N c N t) hVm]

/-- Any physical chamber event containing a whole product neighborhood of
the common start has asymptotically unit transported Gaussian mass. -/
theorem tendsto_gaussianEntranceLampertiDensity_event_mass
    {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {c x l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {S : Set (interiorStrictChamber I n)} (hS : MeasurableSet S)
    (hlx : l < x) (hxu : x < u) (hseg : Icc l u ⊆ I)
    (hBox : ∀ y : interiorStrictChamber I n, (∀ i, y.val i ∈ Ioo l u) → y ∈ S) :
    Tendsto (fun t : ℝ≥0 => ((interiorChamberReferenceMeasure volume I).withDensity
      (fun y => gaussianEntranceLampertiDensity a c x t y.val)) S)
      (𝓝[Ioi 0] 0) (𝓝 1) := by
  let φ := scalarLampertiPrimitive a c
  let V := scalarInteriorProduct (Ioo (φ l) (φ u)) n
  have hVopen : IsOpen V := isOpen_scalarInteriorProduct isOpen_Ioo n
  have hX : x ∈ I := hseg ⟨hlx.le, hxu.le⟩
  have hl : l ∈ I := hseg ⟨le_rfl, hlx.le.trans hxu.le⟩
  have hu : u ∈ I := hseg ⟨hlx.le.trans hxu.le, le_rfl⟩
  have hV : V ∈ 𝓝 (fun _ => φ x) := hVopen.mem_nhds fun _ =>
    ⟨R.strictMonoOn_lampertiPrimitive hc hl hX hlx, R.strictMonoOn_lampertiPrimitive hc hX hu hxu⟩
  have hIncl : (Subtype.val : StrictY n → Fin n → ℝ) ⁻¹' V ⊆ lampertiChamber R hc '' S := by
    intro z hz
    have he : z.val ∈ interiorStrictChamber (Ioo (φ l) (φ u)) n := ⟨z.property, hz⟩
    rw [← lampertiCoordinates_image_chart R hc (hlx.le.trans hxu.le) hseg] at he
    obtain ⟨y, hy, hyz⟩ := he
    let y' : interiorStrictChamber I n := ⟨y, hy.1, fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩
    exact ⟨y', hBox y' hy.2, Subtype.ext hyz⟩
  have hPos : ∀ᶠ t : ℝ≥0 in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_translatedBrownianEntranceMeasure_map_apply n (φ x) hVopen.measurableSet hV)
    tendsto_const_nhds
  · filter_upwards [hPos] with t ht
    rw [dite_eq_left ht, gaussianEntranceLampertiDensity_apply R hc x ⟨t, ht⟩ hS,
      Measure.map_apply measurable_subtype_coe hVopen.measurableSet]
    exact measure_mono hIncl
  · filter_upwards [hPos] with t ht
    rw [gaussianEntranceLampertiDensity_apply R hc x ⟨t, ht⟩ hS, ← measure_univ (μ := translatedBrownianEntranceMeasure n (φ x) ⟨t, ht⟩)]
    exact measure_mono (subset_univ _)

end InterlacingDiffusions
