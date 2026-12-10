module

public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The regular reflecting wall is instantaneous under the continuous
canonical coupling. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {n : ℕ} {I : Set ℝ} {wall : ℝ}
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "XA" => Fin (n+2) → ℝ
local notation "Xi" => interiorStrictChamber I (n+2)

/-- A deterministic-time upper interior law makes a regular wall
instantaneous on the continuous physical paths. The wall may still be
visited at random times. -/
theorem ae_regularCanonical_upperWall_zeroOccupation
    (ν : Measure C(ℝ≥0,V)) [IsFiniteMeasure ν] (hWallOutside : wall ∉ I)
    (hInterior : ∀ t : ℝ≥0, ∀ᵐ f ∂ν, (f t).1.1 ∈ (Xi : Set XA)) :
    ∀ᵐ f ∂ν, ∀ i : Fin (n+2),
      volume {t : ℝ | 0 ≤ t ∧ (f t.toNNReal).1.1 i = wall} = 0 := by
  refine ae_all_iff.mpr fun i => ?_
  let read (q : ℝ × C(ℝ≥0,V)) : ℝ := (q.2 q.1.toNNReal).1.1 i
  have he : Continuous (fun q : ℝ × C(ℝ≥0,V) => q.2 q.1.toNNReal) :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  have hc : Continuous read :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp he))
  have hm : MeasurableSet {q : ℝ × C(ℝ≥0,V) | read q ≠ wall} :=
    (isClosed_singleton.preimage hc).isOpen_compl.measurableSet
  have hAE : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ f ∂ν, read (t,f) ≠ wall :=
    Eventually.of_forall fun t => (hInterior t.toNNReal).mono fun f hAt heq =>
      hWallOutside (heq ▸ hAt.2 i)
  filter_upwards [(Measure.ae_ae_comm hm).mp hAE] with f hNo
  have hz : volume {t : ℝ | ¬ read (t,f) ≠ wall} = 0 := ae_iff.mp hNo
  apply measure_mono_null _ hz
  intro t ht hNot
  exact hNot ht.2

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
