module

public import InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-! A continuous position path can be joined together with continuous
increments whose reference value was reset to zero at each restart. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

section Topological

variable {E G : Type*} [TopologicalSpace E] [TopologicalSpace G]
  [AddCommGroup G] [ContinuousSub G]

/-- Keep position values and subtract one observation of the increment
coordinate from that coordinate everywhere in the elapsed path. -/
def recenter (d : ℝ≥0) (p : C(ℝ≥0,E × G)) : C(ℝ≥0,E × G) :=
  ⟨fun t => ((p t).1,(p t).2-(p d).2),
    p.continuous.fst.prodMk (p.continuous.snd.sub continuous_const)⟩

@[simp] theorem recenter_apply (d : ℝ≥0) (p : C(ℝ≥0,E × G)) (t : ℝ≥0) :
    recenter d p t = ((p t).1,(p t).2-(p d).2) := rfl

@[simp] theorem recenter_recenter (d e : ℝ≥0) (p : C(ℝ≥0,E × G)) :
    recenter d (recenter e p) = recenter d p := by
  ext t <;> simp [sub_sub_sub_cancel_right]

/-- Shift from the earlier start to the later one, taking increments
from the value at the later start and retaining the literal positions. -/
def shiftCentered (d : ℝ≥0) (p : C(ℝ≥0,E × G)) : C(ℝ≥0,E × G) :=
  recenter 0 (shift d p)

/-- Extract the elapsed positions and increments of a joint positive-time
path. The additive coordinate of the extracted path begins at zero. -/
def restrictCentered (a : PositiveTime) (p : C(PositiveTime,E × G)) : C(ℝ≥0,E × G) :=
  recenter 0 (restrict a p)

private theorem shift_recenter (d e : ℝ≥0) (p : C(ℝ≥0,E × G)) :
    shift d (recenter (d+e) p) = recenter e (shiftCentered d p) := by
  ext t <;> simp [shiftCentered]

end Topological

section Measurable

variable {E G : Type*} [MetricSpace E] [MetricSpace G] [SecondCountableTopology E]
  [SecondCountableTopology G] [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  [AddCommGroup G] [ContinuousSub G]

@[fun_prop] theorem measurable_recenter (d : ℝ≥0) : Measurable (recenter (E := E) (G := G) d) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).fst.prodMk
    ((ContinuousMap.measurable_eval t).snd.sub (ContinuousMap.measurable_eval d).snd)

@[fun_prop] theorem measurable_shiftCentered (d : ℝ≥0) :
    Measurable (shiftCentered (E := E) (G := G) d) :=
  (measurable_recenter 0).comp (measurable_shift d)

@[fun_prop] theorem measurable_restrictCentered (a : PositiveTime) :
    Measurable (restrictCentered (E := E) (G := G) a) :=
  (measurable_recenter 0).comp (measurable_restrict a)

variable [Nonempty E] [CompleteSpace E] [CompleteSpace G]

set_option maxHeartbeats 1000000 in
/-- Compatible positive-time restart laws, with reset increments, have a
joint continuous positive-time law. The additive coordinate is anchored
at the first restart time. Its new zero-time limit, when needed, is a
separate property of the law. -/
theorem exists_measure_of_consistent_centered_tails
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (hPos : ∀ n, 0 < a n) (μ : ℕ → Measure C(ℝ≥0,E × G))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ m n : ℕ, m ≤ n → (μ n).map (shiftCentered (a m-a n)) = μ m) :
    ∃ ν : Measure C(PositiveTime,E × G), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, (p ⟨a 0,hPos 0⟩).2 = 0) ∧
      ∀ n, ν.map (restrictCentered ⟨a n,hPos n⟩) = μ n := by
  let b (n : ℕ) := a 0-a n
  let μ' (n : ℕ) := (μ n).map (recenter (b n))
  let (n : ℕ) : IsProbabilityMeasure (μ' n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_recenter _).aemeasurable).2 inferInstance
  have hμ' (m n : ℕ) (hmn : m ≤ n) : (μ' n).map (shift (a m-a n)) = μ' m := by
    have hb : a m-a n+b m = b n := by
      dsimp only [b]
      rw [add_comm,tsub_add_tsub_cancel (hAnti (Nat.zero_le m)) (hAnti hmn)]
    have he : shift (a m-a n) ∘ recenter (E := E) (G := G) (b n) =
        recenter (b m) ∘ shiftCentered (a m-a n) := by
      funext p
      exact hb ▸ shift_recenter (a m-a n) (b m) p
    change ((μ n).map (recenter (b n))).map _ = (μ m).map (recenter (b m))
    rw [Measure.map_map (measurable_shift _) (measurable_recenter _),he,
      ← Measure.map_map (measurable_recenter _) (measurable_shiftCentered _),hμ m n hmn]
  obtain ⟨ν,hν,hLaw⟩ := exists_measure_of_consistent_tails a hAnti hLim hPos μ' hμ'
  refine ⟨ν,hν,?_,?_⟩
  · let D := {f : C(ℝ≥0,E × G) | (f 0).2 = 0}
    have hD : MeasurableSet D := measurableSet_eq_fun (ContinuousMap.measurable_eval 0).snd measurable_const
    have he : ∀ᵐ q ∂(μ' 0), q ∈ D :=
      (ae_map_iff (measurable_recenter _).aemeasurable hD).mpr
        (Eventually.of_forall fun q => by simp [b])
    rw [← hLaw] at he
    have he' := (ae_map_iff (measurable_restrict _).aemeasurable hD).mp he
    simpa [D] using he'
  · intro n
    have he : recenter (E := E) (G := G) 0 ∘ recenter (b n) = shiftCentered 0 := by
      funext q
      simp [shiftCentered]
    change ν.map (recenter 0 ∘ restrict ⟨a n,hPos n⟩) = _
    rw [← Measure.map_map (measurable_recenter _) (measurable_restrict _),hLaw,
      show μ' n = (μ n).map (recenter (b n)) from rfl,
      Measure.map_map (measurable_recenter _) (measurable_recenter _),he]
    simpa only [tsub_self] using hμ n n le_rfl

end Measurable

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
