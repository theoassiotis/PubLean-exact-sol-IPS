module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedChangeMeasure

/-! Measurable real-line representatives of the physical interval coefficients. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A measurable real-line representative of a coefficient given on the
physical open interval. The value away from the interval is used only
to define observations on the exceptional sample set. -/
noncomputable def interiorCoefficient (I : Set ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  open Classical in I.piecewise f 0

theorem measurable_interiorCoefficient {I : Set ℝ} {f : ℝ → ℝ}
    (hI : MeasurableSet I) (hf : ContinuousOn f I) : Measurable (interiorCoefficient I f) := by
  classical
  exact hf.measurable_piecewise continuous_zero.continuousOn hI

theorem interiorCoefficient_eq_of_mem {I : Set ℝ} (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ I) :
    interiorCoefficient I f r = f r := by
  classical
  exact piecewise_eq_of_mem _ _ _ hr

theorem continuousOn_interiorCoefficient {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f I) : ContinuousOn (interiorCoefficient I f) I :=
  hf.congr fun _ h => interiorCoefficient_eq_of_mem f h

end InterlacingDiffusions.Stochastic
