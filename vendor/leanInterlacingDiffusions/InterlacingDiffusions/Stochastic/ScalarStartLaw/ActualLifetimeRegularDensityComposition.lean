module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeRieszChapmanKolmogorov
import Mathlib.Tactic

/-! Pointwise Chapman–Kolmogorov for the selected actual Lebesgue density. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

theorem actualLifetimeRegularDensity_chapman_kolmogorov {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t) (x y : I) :
    let p := actualLifetimeRegularDensity F R hNull hc hk
    Integrable (fun z => p s x.val z * p t z y.val) volume ∧
      p (s+t) x.val y.val = ∫ z, p s x.val z * p t z y.val :=
  lifetimeHalfTimeLebesgueDensity_chapman_kolmogorov F R hNull hc hk _
    (fun h => actualLifetimeRieszRow_indicator F R hNull hc hk h) hs ht x y

end InterlacingDiffusions.Stochastic.ScalarStartLaw
