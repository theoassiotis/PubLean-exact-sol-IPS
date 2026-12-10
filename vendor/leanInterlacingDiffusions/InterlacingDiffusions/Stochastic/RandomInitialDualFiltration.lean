module

public import InterlacingDiffusions.Stochastic.LocalItoChangeMeasure
public import InterlacingDiffusions.Stochastic.RandomInitialDualLifetime

/-! Enlarging the filtration preserves a constructed random-initial scalar
solution when the same driver is Brownian in the enlarged filtration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B} {hBg : StronglyAdapted 𝒢 B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {hindG : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (𝒢 s) P}
  {σ b : ℝ → ℝ} {cutoff : Ω → ℝ≥0}

/-- Use the original continuous path and its original integrands in the larger
filtration. The canonical stochastic integrals agree simultaneously in time. -/
def UnreflectedPrefixEquation.enlargeFiltration
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) (hFG : ℱ ≤ 𝒢) :
    UnreflectedPrefixEquation P B hB 𝒢 hBg hindG σ b cutoff where
  path := S.path
  noise := S.noise
  drift := S.drift
  adapted := fun t => (S.adapted t).mono (hFG t)
  continuous_path := S.continuous_path
  noise_adapted := fun t => (S.noise_adapted t).mono (hFG t)
  noise_continuous := S.noise_continuous
  drift_adapted := fun t => (S.drift_adapted t).mono (hFG t)
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    have heq := continuousLocalIto_absolutelyContinuous_agreement_of_filtrations
      hB hB ℱ 𝒢 hBa hBg hind hindG (Measure.AbsolutelyContinuous.rfl)
      S.noise S.noise_adapted (fun t => (S.noise_adapted t).mono (hFG t)) S.noise_continuous
    filter_upwards [heq, S.integral_equation] with ω he hj t ht
    exact (hj t ht).trans (he t)

def RandomInitialInteriorPrefix.enlargeFiltration {l u : ℝ} {ξ : Ω → ℝ} {T : ℝ≥0}
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind σ b l u ξ T) (hFG : ℱ ≤ 𝒢) :
    RandomInitialInteriorPrefix P B hB 𝒢 hBg hindG σ b l u ξ T where
  path := S.path
  equation := S.equation.enlargeFiltration hFG
  equation_path := S.equation_path
  continuous_path := S.continuous_path
  initial := S.initial

/-- Every chart and every chart exit is unchanged by the enlargement. -/
def RandomInitialInteriorFamily.enlargeFiltration {a : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion I x} {ξ : Ω → ℝ}
    (F : RandomInitialInteriorFamily P B hB ℱ hBa hind a b E ξ) (hFG : ℱ ≤ 𝒢) :
    RandomInitialInteriorFamily P B hB 𝒢 hBg hindG a b E ξ where
  initial_inside := F.initial_inside
  prefix_data := fun j => (F.prefix_data j).enlargeFiltration hFG
  consistent := F.consistent

end InterlacingDiffusions.Stochastic
