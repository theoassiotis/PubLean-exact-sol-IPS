module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelDerivativeBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelL2

/-! Positive-time operator derivative bounds for the actual one-wall semigroup. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)

local notation "S" => F.l2Operator hNull R D L hb hρ hnoise hc hk
local notation "T" => (fun r : ℝ => S (Real.toNNReal r))

/-- The actual second operator derivative factors at any fixed positive split. -/
theorem l2Operator_hasDerivAt_deriv {u t : ℝ} (hu : 0 < u) (hut : u < t) :
    HasDerivAt (deriv T) (deriv T u * deriv T (t-u)) t :=
  hasDerivAt_deriv_nnrealSemigroup S
    (F.l2Operator_add hNull R D L hb hρ hnoise hc hk)
    (fun ht => F.l2Operator_hasDerivAt hNull R D L hb hρ hnoise hc hk ht) hu hut

/-- The actual one-wall speed-L² derivative is norm continuous at positive times. -/
theorem l2Operator_deriv_continuousOn : ContinuousOn (deriv T) (Ioi 0) := by
  intro t ht
  exact (F.l2Operator_hasDerivAt_deriv hNull R D L hb hρ hnoise hc hk
    (half_pos ht) (half_lt_self ht)).continuousAt.continuousWithinAt

/-- The actual first derivative is bounded by the reciprocal elapsed time. -/
theorem l2Operator_deriv_norm_le_one_div {t : ℝ} (ht : 0 < t) :
    ‖deriv T t‖ ≤ 1/t :=
  positiveSemigroup_deriv_norm_le_one_div S
    (F.l2Operator_zero hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_add hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_nonneg hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_stronglyContinuous hNull R D L hb hρ hnoise hc hk)
    (F.l2Operator_opNorm_le hNull R D L hb hρ hnoise hc hk 1) ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
