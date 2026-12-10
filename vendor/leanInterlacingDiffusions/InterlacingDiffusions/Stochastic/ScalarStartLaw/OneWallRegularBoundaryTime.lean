module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelEvaluation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFBoundaryTime

/-! Actual positive-time A and B time derivatives through a single
regular reflecting primal endpoint. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "State" => insert wall I

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The actual positive-time A row differentiates in time at the
reflecting start and has a joint time jet through that wall. -/
theorem exists_averagedDensity_joint_timeDerivative_insertWall :
    ∃ dt : ℝ → ℝ → I → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
        (Ioi 0 ×ˢ (State ×ˢ univ)) ∧
      ∀ t > 0, ∀ x ∈ State, ∀ y : I,
        HasDerivAt (fun s => p s.toNNReal u v x y.val) (dt t x y) t := by
  obtain ⟨q,hq,hCont⟩ := F.exists_realTimeKernel_rieszRows G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  exact F.exists_averagedDensity_joint_timeDerivative_insertWall_of_riesz
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd q hq hCont

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The actual full positive-time B cumulative differentiates in time at
the reflecting start and has a joint time jet through that wall. -/
theorem exists_absorbedRealCDF_joint_timeDerivative_insertWall :
    ∃ dt : ℝ → ℝ → I → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × I => dt w.1 w.2.1 w.2.2)
        (Ioi 0 ×ˢ (State ×ˢ univ)) ∧
      ∀ t > 0, ∀ x ∈ State, ∀ y : I,
        HasDerivAt (fun s : ℝ => F.absorbedRealCDF s.toNNReal x y.val) (dt t x y) t := by
  obtain ⟨q,hq,hCont⟩ := F.exists_realTimeKernel_rieszRows G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd
  exact F.exists_absorbedRealCDF_joint_timeDerivative_insertWall_of_riesz
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd q hq hCont

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
