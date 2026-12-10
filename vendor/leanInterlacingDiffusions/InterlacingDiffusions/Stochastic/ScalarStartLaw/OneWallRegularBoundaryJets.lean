module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryTime

/-! Actual A/B regular-wall backward families. The genuine time-jet
producers discharge the internal witnesses of the closure adapter. This is
the scalar regular-reflecting backward regularity used in Proposition 5.6
and equation (62) of arXiv:1607.07182v3; the determinant/stopping assembly is
a separate downstream theorem. -/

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
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))


include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- The actual A family, including its regular reflecting start, has jointly
continuous backward jets on every reflected local chart. -/
theorem exists_averagedDensity_joint_regular_backward_jets
    (u v : I) (huv : u.val < v.val)
    (n : ℕ) :
    ∃ J : C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun y : I => fun t x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
        t.toNNReal u v (oneWallRegularArgument isLower wall x) y.val),
      (∀ y t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + b x * (J.jets y).space t x 1) ∧
      (∀ y t, 0 < t → (J.jets y).space t wall 1 = 0) := by
  obtain ⟨dt,hdt,hTime⟩ := F.exists_averagedDensity_joint_timeDerivative_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
  exact F.exists_averagedDensity_joint_regular_backward_jets_of_timeJet
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd u v huv dt hdt hTime n

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- The actual B cumulative family has the same genuine regular-wall
backward jets, physical generator and zero Neumann wall jet. -/
theorem exists_absorbedRealCDF_joint_regular_backward_jets
    (u v : I) (huv : u.val < v.val)
    (n : ℕ) :
    ∃ J : C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval isLower wall (W.cutoff n))
      (fun y : I => fun t x => F.absorbedRealCDF t.toNNReal
        (oneWallRegularArgument isLower wall x) y.val),
      (∀ y t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
        (J.jets y).time t x = a x * (J.jets y).hessian t x 1 1 + b x * (J.jets y).space t x 1) ∧
      (∀ y t, 0 < t → (J.jets y).space t wall 1 = 0) := by
  obtain ⟨dt,hdt,hTime⟩ := F.exists_absorbedRealCDF_joint_timeDerivative_insertWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
  exact F.exists_absorbedRealCDF_joint_regular_backward_jets_of_timeJet
    G R D hNull hc hk L hb hρ hNoise q₀ hEnd dt hdt hTime n

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
