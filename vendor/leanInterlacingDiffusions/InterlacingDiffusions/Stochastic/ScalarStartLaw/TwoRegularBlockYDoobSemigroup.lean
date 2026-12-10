module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalSemigroup

/-! The actual unequal two-wall Y-Doob transitions form a Markov semigroup. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

set_option quotPrecheck false
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "Khat" => actualFellerKMKernel (n := n+1) G Rd hNull hc hkhat
local notation "Qh" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull Lb hb R G hc

include Dₗ Dᵤ in
/-- The actual Y-only transform of the unequal two-wall determinant is a
Markov semigroup under the positive finite lower eigenfunction hypothesis. -/
theorem actualTwoRegularUnequalYDoobKernel_semigroup (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let T (t : ℝ≥0) := Qh t (fellerDoobEigenvalue rate t) h
    T 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (T t)) ∧ ∀ s t, T (s+t) = T t ∘ₖ T s :=
  F.actualTwoRegularUnequalYDoobKernel_semigroup_of_add hlu hNull Lb hb R G hc rate h hh hhPosFin hEigen
    (TwoRegularJointStage.actualTwoRegularUnequalSemigroupKernel_add F hlu hNull Lb hb R Dₗ Dᵤ G hc)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
