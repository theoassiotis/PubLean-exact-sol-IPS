module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomPositiveDelay
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomHealthy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalTransitionFromTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalKernelProjection

/-! The genuine randomly launched two-wall SDER has the block transitions. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E₀ : ScalarTwoRegularExtension a b l u}
  (L : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E₀) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E₀.diffusion E₀.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {cy : ℝ} {y : Ω → Fin (n+1) → ℝ} {E : ScalarInteriorExhaustion (Ioo l u) cy}
  (F : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (x : Fin (n+2) → ℝ)
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F (InterlacingWallIndices.unequal (n+1)) x)
  (hy : ∀ ω, StrictMono (y ω))

local notation "Idx" => Fin (n+2) ⊕ Fin (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "r" => unequalFlowRankEquiv (n+1)
local notation "I" => Ioo l u
local notation "τ" => RandomInitialDualClock.lifetime F
local notation "Z" => StageConstruction.observation F w x A
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)

variable
    (hInd : ∀ (i : Fin (n+2)) (k : Fin (n+1)),
      IndepFun (fun ω t => XB i t ω) (fun ω t => YB k t ω) P)
    (hcross : ∀ i k : Fin (n+2) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω) P)
    (hjoint : ∀ i k : Fin (n+2) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω - (Sum.elim XB YB i) s ω,
         (Sum.elim XB YB k) t ω - (Sum.elim XB YB k) s ω)) inferInstance) (ℱ s) P)

include hy hInd hcross hjoint

/-- On the original random-start basis the two-wall determinant gives
the killed transition after restriction to each earlier filtration event. -/
theorem unequal_killedLaw_eq_bind
    (z₀ : Live) {s t : ℝ≥0} (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ s).bind
        (L.actualTwoRegularUnequalSemigroupKernel hlu hNull₀ Lb hb R G hc (t-s)) := by
  have hτ (v : ℝ≥0) : MeasurableSet {ω | (v : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const (RandomInitialDualClock.lifetime_isStoppingTime F).measurable'
  have hZ (v : ℝ≥0) : Measurable (Z v) :=
    ((A.observation_adapted F w x v).mono (ℱ.le v)).measurable
  have hLiveAt (v : ℝ≥0) : ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω → Z v ω ∈ Live := by
    filter_upwards [A.live_geometry F w x hy] with ω h vLive
    obtain ⟨hX,hY,hMono,hL,hU⟩ := h v vLive
    exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence _ _ hL hU,hMono,hX,hY⟩
  have hStrict (v : ℝ≥0) (hv : 0 < v) : ∀ᵐ ω ∂P, (v : WithTop ℝ≥0) < τ ω →
      Sum.elim (Z v ω).1 (Z v ω).2 ∘ r ∈ interiorStrictChamber I (2*(n+1)+1) :=
    A.fixedTime_live_rank_interior F w x E₀ hlu hy hInd r
      (fun v z _ hL hU => InterlacingWallIndices.strictMono_unequal_rank_of_incidence v z hL hU) hv
  rw [L.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc (t-s) (tsub_pos_of_lt hst)]
  apply L.actualTwoRegularUnequal_killedLaw_eq_bind_of_positiveDelay hlu hNull₀ Lb hb R G hc
    ℱ Z τ z₀ hτ hZ hLiveAt hStrict _ hst A₀ hA₀
  intro f hf θ u v huv hvθ A₁ hA₁
  exact actualRankedBlockKilled_setIntegral_increment_zero L hlu hNull₀ Lb hb R G hc
    F w x A hy hcross hjoint r f.hasCompactSupport hf f f.continuous θ u v huv hvθ A₁ hA₁

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
