module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalLivePath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MarkovLawTransport
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFixedStart

/-! The joint continuous position law of the actual two-wall unequal
SDER under its lower Doob transform, at every deterministic live start. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw ContinuousPathHorizon
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet dualInteriorRegular)

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E) (hlu : l < u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "Idx" => (Fin (n+2) ⊕ Fin (n+1))
local notation "Pair" => ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Y" => interiorStrictChamber (Ioo l u) (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull₀ hc
  (one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos))

include Dₗ Dᵤ in
/-- Starting from any live pair, the actual lower Doob tilt of the
unequal two-wall SDER gives a continuous position law with simultaneous
physical geometry and exactly the tilted block transition. -/
theorem exists_actualTwoRegularUnequalDoobPositionLaw
    (z₀ z : Live) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    letI (d : ℝ≥0) : IsFiniteKernel (Q d) :=
      F₀.actualTwoRegularUnequalSemigroupKernel_isFinite hlu hNull₀ Lb hb R G hc d
    ∃ ν : Measure C(ℝ≥0,Pair),
      ∃ hν : IsProbabilityMeasure ν,
        letI := hν
        let Obs (t : ℝ≥0) (f : C(ℝ≥0,Pair)) := observationIn z₀ id (f t)
        (∀ᵐ f ∂ν, ∀ t : ℝ≥0, f t ∈ Live) ∧
        ∃ M : MarkovTransitionFamily Live,
          (∀ s t, M.kernel s t = hTransform (Q (t-s)) (η (t-s)) (h ∘ liveYProjection)) ∧
          HasMarkovFiniteDimensionalLaws ν Obs (Measure.dirac z) M := by
  let P := constructedBrownianDriverMeasure Idx
  let _ : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Idx
  let Ω := ConstructedBrownianDriverSpace Idx
  let ℱ := constructedBrownianDriverFiltration Idx
  let B := constructedBrownianDriver Idx
  let hbasis := constructedBrownianDrivers_contract Idx
  have hNull (N : Set Ω) (hN : P N = 0) : MeasurableSet[ℱ 0] N := hbasis.2.2.2.2.2 N hN
  let x := z.val.1
  let y := z.val.2
  have hS : IsLocallyClosed (Live : Set Pair) :=
    isLocallyClosed_twoRegularUnequalBlockLiveSet l u (n+1)
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨ER,FR,⟨C⟩⟩ := exists_source_stageConstruction
    (YB := fun j => B (.inr j)) (hYB := fun j => hbasis.1 (.inr j))
    (hYBa := fun j => hbasis.2.1 (.inr j)) (hindY := fun j => hbasis.2.2.1 (.inr j))
    (XB := fun i => B (.inl i)) (hXB := fun i => hbasis.1 (.inl i))
    (hXBa := fun i => hbasis.2.1 (.inl i)) (hindX := fun i => hbasis.2.2.1 (.inl i))
    w x R hlu Dₗ Dᵤ hNull Lb hb z.property.2.1 z.property.2.2.2 z.property.2.2.1 hL hU
  let Z (t : ℝ≥0) (ω : Ω) : Pair :=
    (path FR w C.delta x C.prefixes t ω,DualInterlacingClock.path FR t ω)
  let τ := DualInterlacingClock.lifetime FR C.delta
  have hτ : IsStoppingTime ℱ τ := DualInterlacingClock.lifetime_isStoppingTime FR C.delta
  have hZ : StronglyAdapted ℱ Z := fun t =>
    (path_adapted FR w C.delta x C.prefixes t).prodMk (DualInterlacingClock.path_adapted FR t)
  have hLive := unequalTwoRegular_observation_live FR C
  have hCont := unequalTwoRegular_observation_continuous FR C
  have hStart (ω : Ω) : Z 0 ω = z.val := by
    have he := state_initial FR w C.delta x C.prefixes ω
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun j => congrFun he (.inr j))
  have hLife : ∀ᵐ ω ∂P, 0 < τ ω :=
    ae_of_all _ fun ω => DualInterlacingClock.lifetime_pos FR C.delta (C.delta_pos 0) (C.gap 0) ω
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  have hPaths := constructedBrownianDrivers_iIndepFun_paths Idx
  have hInd (i : Fin (n+2)) (j : Fin (n+1)) : IndepFun
      (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P :=
    hPaths.indepFun (show (Sum.inl i : Idx) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hStop (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const hτ.measurable'
  have hStep (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) := by
    rw [OneWallRegularTwoLevelStage.killedCarrierMeasure_fallback_eq (P.restrict A) z₀ z Z τ t (hStop t)
        (ae_restrict_of_ae (hLive.mono fun _ hw => hw t)),
      OneWallRegularTwoLevelStage.killedCarrierMeasure_fallback_eq (P.restrict A) z₀ z Z τ s (hStop s)
        (ae_restrict_of_ae (hLive.mono fun _ hw => hw s)),
      F₀.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc (t-s) (tsub_pos_of_lt hst)]
    exact unequalTwoRegular_killedLaw_eq_bind F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc FR x C hNull
      (by simpa only [hSum] using hbasis.2.2.2.1) (by simpa only [hSum] using hbasis.2.2.2.2.1)
      hInd z.property.1 z.property.2.2.1 z.property.2.1 hst A hA
  let hP := h ∘ (liveYProjection : Live → Y)
  have hPm : Measurable hP := hh.comp measurable_liveYProjection
  have hPf (z : Live) : 0 < hP z ∧ hP z < ∞ := hPosFin _
  let _ (d : ℝ≥0) : IsFiniteKernel (Q d) :=
    F₀.actualTwoRegularUnequalSemigroupKernel_isFinite hlu hNull₀ Lb hb R G hc d
  have hEigenPair (d : ℝ≥0) (v : Live) : ∫⁻ v', hP v' ∂Q d v = η d * hP v :=
    eigen_comp_projection measurable_liveYProjection (Q d) (Kdual d)
      (F₀.actualTwoRegularUnequalSemigroupKernel_project_y hlu hNull₀ Lb hb R G hc d) hh (hEigen d) v
  obtain ⟨ν,H,hν,_,_,_,hPhysical,hInitial,M,hJ,hM,hNatural⟩ :=
    exists_continuousPositionLaw_of_killedDoob hS z₀ P ℱ Z τ hτ (fun N _ => hNull N)
      hZ hCont hLive hLife Q
      (F₀.actualTwoRegularUnequalSemigroupKernel_zero hlu hNull₀ Lb hb R G hc)
      (actualTwoRegularUnequalSemigroupKernel_add F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc)
      hP hPm hPf η hη₀ hη hηAdd hEigenPair hStep
  let _ : IsProbabilityMeasure ν := hν
  have hInitEq : liveCarrierPath z₀ Z 0 = fun _ => z := by
    funext ω
    exact Subtype.ext ((liveCarrierPath_coe_of_mem z₀ Z 0 ω (by simp [hStart])).trans
      (by simpa only [Real.toNNReal_zero] using hStart ω))
  rw [hInitEq,Measure.map_const,measure_univ,one_smul] at hInitial
  have hFDD := markovFDD_of_natural_markov ν _ hJ M hNatural
  rw [hInitial] at hFDD
  exact ⟨ν,hν,hPhysical.mono (fun f hf t => hf t ▸ (observationIn z₀ id (f t)).property),M,hM,hFDD⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
