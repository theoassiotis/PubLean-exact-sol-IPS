module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Chapman–Kolmogorov for the literal unequal block with both regular
reflecting primal endpoints. Every live row is read on the genuine SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open ScalarStartLaw
open ScalarTwoRegularSiegmundFamily (twoRegularUnequalBlockLiveSet)

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F₀ : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E)
  (hlu : l < u)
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
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => F₀.actualTwoRegularUnequalBlockKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "S" => F₀.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc

variable (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

include Dₗ Dᵤ hB hBa hind in
/-- Positive-time Chapman–Kolmogorov on the live carrier with both
physical reflecting wall starts and moving contact starts. -/
theorem actualTwoRegularUnequalBlockKernel_add_pos
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    Q ⟨s+t,add_pos hs ht⟩ = Q ⟨t,ht⟩ ∘ₖ Q ⟨s,hs⟩ := by
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  ext1 z
  let x := z.val.1
  let y := z.val.2
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨ER,FR,⟨A⟩⟩ := exists_source_stageConstruction
    (YB := fun j => B (.inr j)) (hYB := fun j => hB (.inr j))
    (hYBa := fun j => hBa (.inr j)) (hindY := fun j => hind (.inr j))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    w x R hlu Dₗ Dᵤ hNull Lb hb z.property.2.1 z.property.2.2.2 z.property.2.2.1 hL hU
  let Z (v : ℝ≥0) (ω : Ω) : Pair :=
    (path FR w A.delta x A.prefixes v ω,DualInterlacingClock.path FR v ω)
  let τ := DualInterlacingClock.lifetime FR A.delta
  have emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe
      (ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularBlockLiveCarrier
        weak (isClosed_unequalInterlacing (n+1)))
  have hRow (v : ℝ≥0) (hv : 0 < v) : nnrealKilledCarrierMeasure P z Z τ v = Q ⟨v,hv⟩ z := by
    apply emb.map_injective
    have hBlock := unequalTwoRegular_killedLaw_eq_block F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc FR x A
      hNull (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint)
      hInd z.property.1 z.property.2.2.1 z.property.2.1 hv
    have hKernel := F₀.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull₀ Lb hb R G hc ⟨v,hv⟩ z
    exact hBlock.trans hKernel.symm
  have hst : s < s+t := lt_add_of_pos_right s ht
  have hTrans := unequalTwoRegular_killedLaw_eq_bind F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc FR x A
    hNull (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint)
    hInd z.property.1 z.property.2.2.1 z.property.2.1 hst univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hTrans
  change nnrealKilledCarrierMeasure P z Z τ (s+t) =
    (nnrealKilledCarrierMeasure P z Z τ s).bind (Q ⟨s+t-s,tsub_pos_of_lt hst⟩) at hTrans
  have hTime : (⟨s+t-s,tsub_pos_of_lt hst⟩ : ScalarPositiveTime) = ⟨t,ht⟩ :=
    Subtype.ext (add_tsub_cancel_left s t)
  have hRowSum : nnrealKilledCarrierMeasure P z Z τ ((s : ℝ)+(t : ℝ)) = Q ⟨s+t,add_pos hs ht⟩ z := by
    simpa only [NNReal.coe_add] using hRow (s+t) (add_pos hs ht)
  rw [hTime,hRow s hs,hRowSum] at hTrans
  exact hTrans.trans (Kernel.comp_apply _ _ _).symm

include Dₗ Dᵤ in
/-- Positive-time Chapman–Kolmogorov with an internally constructed
independent finite-dimensional Brownian basis. -/
theorem actualTwoRegularUnequalBlockKernel_add_pos_canonical
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    Q ⟨s+t,add_pos hs ht⟩ = Q ⟨t,ht⟩ ∘ₖ Q ⟨s,hs⟩ := by
  let : IsProbabilityMeasure (constructedBrownianDriverMeasure Idx) :=
    constructedBrownianDriverMeasure_probability Idx
  let h := constructedBrownianDrivers_contract Idx
  have hPaths := constructedBrownianDrivers_iIndepFun_paths Idx
  exact actualTwoRegularUnequalBlockKernel_add_pos F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc
    (constructedBrownianDriver Idx) h.1 (constructedBrownianDriverFiltration Idx)
    h.2.1 h.2.2.1 h.2.2.2.2.2
    (fun i j => hPaths.indepFun (show (Sum.inl i : Idx) ≠ Sum.inr j from by intro he; cases he))
    h.2.2.2.1 h.2.2.2.2.1 s t hs ht

include Dₗ Dᵤ in
/-- All-time Chapman–Kolmogorov for the actual unequal two-wall kernel. -/
theorem actualTwoRegularUnequalSemigroupKernel_add (s t : ℝ≥0) :
    S (s+t) = S t ∘ₖ S s := by
  by_cases hs : s = 0
  · subst s
    simp
  by_cases ht : t = 0
  · subst t
    simp
  have hs' : 0 < s := pos_iff_ne_zero.mpr hs
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  rw [F₀.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc (s+t) (add_pos hs' ht'),
    F₀.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc t ht',
    F₀.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc s hs']
  exact actualTwoRegularUnequalBlockKernel_add_pos_canonical F₀ hlu hNull₀ Lb hb R Dₗ Dᵤ G hc s t hs' ht'

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
