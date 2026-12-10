module

public import InterlacingDiffusions.Stochastic.TwoLevelInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerConditionalTransition

/-! The source-sized statements for the actual killed reflected systems
under the interior endpoint cases of BC. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensity F₀ R hNull hc hk
local notation "phat" => actualLifetimeRegularDensity G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k

section Unequal
variable {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+2) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F
    (InterlacingWallIndices.unequal (n+1)) x)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Z" => (fun t ω =>
  (path F w x D.delta D.outer D.prefixes t ω,DualInterlacingClock.path F t ω))
local notation "τ" => lifetime F w x D.delta D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I

set_option maxHeartbeats 2000000 in
/-- The exact unequal-size killed law at every positive time for the
constructed general-coefficient reflected system, with natural or
entrance physical ends for the primal diffusion. -/
theorem unequal_killedLaw_eq_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    {t : ℝ} (ht : 0 < t) :
    nnrealKilledCarrierMeasure P (⟨_,h0⟩ : live) Z τ t =
      (interlacingLiveVolume {z | unequalInterlaces z.1 z.2} I I).withDensity (fun u =>
        ENNReal.ofReal (BlockFormula.unequalDensity (p t.toNNReal) (F₀.absorbedRealCDF t.toNNReal)
          (phat t.toNNReal) mhat (fun i => (x i).val) u.val.1 y u.val.2)) := by
  obtain ⟨hτ,hZ,hC,hLive,hStrict⟩ := InteriorStageConstruction.rankedKilledObservationFacts
    B hB ℱ hBa hind F w x D R hInd (unequalFlowRankEquiv (n+1))
    {z | unequalInterlaces z.1 z.2} InterlacingWallIndices.unequalInterlaces_of_incidence
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence
  have hBack := InteriorStageConstruction.rankedCompactStoppedMean F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x D hv (Or.inl hLower) hUpper hNullY hcross hjoint (unequalFlowRankEquiv (n+1))
  exact nnrealKilledCarrierMeasure_eq_actualUnequalFellerBlock_of_stoppedMean F₀ G₀ R hNull hc hk
    ⟨_,h0⟩ Z τ hτ hZ hC hLive hStrict hBack hv hLower hUpper ht

set_option maxHeartbeats 2000000 in
theorem unequal_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ s).bind
        (actualUnequalFellerBlockKernel F₀ G₀ R hNull hc hk (t-s)) := by
  let r := unequalFlowRankEquiv (n+1)
  obtain ⟨hτ,hZ,_,hLive,_⟩ := InteriorStageConstruction.rankedKilledObservationFacts
    B hB ℱ hBa hind F w x D R hInd r
    {z | unequalInterlaces z.1 z.2} InterlacingWallIndices.unequalInterlaces_of_incidence
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have ht : 0 < t := lt_of_le_of_lt bot_le hst
  have hStrict := ae_strict_sourceRank_before_lifetime F w x D.delta D.outer D.inner D.prefixes
    R D.padded D.y_inside D.delta_pos D.gap hInd ht (hX.mono fun _ h j => h j t) r
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence
  apply nnrealKilledCarrierMeasure_eq_bind_actualUnequalFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk ⟨_,h0⟩ Z τ hτ hZ hLive hst A hStrict _ hv hLower hUpper
  intro K hK hKI f _ ε hε
  exact InteriorStageConstruction.rankedCompactConditionalMean F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x D hv (Or.inl hLower) hUpper hNullY hcross hjoint r hK hKI f
    ((t:ℝ)+ε) s t hst.le (lt_add_of_pos_right _ hε) A hA

end Unequal

section Equal
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+1) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F
    (InterlacingWallIndices.equal (n+1)) x)

local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Z" => (fun t ω =>
  (path F w x D.delta D.outer D.prefixes t ω,DualInterlacingClock.path F t ω))
local notation "τ" => lifetime F w x D.delta D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | equalInterlaces z.1 z.2} I I

set_option maxHeartbeats 2000000 in
/-- The exact equal-size killed law at every positive time for the
constructed general-coefficient reflected system. The primal lower end
is natural or exit, and the upper end is natural or entrance. -/
theorem equal_killedLaw_eq_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    {t : ℝ} (ht : 0 < t) :
    nnrealKilledCarrierMeasure P (⟨_,h0⟩ : live) Z τ t =
      (interlacingLiveVolume {z | equalInterlaces z.1 z.2} I I).withDensity (fun u =>
        ENNReal.ofReal (BlockFormula.equalDensity (p t.toNNReal) (F₀.absorbedRealCDF t.toNNReal)
          (phat t.toNNReal) mhat (fun i => (x i).val) u.val.1 y u.val.2)) := by
  obtain ⟨hτ,hZ,hC,hLive,hStrict⟩ := InteriorStageConstruction.rankedKilledObservationFacts
    B hB ℱ hBa hind F w x D R hInd (equalFlowRankEquiv (n+1))
    {z | equalInterlaces z.1 z.2} InterlacingWallIndices.equalInterlaces_of_incidence
    InterlacingWallIndices.strictMono_equal_rank_of_incidence
  have hBack := InteriorStageConstruction.rankedCompactStoppedMean F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x D hv (Or.inr hLower) hUpper hNullY hcross hjoint (equalFlowRankEquiv (n+1))
  exact nnrealKilledCarrierMeasure_eq_actualEqualFellerBlock_of_stoppedMean F₀ G₀ R hNull hc hk
    ⟨_,h0⟩ Z τ hτ hZ hC hLive hStrict hBack hv hLower hUpper ht

set_option maxHeartbeats 2000000 in
theorem equal_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ s).bind
        (actualEqualFellerBlockKernel F₀ G₀ R hNull hc hk (t-s)) := by
  let r := equalFlowRankEquiv (n+1)
  obtain ⟨hτ,hZ,_,hLive,_⟩ := InteriorStageConstruction.rankedKilledObservationFacts
    B hB ℱ hBa hind F w x D R hInd r
    {z | equalInterlaces z.1 z.2} InterlacingWallIndices.equalInterlaces_of_incidence
    InterlacingWallIndices.strictMono_equal_rank_of_incidence
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have ht : 0 < t := lt_of_le_of_lt bot_le hst
  have hStrict := ae_strict_sourceRank_before_lifetime F w x D.delta D.outer D.inner D.prefixes
    R D.padded D.y_inside D.delta_pos D.gap hInd ht (hX.mono fun _ h j => h j t) r
    InterlacingWallIndices.strictMono_equal_rank_of_incidence
  apply nnrealKilledCarrierMeasure_eq_bind_actualEqualFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk ⟨_,h0⟩ Z τ hτ hZ hLive hst A hStrict _ hv hLower hUpper
  intro K hK hKI f _ ε hε
  exact InteriorStageConstruction.rankedCompactConditionalMean F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x D hv (Or.inr hLower) hUpper hNullY hcross hjoint r hK hKI f
    ((t:ℝ)+ε) s t hst.le (lt_add_of_pos_right _ hε) A hA

end Equal

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
