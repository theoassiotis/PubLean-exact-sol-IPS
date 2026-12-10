module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedObservation
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedConstruction
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedKillingFaces

/-! The actual random-initial killed transitions under the interior
endpoint cases of BC. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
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

section Unequal
variable {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Ω → Fin (n+1) → ℝ} {cY : ℝ} {E : ScalarInteriorExhaustion I cY}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (x : Fin (n+2) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G
    (InterlacingWallIndices.unequal (n+1)) x)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "Z" => observation B hB ℱ hBa hind G w x D.outer D.prefixes
local notation "τ" => lifetime F w x D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I

set_option maxHeartbeats 2000000 in
/-- Conditional killed transition of the general-coefficient unequal-size
reflected system, with the original random lower start and any earlier
event of its full filtration. -/
theorem unequal_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hy : ∀ ω, StrictMono (y ω))
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (z₀ : live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind
        (actualUnequalFellerBlockKernel F₀ G₀ R hNull hc hk (t-s)) := by
  let r := unequalFlowRankEquiv (n+1)
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have hLive := observation_mem_live B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
    hX hy D.x_inside D.y_inside {z | unequalInterlaces z.1 z.2}
    InterlacingWallIndices.unequalInterlaces_of_incidence
  have hStrict := ae_strict_sourceRank_before_lifetime B hB ℱ hBa hind G w x D.outer D.inner
    D.prefixes hX hy D.padded D.y_inside R hInd (bot_le.trans_lt hst) r
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence
  have hFace (T : ℝ≥0) := capped_cutoff_death_faces G w x D.outer D.inner D.prefixes
    R hc hk hv (Or.inl hLower) (Or.inl hUpper) hy D.clock_mono D.lifetime_eq T
  exact nnrealKilledCarrierMeasure_eq_bind_actualUnequalFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk z₀ Z τ
    (measurableSet_lt_lifetime B hB ℱ hBa hind G w x D.outer D.inner D.prefixes)
    (observation_measurable B hB ℱ hBa hind G w x D.outer D.prefixes)
    hLive hst A hStrict
    (rankedCompactConditionalMean B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
      hX hy D.x_inside D.padded D.y_inside F₀ G₀ R hNull hc hk hv D.clock_mono
      (fun T => hFace T) (Or.inl hLower) hUpper hcross hjoint r hst.le A hA)
    hv hLower hUpper

include R in
/-- Each positive surviving observation has a strictly ordered physical
upper row, including when the initial pair lies on a contact face. -/
theorem unequal_observation_upperStrict_before_lifetime
    (hy : ∀ ω, StrictMono (y ω))
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → (Z t ω).1 ∈ interiorStrictChamber I (n+2) := by
  let r := unequalFlowRankEquiv (n+1)
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have hLive := observation_mem_live B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
    hX hy D.x_inside D.y_inside {z | unequalInterlaces z.1 z.2}
    InterlacingWallIndices.unequalInterlaces_of_incidence
  have hRank := ae_strict_sourceRank_before_lifetime B hB ℱ hBa hind G w x D.outer D.inner
    D.prefixes hX hy D.padded D.y_inside R hInd ht r
    InterlacingWallIndices.strictMono_unequal_rank_of_incidence
  filter_upwards [hLive,hRank] with ω hl hr hs
  refine ⟨?_,(hl t hs).2.2.1⟩
  intro i j hij
  have hlt : r.symm (.inl i) < r.symm (.inl j) := by
    change (r.symm (.inl i)).val < (r.symm (.inl j)).val
    simp only [r,unequalFlowRankEquiv_symm_val,unequalFlowRank]
    omega
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hr hs hlt

end Unequal

section Equal
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Ω → Fin (n+1) → ℝ} {cY : ℝ} {E : ScalarInteriorExhaustion I cY}
  (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (x : Fin (n+1) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G
    (InterlacingWallIndices.equal (n+1)) x)

local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "Z" => observation B hB ℱ hBa hind G w x D.outer D.prefixes
local notation "τ" => lifetime F w x D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | equalInterlaces z.1 z.2} I I

set_option maxHeartbeats 2000000 in
/-- Conditional killed transition of the general-coefficient equal-size
reflected system, with the original random lower start and any earlier
event of its full filtration. -/
theorem equal_killedLaw_eq_bind_block_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hy : ∀ ω, StrictMono (y ω))
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (z₀ : live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind
        (actualEqualFellerBlockKernel F₀ G₀ R hNull hc hk (t-s)) := by
  let r := equalFlowRankEquiv (n+1)
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have hLive := observation_mem_live B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
    hX hy D.x_inside D.y_inside {z | equalInterlaces z.1 z.2}
    InterlacingWallIndices.equalInterlaces_of_incidence
  have hStrict := ae_strict_sourceRank_before_lifetime B hB ℱ hBa hind G w x D.outer D.inner
    D.prefixes hX hy D.padded D.y_inside R hInd (bot_le.trans_lt hst) r
    InterlacingWallIndices.strictMono_equal_rank_of_incidence
  have hFace (T : ℝ≥0) := capped_cutoff_death_faces G w x D.outer D.inner D.prefixes
    R hc hk hv (Or.inr hLower) (Or.inl hUpper) hy D.clock_mono D.lifetime_eq T
  exact nnrealKilledCarrierMeasure_eq_bind_actualEqualFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk z₀ Z τ
    (measurableSet_lt_lifetime B hB ℱ hBa hind G w x D.outer D.inner D.prefixes)
    (observation_measurable B hB ℱ hBa hind G w x D.outer D.prefixes)
    hLive hst A hStrict
    (rankedCompactConditionalMean B hB ℱ hBa hind G w x D.outer D.inner D.prefixes
      hX hy D.x_inside D.padded D.y_inside F₀ G₀ R hNull hc hk hv D.clock_mono
      (fun T => hFace T) (Or.inr hLower) hUpper hcross hjoint r hst.le A hA)
    hv hLower hUpper

end Equal

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
