module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCutoffLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockCutoffEstimate

/-! The signed literal regular block test at the actual two-level cutoffs.
Its death trace is supplied by the actual lower path and the three
checked analytic row limits. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {nx n : ℕ} [Nonempty (Fin nx)]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω - YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → ℝ)
  {XB : Fin nx → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω - XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F w isLower wall x)

local notation "ι" => Fin nx ⊕ Fin (n+1)
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "S" => A.prefixes
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S
local notation "raw" => rawState C F w δ S
local notation "Q" => X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include q₀ huv hSigma in
set_option maxHeartbeats 950000 in
/-- The actual capped tests are uniformly bounded. Their limit is zero
along every killed observation on a single full-measure event. -/
theorem actualProductBlockCutoff_bound_and_death
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ᵐ z ∂μ, |f z| ≤ Mf)
    (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j ω, ‖cutoffTest C F w δ S (Q μ rank f θ) T j ω‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => cutoffTest C F w δ S (Q μ rank f θ) T j ω) atTop (𝓝 0)) := by
  obtain ⟨M,hM,hEst⟩ := X₀.actualProductBlockTest_bound_and_death Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) hSigma hKX hKXI hKY hKYI μ hμ rank hRank f hMf hf θ
    (sub_pos.mpr hTθ)
  let s (ω : Ω) (j : ℕ) := min T (κ j ω)
  let Z (ω : Ω) (j : ℕ) := raw j (s ω j) ω
  have hBand (ω : Ω) (j : ℕ) : θ-(s ω j : ℝ) ∈ Icc (θ-(T : ℝ)) θ :=
    ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) θ,sub_le_self _ (s ω j).coe_nonneg⟩
  have hDomain (ω : Ω) (j : ℕ) :
      (∀ i, Z ω j (.inl i) ∈ insert wall I) ∧ (∀ i, Z ω j (.inr i) ∈ I) :=
    rawState_mem C F w δ S A.delta_pos A.gap j ω (s ω j) (min_le_right _ _)
  have hSample (ω : Ω) := hEst (s ω) (Z ω) (hBand ω)
    (fun j => (hDomain ω j).1) (fun j => (hDomain ω j).2)
  refine ⟨M,hM,fun j ω => (hSample ω).1 j,?_⟩
  have hFaces := capped_cutoff_death_faces C F w δ S R (fun N _ h => hNull N h)
    A.delta_pos A.delta_zero A.gap A.clock_mono A.lifetime_eq T
  exact hFaces.mono fun ω hω hDead => (hSample ω).2 (hω hDead)

include q₀ huv hSigma in
set_option maxHeartbeats 950000 in
/-- Remove the joint compact stopping from the actual regular conditional
block identity while retaining the original strict killing convention. -/
theorem actualProductKilledBlock_setIntegral_increment_zero
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ᵐ z ∂μ, |f z| ≤ Mf)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ) (A₀ : Set Ω) :
    let U := cutoffTest C F w δ S (Q μ rank f θ)
    let V := killedTest C F w δ S (Q μ rank f θ)
    (∀ j, Integrable (fun ω => U t j ω-U s j ω) P ∧
      (∫ ω in A₀, U t j ω-U s j ω ∂P) = 0) →
    Integrable (fun ω => V t ω-V s ω) P ∧ (∫ ω in A₀, V t ω-V s ω ∂P) = 0 := by
  intro U V hMean
  obtain ⟨Mt,_,ht,hDeathT⟩ := actualProductBlockCutoff_bound_and_death X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma F w x A hNull hKX hKXI hKY hKYI μ hμ rank hRank f hMf hf θ t htθ
  obtain ⟨Ms,_,hs,hDeathS⟩ := actualProductBlockCutoff_bound_and_death X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma F w x A hNull hKX hKXI hKY hKYI μ hμ rank hRank f hMf hf θ s
    ((NNReal.coe_le_coe.mpr hst).trans_lt htθ)
  apply killedTest_setIntegral_increment_zero C F w δ S A.patch A.clock_mono
    (Q μ rank f θ) s t A₀ hDeathT hDeathS (fun _ => Mt+Ms) (integrable_const _) _ hMean
  exact fun j => Eventually.of_forall fun ω => (norm_sub_le _ _).trans (add_le_add (ht j ω) (hs j ω))

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
