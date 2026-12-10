module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularActualStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactAction

/-! Strict lifetime cutoff passage for the original compact weak-chamber terminal tests. -/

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
local notation "τ" => lifetime F w δ C S

variable {m : ℕ} (r : Fin m ≃ (Fin nx ⊕ Fin (n+1))) {K : Set (Fin m → ℝ)}
  (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
  (f : (Fin m → ℝ) → ℝ) (hf : ContinuousOn f K)

local notation "Q" =>
  fun (θ : ℝ) (t : ℝ≥0) z => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
    u v r (K := K) f (θ-(t : ℝ)) z

omit [Nonempty (Fin nx)] in
include hK in
private theorem rankedProductTerminalMeasure_bound
    {F : ℝ} (hF : ∀ z ∈ K, |f z| ≤ F) :
    ∀ᵐ z ∂rankedProductTerminalMeasure r K, |f ((rankedProductTerminalEquiv r).symm z)| ≤ F := by
  let e := rankedProductTerminalEquiv r
  have hm : MeasurableSet (e '' K) := e.measurableEmbedding.measurableSet_image.mpr hK.measurableSet
  have hμ : rankedProductTerminalMeasure r K ≤ volume.restrict (e '' K) :=
    Measure.restrict_mono (image_mono inter_subset_left) le_rfl
  filter_upwards [ae_mono hμ (ae_restrict_mem hm)] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  simpa only [e,MeasurableEquiv.symm_apply_apply] using hF w hw

include hK hKI hf q₀ huv hSigma in
/-- The literal weak-chamber test is uniformly bounded through the
actual cutoffs, with zero limit at every killed observation. -/
theorem actualRankedRegularBlockCutoff_bound_and_death
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ) :
    let Qθ := Q θ
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j ω, ‖cutoffTest C F w δ S Qθ T j ω‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => cutoffTest C F w δ S Qθ T j ω) atTop (𝓝 0)) := by
  let μ := rankedProductTerminalMeasure r K
  let φ := fun z => f ((rankedProductTerminalEquiv r).symm z)
  let rank : Matrix (Fin nx) (Fin (n+1)) ℝ :=
    fun i j => flowRankShift (fun l => (r.symm l).val) (.inl i) (.inr j)
  have hRank (i : Fin nx) (j : Fin (n+1)) : rank i j ∈ Icc 0 1 := by
    simp only [rank,flowRankShift]
    split <;> norm_num
  obtain ⟨H,hH,hHI,hμ⟩ := exists_rankedProductTerminalBox r hK hKI
  obtain ⟨Mf,hMf⟩ := hK.exists_bound_of_continuousOn hf
  have hφ : ∀ᵐ z ∂μ, |φ z| ≤ max 0 Mf :=
    rankedProductTerminalMeasure_bound r hK f (fun z hz => by
      simpa only [Real.norm_eq_abs] using (hMf z hz).trans (le_max_right 0 Mf))
  have hEq (t : ℝ≥0) (z : ι → ℝ) :
      Q θ t z = X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v μ rank φ θ t z :=
    X₀.actualRankedRegularBlockTest_eq_product Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r hK f θ t z
  simp_rw [cutoffTest,hEq]
  exact actualProductBlockCutoff_bound_and_death X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv
    hSigma F w x A hNull hH hHI hH hHI μ hμ rank hRank φ (le_max_left 0 Mf) hφ θ T hTθ

include hK hKI q₀ huv hSigma in
/-- Conditional positive-delay identity for the actual compact ranked
block test, with the compact stopped means and killing limits discharged. -/
theorem actualRankedRegularKilledBlock_conditional_increment_zero
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hF : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := killedTest C F w δ S (Q θ)
    Integrable (fun ω => V t ω-V s ω) P ∧ (∫ ω in A₀, V t ω-V s ω ∂P) = 0 := by
  let μ := rankedProductTerminalMeasure r K
  let φ := fun z => f ((rankedProductTerminalEquiv r).symm z)
  let rank : Matrix (Fin nx) (Fin (n+1)) ℝ :=
    fun i j => flowRankShift (fun l => (r.symm l).val) (.inl i) (.inr j)
  have hRank (i : Fin nx) (j : Fin (n+1)) : rank i j ∈ Icc 0 1 := by
    simp only [rank,flowRankShift]
    split <;> norm_num
  obtain ⟨H,hH,hHI,hμ⟩ := exists_rankedProductTerminalBox r hK hKI
  have hφ : Continuous φ := hF.comp (continuous_rankedProductTerminalEquiv_symm r)
  have hEq (t : ℝ≥0) (z : ι → ℝ) :
      Q θ t z = X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v μ rank φ θ t z :=
    X₀.actualRankedRegularBlockTest_eq_product Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r hK f θ t z
  have h := actualProductKilledBlock_conditional_increment_zero X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma F w x A hcross hjoint hNull hH hHI hH hHI μ hμ rank hRank φ hφ θ s t hst htθ A₀ hA₀
  simpa only [killedTest,hEq] using h

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
