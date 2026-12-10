module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomDeath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCutoffLimit

/-! Removal of the actual compact stops for the supplied regular killed
system. The cutoff limits are taken with the literal strict lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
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
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))
  {nx n : ℕ} [Nonempty (Fin nx)]
  {B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {w : InterlacingWallIndices (Fin nx) (Fin (n+1))}
  {x : Fin nx → ℝ} {y : Ω → Fin (n+1) → ℝ}
  {E : ScalarInteriorExhaustion I c}
  {S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I w isLower wall x y}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
    ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)}
  (A : SuppliedRandomStageConstruction S G) (C : CommonLowerCharts n isLower wall E x)

local notation "ι" => Fin nx ⊕ Fin (n+1)
local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "κ" => A.clock C
local notation "Q" => X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include C in
/-- Every observed death has a trace on which the actual block bound
vanishes. A trace at the opposite endpoint needs its Feller Sigma test. -/
def cutoffDeathAdmissible (c₀ : ℝ) (k₀ : ℝ) (v₀ : ℝ) : Prop :=
  ∀ T : ℝ≥0,
    let Y (j : ℕ) (ω : Ω) := RandomInitialDualClock.raw F j (min T (κ j ω)) ω
    ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < S.lifetime ω →
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, Y j ω i ∈ J) ∧
        ∃ i k : Fin (n+1), i ≠ k ∧ Tendsto (fun j => dist (Y j ω i) (Y j ω k)) atTop (𝓝 0)) ∨
      (∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop (𝓝 (wall : EReal))) ∨
      ((if isLower then scalarFellerUpperSigma a b I c₀ k₀ v₀ = ⊤
          else scalarFellerLowerSigma a b I c₀ k₀ v₀ = ⊤) ∧
        ∃ i : Fin (n+1), Tendsto (fun j => (Y j ω i : EReal)) atTop
          (𝓝 (if isLower then scalarAbsorbingUpper I else scalarAbsorbingLower I)))

include R C q₀ hSigma in
/-- The ordinary three-trace argument applies when the opposite primal
Feller Sigma value is infinite. -/
theorem cutoffDeathAdmissible_of_opposite_sigma (hy : ∀ ω, StrictMono (y ω)) :
    A.cutoffDeathAdmissible C c k q₀ := by
  intro T
  filter_upwards [A.capped_cutoff_death_faces C R hy T] with ω hω hd
  rcases hω hd with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hSigma,h⟩)

include C q₀ huv hEnd in
set_option maxHeartbeats 1800000 in
/-- The killed block test has zero conditional increments once the actual
lower death traces satisfy the corresponding endpoint bound. -/
theorem actualProductKilledBlock_conditional_increment_zero_of_endpoint
    (hDeath : A.cutoffDeathAdmissible C c k q₀)
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (hRank : ∀ i k, rank i k ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := A.killedTest (Q μ rank f θ)
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  intro V
  let U := A.cutoffTest C (Q μ rank f θ)
  have hH : IsCompact (blockTerminalBox nx (n+1) KX KY) :=
    isCompact_univ_pi fun i => by cases i <;> assumption
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn hf.continuousOn
  have hfBound : ∀ᵐ z ∂μ, |f z| ≤ max M 0 := by
    filter_upwards [ae_mono hμ (ae_restrict_mem hH.measurableSet)] with z hz
    exact (hM z hz).trans (le_max_left _ _)
  have hLimit (T : ℝ≥0) (hTθ : (T : ℝ) < θ) :
      ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖U T j ω‖ ≤ M) ∧
        ∀ᵐ ω ∂P, Tendsto (fun j => U T j ω) atTop (𝓝 (V T ω)) := by
    obtain ⟨bnd,_,hEst⟩ := X₀.actualProductBlockTest_bound_and_death_of_opposite_sigma Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hEnd hKX hKXI hKY hKYI μ hμ rank hRank f
      (le_max_right M 0) hfBound θ (sub_pos.mpr hTθ)
    have hSample : ∀ᵐ ω ∂P, (∀ j, ‖U T j ω‖ ≤ bnd) ∧
        (¬ (T : WithTop ℝ≥0) < S.lifetime ω →
          Tendsto (fun j => U T j ω) atTop (𝓝 0)) := by
      filter_upwards [ae_all_iff.mpr (A.rawX_mem_inner C hy),
        hDeath T] with ω hX hTrace
      let r (j : ℕ) := min T (κ j ω)
      let Z (j : ℕ) := A.rawState j (r j) ω
      have hBand (j : ℕ) : θ-(r j : ℝ) ∈ Icc (θ-(T : ℝ)) θ :=
        ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) _,sub_le_self _ (r j).coe_nonneg⟩
      have hUpper (j : ℕ) (i : Fin nx) : Z j (.inl i) ∈ insert wall I :=
        C.inner.chart_subset_state j (hX j (r j) (min_le_right _ _) i)
      have hLower (j : ℕ) (i : Fin (n+1)) : Z j (.inr i) ∈ I :=
        E.inside j (rawY_mem_interiorBox hy j ω (r j)
          ((min_le_right _ _).trans (A.clock_le_lower C j ω)) i)
      have h := hEst r Z hBand hUpper hLower
      exact ⟨h.1,fun hD => h.2 (hTrace hD)⟩
    refine ⟨bnd,fun j => hSample.mono fun _ h => h.1 j,?_⟩
    filter_upwards [hSample,A.clock_eventually_covers C hy,A.rawState_eq_state C hy]
      with ω hB hCov hState
    by_cases hT : (T : WithTop ℝ≥0) < S.lifetime ω
    · apply tendsto_const_nhds.congr'
      filter_upwards [hCov T hT] with j hj
      simp only [U,V,cutoffTest,killedTest,min_eq_left hj.le,hState j T hj.le,ite_eq_left hT]
    · simpa only [V,killedTest,ite_eq_right hT] using hB.2 hT
  obtain ⟨Mt,ht,hLimT⟩ := hLimit t htθ
  obtain ⟨Ms,hs,hLimS⟩ := hLimit s ((NNReal.coe_le_coe.mpr hst).trans_lt htθ)
  have hMean (j : ℕ) :=
    A.actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hEnd C hy hcross hjoint hKX hKXI hKY hKYI μ hμ rank f hf θ s t hst htθ A₀ hA₀ j
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (U t) (U s) (V t) (V s)
    (fun _ => Mt+Ms) (fun j => (hMean j).1) (integrable_const _) _ hLimT hLimS (fun j => (hMean j).2)
  intro j
  filter_upwards [ht j,hs j] with ω h1 h2
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

include C q₀ huv hEnd in
/-- Conditional increments for the literal ranked compact tests and the
actual admissible endpoint traces. -/
theorem actualRankedRegularKilledBlock_conditional_increment_zero_of_endpoint
    (hDeath : A.cutoffDeathAdmissible C c k q₀)
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ ι) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := A.killedTest (fun s z => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v r (K := K) f (θ-(s : ℝ)) z)
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  let μ := rankedProductTerminalMeasure r K
  let φ := fun z => f ((rankedProductTerminalEquiv r).symm z)
  let rank : Matrix (Fin nx) (Fin (n+1)) ℝ :=
    fun i j => flowRankShift (fun l => (r.symm l).val) (.inl i) (.inr j)
  have hRank (i : Fin nx) (j : Fin (n+1)) : rank i j ∈ Icc 0 1 := by
    simp only [rank,flowRankShift]
    split <;> norm_num
  obtain ⟨H,hH,hHI,hμ⟩ := exists_rankedProductTerminalBox r hK hKI
  have hφ : Continuous φ := hf.comp (continuous_rankedProductTerminalEquiv_symm r)
  have hEq (t : ℝ≥0) (z : ι → ℝ) :
      X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r (K := K) f (θ-(t : ℝ)) z =
        Q μ rank φ θ t z :=
    X₀.actualRankedRegularBlockTest_eq_product Y₀ R D hNull₀ hc hk L hb hρ hNoise u v r hK f θ t z
  have h := A.actualProductKilledBlock_conditional_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hEnd C hDeath hy hcross hjoint hH hHI hH hHI μ hμ rank hRank φ hφ θ s t hst htθ A₀ hA₀
  simpa only [killedTest,hEq] using h

include C q₀ huv hSigma in
set_option maxHeartbeats 1800000 in
/-- The killed block test retains zero conditional increment after the
joint compact cutoffs converge along the literal supplied paths. -/
theorem actualProductKilledBlock_conditional_increment_zero
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx (n+1) KX KY))
    (rank : Matrix (Fin nx) (Fin (n+1)) ℝ) (hRank : ∀ i k, rank i k ∈ Icc 0 1)
    (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := A.killedTest (Q μ rank f θ)
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 :=
  A.actualProductKilledBlock_conditional_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb
    hρ hNoise q₀ u v huv (Or.inl hSigma) C
    (A.cutoffDeathAdmissible_of_opposite_sigma R q₀ hSigma C hy) hy hcross hjoint
    hKX hKXI hKY hKYI μ hμ rank hRank f hf θ s t hst htθ A₀ hA₀

include C q₀ huv hSigma in
/-- The same conditional identity for the literal ranked compact
terminal tests used to identify the source kernel. -/
theorem actualRankedRegularKilledBlock_conditional_increment_zero
    (hy : ∀ ω, StrictMono (y ω))
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    {m : ℕ} (r : Fin m ≃ ι) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I m)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := A.killedTest (fun s z => X₀.actualRankedRegularBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise
      u v r (K := K) f (θ-(s : ℝ)) z)
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 :=
  A.actualRankedRegularKilledBlock_conditional_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv (Or.inl hSigma) C
    (A.cutoffDeathAdmissible_of_opposite_sigma R q₀ hSigma C hy) hy hcross hjoint
    r hK hKI f hf θ s t hst htθ A₀ hA₀

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.SuppliedRandomStageConstruction
