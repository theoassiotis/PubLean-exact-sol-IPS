module

public import InterlacingDiffusions.Stochastic.TwoLevelActualKilledBlock
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Removing compact chart cutoffs uses only their traces, agreement on
survival, and the limiting physical or collision face. These are independent
of whether the initial coordinates are deterministic or random. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw

variable {Ω Ω₀ A : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}

/-- The boundary traces that make the literal backward block vanish at a
finite death. An interior collision is checked with all dual coordinates
in a compact subset of the physical interval. -/
def FellerBlockDeathFace {nx ny : ℕ} (a b : ℝ → ℝ) (I : Set ℝ)
    (c k v : ℝ) (u : ℕ → (Fin nx ⊕ Fin ny) → ℝ) : Prop :=
  (∃ J : Set ℝ, IsCompact J ∧ J ⊆ I ∧ (∀ᶠ j in atTop, ∀ i, u j (.inr i) ∈ J) ∧
    ∃ i l : Fin ny, i ≠ l ∧ Tendsto (fun j => dist (u j (.inr i)) (u j (.inr l))) atTop (𝓝 0)) ∨
  (∃ i : Fin ny,
    (scalarFellerLowerSigma a b I c k v = ⊤ ∧ Tendsto (fun j => (u j (.inr i) : EReal)) atTop (𝓝 (scalarAbsorbingLower I))) ∨
    (scalarFellerUpperSigma a b I c k v = ⊤ ∧ Tendsto (fun j => (u j (.inr i) : EReal)) atTop (𝓝 (scalarAbsorbingUpper I))))

set_option quotPrecheck false

section NonregularEnds

variable (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx ny : ℕ} [Nonempty (Fin nx)]
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)
  (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (hRank : ∀ i j, rank i j ∈ Icc 0 1)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
  (f : A → ℝ) (hf : Continuous f) (θ : ℝ)
  (raw : ℕ → ℝ≥0 → Ω → (Fin nx ⊕ Fin ny) → ℝ)
  (κ : ℕ → Ω → ℝ≥0) (τ : Ω → WithTop ℝ≥0)

include hv hLower hUpper hRank hxp hyp hf in
/-- Uniform domination on every compact cutoff, and vanishing on all three
types of death covered by the nonregular endpoint assumptions. -/
theorem actualBlockTest_cutoff_bound_and_death_of_faces_of_nonregular_ends
    (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (hI : ∀ᵐ ω ∂P, ∀ j l, raw j (min T (κ j ω)) ω l ∈ I)
    (hFace : ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      FellerBlockDeathFace a b I c k v (fun j => raw j (min T (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0)) := by
  intro Q r
  obtain ⟨M,_,hM⟩ := exists_actualFellerBlockTest_abs_bound_all_interior_starts F₀ G₀ R hNull hc hk
    rank hRank ⟨v,hv⟩ hLower hUpper μ xp yp hxp hyp f hf θ
    (ε := θ-(T:ℝ)) (T := θ) (sub_pos.mpr hTθ)
  refine ⟨M, fun j => ?_, ?_⟩
  · filter_upwards [hI] with ω hi
    simpa only [Real.norm_eq_abs] using hM (r j ω)
      ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) _,
        sub_le_self _ (NNReal.coe_nonneg _)⟩ _ (hi j)
  · filter_upwards [hI, hFace] with ω hi hFace hT
    let s (j : ℕ) : ℝ := r j ω
    let u (j : ℕ) := raw j (r j ω) ω
    have ht (j : ℕ) : s j ∈ Icc 0 (T : ℝ) :=
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_left _ _)⟩
    rcases hFace hT with ⟨J,hJ,hJI,hRange,i,l,hil,hGapClose⟩ | ⟨i,hExit⟩
    · exact tendsto_actualFellerBlockTest_zero_of_compact_dual_collision_gap
        F₀ G₀ R hNull hc hk rank xp yp hxp hyp μ f hf θ isCompact_Icc hJ
        (fun _ ht => ht.2.trans_lt hTθ) hJI i l hil s u
        (hRange.mono fun j hj => ⟨ht j,fun i => hi j (.inl i),hj⟩) hGapClose
    · rcases hExit with ⟨hSigma,hL⟩ | ⟨hSigma,hU⟩
      · exact tendsto_actualFellerBlockTest_zero_of_physicalLower
          F₀ G₀ R hNull hc hk rank hRank ⟨v,hv⟩ hUpper μ xp yp hxp hyp
          hSigma f hf θ T hTθ i s u (Eventually.of_forall fun j => ⟨ht j,hi j⟩) hL
      · exact tendsto_actualFellerBlockTest_zero_of_physicalUpper
          F₀ G₀ R hNull hc hk rank hRank ⟨v,hv⟩ hLower μ xp yp hxp hyp
          hSigma f hf θ T hTθ i s u (Eventually.of_forall fun j => ⟨ht j,hi j⟩) hU

include hv hLower hUpper hRank hxp hyp hf in
/-- Conditional killed increment for any family of genuine compact stopped
means with the specified interior, patching and boundary traces. -/
theorem actualBlockTest_killed_setIntegral_increment_zero_of_traces_of_nonregular_ends
    (Z : ℝ≥0 → Ω → (Fin nx ⊕ Fin ny) → ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ) (A₀ : Set Ω)
    (hI : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → ∀ l, raw j u ω l ∈ I)
    (hPatch : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → raw j u ω = Z u ω)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hτ : ∀ ω, τ ω = ⨆ j, (κ j ω : WithTop ℝ≥0))
    (hFace : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, ¬ (u : WithTop ℝ≥0) < τ ω →
      FellerBlockDeathFace a b I c k v (fun j => raw j (min u (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let U (u : ℝ≥0) (j : ℕ) (ω : Ω) := Q ↑(min u (κ j ω)) (raw j (min u (κ j ω)) ω)
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (Z u ω) else 0
    (∀ j, Integrable (fun ω => U t j ω - U s j ω) P ∧
      (∫ ω in A₀, U t j ω - U s j ω ∂P) = 0) →
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  intro Q U V hMean
  have hLim (u : ℝ≥0) (hu : u ∈ Icc s t) :
      ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖U u j ω‖ ≤ M) ∧
        ∀ᵐ ω ∂P, Tendsto (fun j => U u j ω) atTop (𝓝 (V u ω)) := by
    obtain ⟨M,hBound,hDeath⟩ := actualBlockTest_cutoff_bound_and_death_of_faces_of_nonregular_ends F₀ G₀ R hNull hc hk
      hv hLower hUpper μ rank hRank xp yp hxp hyp f hf θ raw κ τ u
      ((NNReal.coe_le_coe.mpr hu.2).trans_lt hTθ)
      (hI.mono fun ω hi j => hi j _ (min_le_right _ _)) (hFace u hu)
    refine ⟨M,hBound,?_⟩
    filter_upwards [hPatch,hDeath,hMono] with ω he hd hm
    by_cases ht : (u : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := lt_iSup_iff.mp (hτ ω ▸ ht)
      have hEq : (fun j => U u j ω) =ᶠ[atTop] (fun _ => Q u (Z u ω)) := by
        filter_upwards [eventually_ge_atTop j] with l hjl
        have hClock : u ≤ κ l ω := (WithTop.coe_lt_coe.mp hj).le.trans (hm hjl)
        dsimp only [U]
        rw [min_eq_left hClock,he l u hClock]
      simpa only [V,ite_eq_left ht] using tendsto_const_nhds.congr' hEq.symm
    · simpa only [V,ite_eq_right ht] using hd ht
  obtain ⟨Ms,hMs,hLs⟩ := hLim s ⟨le_rfl,hst⟩
  obtain ⟨Mt,hMt,hLt⟩ := hLim t ⟨hst,le_rfl⟩
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀ (U t) (U s) (V t) (V s)
    (fun _ => Mt+Ms) (fun j => (hMean j).1) (integrable_const _)
    _ hLt hLs (fun j => (hMean j).2)
  intro j
  filter_upwards [hMt j,hMs j] with ω ht hs
  exact (norm_sub_le _ _).trans (add_le_add ht hs)

end NonregularEnds

section UpperNonarrival

variable (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {nx ny : ℕ} [Nonempty (Fin nx)]
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (hRank : ∀ i j, rank i j ∈ Icc 0 1)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
  (f : A → ℝ) (hf : Continuous f) (θ : ℝ)
  (raw : ℕ → ℝ≥0 → Ω → (Fin nx ⊕ Fin ny) → ℝ)
  (κ : ℕ → Ω → ℝ≥0) (τ : Ω → WithTop ℝ≥0)

include hv hLower hUpper hRank hxp hyp hf in
/-- Uniform domination on every compact cutoff, and vanishing on all three
types of death covered by the nonregular endpoint assumptions. -/
theorem actualBlockTest_cutoff_bound_and_death_of_faces
    (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (hI : ∀ᵐ ω ∂P, ∀ j l, raw j (min T (κ j ω)) ω l ∈ I)
    (hFace : ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      FellerBlockDeathFace a b I c k v (fun j => raw j (min T (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0)) :=
  actualBlockTest_cutoff_bound_and_death_of_faces_of_nonregular_ends F₀ G₀ R hNull hc hk
    hv hLower (Or.inl hUpper) μ rank hRank xp yp hxp hyp f hf θ raw κ τ T hTθ hI hFace

include hv hLower hUpper hRank hxp hyp hf in
/-- Conditional killed increment for any family of genuine compact stopped
means with the specified interior, patching and boundary traces. -/
theorem actualBlockTest_killed_setIntegral_increment_zero_of_traces
    (Z : ℝ≥0 → Ω → (Fin nx ⊕ Fin ny) → ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ) (A₀ : Set Ω)
    (hI : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → ∀ l, raw j u ω l ∈ I)
    (hPatch : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → raw j u ω = Z u ω)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hτ : ∀ ω, τ ω = ⨆ j, (κ j ω : WithTop ℝ≥0))
    (hFace : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, ¬ (u : WithTop ℝ≥0) < τ ω →
      FellerBlockDeathFace a b I c k v (fun j => raw j (min u (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let U (u : ℝ≥0) (j : ℕ) (ω : Ω) := Q ↑(min u (κ j ω)) (raw j (min u (κ j ω)) ω)
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (Z u ω) else 0
    (∀ j, Integrable (fun ω => U t j ω - U s j ω) P ∧
      (∫ ω in A₀, U t j ω - U s j ω ∂P) = 0) →
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 :=
  actualBlockTest_killed_setIntegral_increment_zero_of_traces_of_nonregular_ends F₀ G₀ R hNull hc hk
    hv hLower (Or.inl hUpper) μ rank hRank xp yp hxp hyp f hf θ raw κ τ Z s t hst hTθ A₀ hI hPatch hMono hτ hFace

end UpperNonarrival

end InterlacingDiffusions.Stochastic
