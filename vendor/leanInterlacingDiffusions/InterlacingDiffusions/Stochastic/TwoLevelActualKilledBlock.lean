module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageKilledMean
public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageKillingFaces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerBlockCompactCollision
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerPhysicalExitBlockTest

/-! The actual compact means extend past the exhausting cutoffs. Interior
collisions and the two physical exit sides use the same killing clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ A : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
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
  {nx n : ℕ} [Nonempty (Fin nx)]
  (B : (Fin nx ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I) (δ : ℕ → ℝ)
  (outer inner : ScalarInteriorExhaustion I (y 0))
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun r => Real.sqrt (2*a r)) b
    (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w δ outer j) (upper F w δ outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "κ" => clock F w x δ outer inner S
local notation "X" => rawX F w x δ outer S

local notation "raw" => rawState B hB ℱ hBa hind F w x δ outer S
local notation "τ" => lifetime F w x δ outer inner S
local notation "Xp" => path F w x δ outer S
local notation "Lp" => lowerPush F w x δ outer S
local notation "Up" => upperPush F w x δ outer S

local notation "Z" => state B hB ℱ hBa hind F w x δ outer S
local notation "z₀" => (Sum.elim (fun i => (x i).val) y)

variable (hPatch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x δ outer inner S j ω → ∀ i,
    rawX F w x δ outer S j t ω i = path F w x δ outer S t ω i ∧
      ((S j).equation i).lowerPush ω t = lowerPush F w x δ outer S t ω i ∧
      ((S j).equation i).upperPush ω t = upperPush F w x δ outer S t ω i)

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hδ hGap hXIn hYIn in
/-- Uniform positive remaining-time domination for the actual compact
cutoff tests, and convergence to zero on each genuine killed path. -/
theorem actual_block_cutoff_bound_and_death
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    ∃ M : ℝ, (∀ j, ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0)) := by
  intro Q r
  have hI (j : ℕ) (ω : Ω) (l : Fin nx ⊕ Fin (n+1)) : raw j (r j ω) ω l ∈ I :=
    inner.inside j (rawState_mem_inner B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
      j ω (r j ω) (min_le_right _ _) l)
  obtain ⟨M,_,hM⟩ := exists_actualFellerBlockTest_abs_bound_all_interior_starts F₀ G₀ R hNull hc hk
    rank hRank ⟨v,hv⟩ hLower (Or.inl hUpper) μ xp yp hxp hyp f hf θ
    (ε := θ-(T:ℝ)) (T := θ) (sub_pos.mpr hTθ)
  have hBound (j : ℕ) : ∀ᵐ ω ∂P, ‖Q (r j ω) (raw j (r j ω) ω)‖ ≤ M := by
    apply Eventually.of_forall
    intro ω
    simpa only [Real.norm_eq_abs] using hM (r j ω)
      ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) _,
        sub_le_self _ (NNReal.coe_nonneg _)⟩ _ (hI j ω)
  have hDead : ∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
      Tendsto (fun j => Q (r j ω) (raw j (r j ω) ω)) atTop (𝓝 0) := by
    filter_upwards [capped_cutoff_death_faces F w x δ outer inner S R (fun N _ h => hNullY N h) hc hk hv
        hLower (Or.inl hUpper) hδ hδ0 hGap hMono hLife T] with ω hFace hT
    let s (j : ℕ) : ℝ := r j ω
    let u (j : ℕ) := raw j (r j ω) ω
    have ht (j : ℕ) : s j ∈ Icc 0 (T : ℝ) :=
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_left _ _)⟩
    rcases hFace hT with ⟨J,hJ,hJI,hRange,i,l,hil,hGapClose⟩ | ⟨i,hExit⟩
    · exact tendsto_actualFellerBlockTest_zero_of_compact_dual_collision_gap
        F₀ G₀ R hNull hc hk rank xp yp hxp hyp μ f hf θ isCompact_Icc hJ
        (fun _ ht => ht.2.trans_lt hTθ) hJI i l hil s u
        (hRange.mono fun j hj => ⟨ht j,fun i => hI j ω (.inl i),hj⟩) hGapClose
    · rcases hExit with ⟨hSigma,hL⟩ | ⟨_,hU⟩
      · exact tendsto_actualFellerBlockTest_zero_of_physicalLower
          F₀ G₀ R hNull hc hk rank hRank ⟨v,hv⟩ (Or.inl hUpper) μ xp yp hxp hyp
          hSigma f hf θ T hTθ i s u (Eventually.of_forall fun j => ⟨ht j,hI j ω⟩) hL
      · exact tendsto_actualFellerBlockTest_zero_of_physicalUpper
          F₀ G₀ R hNull hc hk rank hRank ⟨v,hv⟩ hLower μ xp yp hxp hyp
          hUpper f hf θ T hTθ i s u (Eventually.of_forall fun j => ⟨ht j,hI j ω⟩) hU
  exact ⟨M,hBound,hDead⟩

include hPatch hδ hGap hXIn hPad hYIn in
/-- The positive-remaining-time backward mean through both physical and
collision deaths. Domination comes from the actual global scalar row
bounds on a compact positive remaining-time interval. -/
theorem actual_killed_block_mean
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hLife : τ =ᵐ[P] DualInterlacingClock.lifetime F δ)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let r (j : ℕ) (ω : Ω) := min T (κ j ω)
    let V (ω : Ω) := if (T : WithTop ℝ≥0) < τ ω then Q T (Z T ω) else 0
    Integrable V P ∧ (∫ ω, V ω ∂P) = Q 0 z₀ := by
  intro Q r V
  obtain ⟨M,hBound,hDead⟩ := actual_block_cutoff_bound_and_death F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
    hv hLower hUpper hNullY hδ0 hMono hLife μ rank hRank xp yp hxp hyp f hf θ T hTθ
  exact killed_test_mean_of_boundary_trace F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x δ outer inner S hPatch hδ hGap hXIn hPad hYIn
    hv hLower hUpper hcross hjoint μ rank xp yp hxp hyp f hf θ T hTθ hMono
    (fun _ => M) (integrable_const M) hDead hBound

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
