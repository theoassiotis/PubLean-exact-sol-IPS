module

public import InterlacingDiffusions.Stochastic.TwoLevelCompactStageLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedJoinedBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest

/-! Apply the actual fused determinant Itô mean to the constructed
compact X/Y stage and its own cutoff. -/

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

include S in
/-- The actual compact-stage vector in the row order of the block. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : (Fin nx ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (X j t ω) (DualInterlacingClock.raw F j t ω)

local notation "Z" => rawState B hB ℱ hBa hind F w x δ outer S

variable (hδ : ∀ j, 0 < δ j)
  (hGap : ∀ j (i : Fin n), 2*δ j ≤ y i.succ-y i.castSucc)
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j i, Icc ((E i).lower j) ((E i).upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hδ hGap hXIn hYIn in
theorem rawState_mem_inner (j : ℕ) (ω : Ω) (s : ℝ≥0) (hs : s ≤ κ j ω)
    (i : Fin nx ⊕ Fin (n+1)) : Z j s ω i ∈ Icc (inner.lower j) (inner.upper j) := by
  cases i with
  | inl i => exact rawX_mem_inner F w x δ outer inner S hδ hGap hXIn j ω s hs i
  | inr i =>
      have ht := hs.trans (clock_le_wall F w x δ outer inner S j ω)
      have he := congrFun (DualInterlacingClock.walls_eq_raw F (δ j) j ω ht) i
      change DualInterlacingClock.raw F j s ω i ∈ Icc (inner.lower j) (inner.upper j)
      rw [← he]
      exact Ioo_subset_Icc_self (hYIn j i (DualInterlacingClock.walls_bounds F (δ j) j ω s i))

include hδ hGap hXIn hPad hYIn in
/-- Conditional compact mean between deterministic times, on any event of
the earlier filtration, with the actual common cutoff applied to each time. -/
theorem actual_stopped_test_setIntegral_increment_zero
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (j : ℕ) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let ρ (u : ℝ≥0) (ω : Ω) := min u (κ j ω)
    let V (ω : Ω) := Q (ρ t ω) (Z j (ρ t ω) ω) - Q (ρ s ω) (Z j (ρ s ω) ω)
    Integrable V P ∧ (∫ ω in A₀, V ω ∂P) = 0 := by
  let H := scalarInteriorHorizon j
  let Xs := (S j).equation
  let Ys := DualInterlacingClock.equations F (δ j) j
  let q := sensor F w x δ outer inner S j
  let J := Icc (inner.lower j) (inner.upper j)
  let C := Icc 0 (t : ℝ) ×ˢ pi univ (fun _ : Fin nx ⊕ Fin (n+1) => J)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hCU : C ⊆ C12IntegratedBlock.domain (fun _ => Ioi (0 : ℝ) ×ˢ I) θ := by
    intro z hz
    have hTime : 0 < θ-z.1 := sub_pos.mpr (hz.1.2.trans_lt hTθ)
    exact ⟨hTime,fun i => ⟨hTime,inner.inside j (hz.2 i (mem_univ _))⟩⟩
  let cutoff (ω : Ω) := min t (κ j ω)
  have hκ (ω : Ω) : κ j ω ≤ H := boundedClosedExitTime_le q H ω
  have hBoundsX (i : Fin nx) : ∀ᵐ ω ∂P, cutoff ω ≤ H :=
    Eventually.of_forall fun ω => (min_le_right _ _).trans (hκ ω)
  have hBoundsY (i : Fin (n+1)) : ∀ᵐ ω ∂P, cutoff ω ≤ DualInterlacingClock.stageClock F (δ j) j ω :=
    Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_wall F w x δ outer inner S j ω)
  have hTr : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ((s : ℝ),Z j s ω) ∈ C := by
    apply Eventually.of_forall
    intro ω s hs
    exact ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hs.trans (min_le_left _ _))⟩,fun i _ =>
      rawState_mem_inner B hB ℱ hBa hind F w x δ outer inner S hδ hGap hXIn hYIn
        j ω s (hs.trans (min_le_right _ _)) i⟩
  have hL : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = lower F w δ outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x δ outer inner S hδ hGap hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).1 he
    exact ⟨l,hl⟩
  have hU : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = upper F w δ outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x δ outer inner S hδ hGap hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).2 he
    exact ⟨l,hl⟩
  have h := actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero F₀ G₀ R hNull hc hk
    hv hLower hUpper B hB ℱ hBa hind hcross hjoint (lower F w δ outer j) (upper F w δ outer j)
    (fun _ _ => H) (fun _ => DualInterlacingClock.stageClock F (δ j) j) Xs Ys
    cutoff hBoundsX hBoundsY μ rank xp yp hxp hyp θ f hf C hC hCU hTr hL hU
    q (sensor_adapted F w x δ outer inner S j) (Eventually.of_forall
      (sensor_continuous F w x δ outer inner S j)) H s t hst
    (Eventually.of_forall fun _ => le_rfl) A₀ hA₀
  simpa only [← NNReal.coe_min,actualFellerBlockTest,rawState,rawX,Xs,Ys,
    DualInterlacingClock.equations_path] using! h


include hδ hGap hXIn hPad hYIn in
/-- The exact compact test mean at the minimum of a fixed observation
time and the genuine common X/Y cutoff. -/
theorem actual_stopped_test_mean
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (j : ℕ) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let τ (ω : Ω) := min T (κ j ω)
    Integrable (fun ω => Q (τ ω) (Z j (τ ω) ω) - Q 0 (Z j 0 ω)) P ∧
      (∫ ω, Q (τ ω) (Z j (τ ω) ω) - Q 0 (Z j 0 ω) ∂P) = 0 := by
  have h := actual_stopped_test_setIntegral_increment_zero F₀ G₀ R hNull hc hk B hB ℱ hBa hind
    F w x δ outer inner S hδ hGap hXIn hPad hYIn hv hLower hUpper hcross hjoint μ rank xp yp
    hxp hyp f hf θ 0 T bot_le hTθ univ MeasurableSet.univ j
  have hZero (ω : Ω) : min (0 : ℝ≥0) (κ j ω) = 0 := min_eq_left bot_le
  simpa only [hZero,NNReal.coe_zero,Measure.restrict_univ] using h

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
