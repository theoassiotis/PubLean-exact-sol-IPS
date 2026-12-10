module

public import InterlacingDiffusions.Stochastic.RandomInitialReflectedLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialBlockLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedJoinedBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYJoinedBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerIntegratedBlockTest

/-! Apply the actual determinant Itô identity to random-initial compact
charts, using their literal common cutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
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
  {y : Ω → Fin (n+1) → ℝ} {cY : ℝ} {E : ScalarInteriorExhaustion I cY}
  (F : ∀ j i, RandomInitialInteriorPrefix P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
    (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices (Fin nx) (Fin (n+1))) (x : Fin nx → I)
  (outer inner : ScalarInteriorExhaustion I cY)
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
    ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun r => Real.sqrt (2*a r)) b
    (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w outer j) (upper F w outer j) (fun i _ => (x i).val))

set_option quotPrecheck false
local notation "κ" => clock F w x outer inner S
local notation "X" => rawX F w x outer S

include S in
/-- The actual compact-stage vector in the row order of the block. -/
def rawState (j : ℕ) (t : ℝ≥0) (ω : Ω) : (Fin nx ⊕ Fin (n+1)) → ℝ :=
  Sum.elim (X j t ω) (RandomInitialDualClock.raw F j t ω)

local notation "Z" => rawState B hB ℱ hBa hind F w x outer S

variable (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ j ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
  (hXIn : ∀ j i, (x i).val ∈ Ioo (inner.lower j) (inner.upper j))
  (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
  (hYIn : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))

include hy hY₀ hXIn hYIn in
theorem rawState_mem_inner (j : ℕ) (ω : Ω) (s : ℝ≥0) (hs : s ≤ κ j ω)
    (i : Fin nx ⊕ Fin (n+1)) : Z j s ω i ∈ Icc (inner.lower j) (inner.upper j) := by
  cases i with
  | inl i => exact rawX_mem_inner F w x outer inner S hy hY₀ hXIn j ω s hs i
  | inr i =>
      have ht := hs.trans (clock_le_wall F w x outer inner S j ω)
      have he := congrFun (RandomInitialDualClock.walls_eq_raw F j ω ht) i
      change RandomInitialDualClock.raw F j s ω i ∈ Icc (inner.lower j) (inner.upper j)
      rw [← he]
      exact Ioo_subset_Icc_self (hYIn j (RandomInitialDualClock.walls_bounds F j ω s (hy ω) (hY₀ j ω) i))



include hy hY₀ hXIn hPad hYIn in
/-- Conditional compact mean between deterministic times, on any event of
the earlier filtration, with the actual common cutoff applied to each time. -/
theorem actual_stopped_test_setIntegral_increment_zero_of_endpoint_regime
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤ ∨
      (scalarFellerLowerN a b I c k v = ⊤ ∧ scalarFellerUpperN a b I c k v = ⊤))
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
  let Ys := RandomInitialDualClock.equations F j
  have hYs (i : Fin (n+1)) : (Ys i).path = fun u ω => RandomInitialDualClock.raw F j u ω i :=
    RandomInitialDualClock.equations_path F j i
  let q := sensor F w x outer inner S j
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
  have hBoundsY (i : Fin (n+1)) : ∀ᵐ ω ∂P, cutoff ω ≤ RandomInitialDualClock.stageClock F j ω :=
    Eventually.of_forall fun ω => (min_le_right _ _).trans (clock_le_wall F w x outer inner S j ω)
  have hTr : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω,
      ((s : ℝ),Sum.elim (fun i => (Xs i).path s ω) (fun k => (Ys k).path s ω)) ∈ C := by
    apply Eventually.of_forall
    intro ω s hs
    have hI := rawState_mem_inner B hB ℱ hBa hind F w x outer inner S hy hY₀ hXIn hYIn
      j ω s (hs.trans (min_le_right _ _))
    refine ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hs.trans (min_le_left _ _))⟩,fun i _ => ?_⟩
    cases i with
    | inl i => exact hI (.inl i)
    | inr i => simpa only [Sum.elim_inr,hYs,rawState] using hI (.inr i)
  have hL : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = lower F w outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x outer inner S hy hY₀ hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).1 he
    exact ⟨l,by rw [hYs]; exact hl⟩
  have hU : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ∀ i, (Xs i).path s ω = upper F w outer j i ω s →
      ∃ l, (Xs i).path s ω = (Ys l).path s ω := by
    apply Eventually.of_forall
    intro ω s hs i he
    obtain ⟨l,_,hl⟩ := (contacts_are_dual F w x outer inner S hy hY₀ hXIn hPad
      j ω s (hs.trans (min_le_right _ _)) i).2 he
    exact ⟨l,by rw [hYs]; exact hl⟩
  rcases hUpper with hUpperSigma | ⟨hLowerN,hUpperN⟩
  · have h := actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero F₀ G₀ R hNull hc hk
      hv hLower hUpperSigma B hB ℱ hBa hind hcross hjoint (lower F w outer j) (upper F w outer j)
      (fun _ _ => H) (fun _ => RandomInitialDualClock.stageClock F j) Xs Ys
      cutoff hBoundsX hBoundsY μ rank xp yp hxp hyp θ f hf C hC hCU hTr hL hU
      q (sensor_adapted F w x outer inner S j) (Eventually.of_forall
        (sensor_continuous F w x outer inner S j)) H s t hst
      (Eventually.of_forall fun _ => le_rfl) A₀ hA₀
    simpa only [← NNReal.coe_min,actualFellerBlockTest,rawState,rawX,Xs,hYs] using! h
  · have h := actualFeller_joinedPrefix_integrated_block_closed_exit_setIntegral_increment_zero_of_both_primalN F₀ G₀ R hNull hc hk
      hv hLowerN hUpperN B hB ℱ hBa hind hcross hjoint (lower F w outer j) (upper F w outer j)
      (fun _ _ => H) (fun _ => RandomInitialDualClock.stageClock F j) Xs Ys
      cutoff hBoundsX hBoundsY μ rank xp yp hxp hyp θ f hf C hC hCU hTr hL hU
      q (sensor_adapted F w x outer inner S j) (Eventually.of_forall
        (sensor_continuous F w x outer inner S j)) H s t hst
      (Eventually.of_forall fun _ => le_rfl) A₀ hA₀
    simpa only [← NNReal.coe_min,actualFellerBlockTest,rawState,rawX,Xs,hYs] using! h

include hy hY₀ hXIn hPad hYIn in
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
    Integrable V P ∧ (∫ ω in A₀, V ω ∂P) = 0 :=
  actual_stopped_test_setIntegral_increment_zero_of_endpoint_regime F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x outer inner S hy hY₀ hXIn hPad hYIn
    hv hLower (Or.inl hUpper) hcross hjoint μ rank xp yp hxp hyp f hf θ s t hst hTθ A₀ hA₀ j

include hy hY₀ hXIn hPad hYIn in
/-- The exact killed backward mean for the random-initial charts. The
physical and collision classification is supplied by the chart lifetime. -/
theorem actual_killed_block_setIntegral_increment_zero_of_endpoint_regime
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤ ∨
      (scalarFellerLowerN a b I c k v = ⊤ ∧ scalarFellerUpperN a b I c k v = ⊤))
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (Zp : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin (n+1) → ℝ))
    (hPatch : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → Z j u ω = Sum.elim (Zp u ω).1 (Zp u ω).2)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hFace : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, ¬ (u : WithTop ℝ≥0) < lifetime F w x outer inner S ω →
      FellerBlockDeathFace a b I c k v (fun j => Z j (min u (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < lifetime F w x outer inner S ω then
      Q u (Sum.elim (Zp u ω).1 (Zp u ω).2) else 0
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  exact actualBlockTest_killed_setIntegral_increment_zero_of_traces_of_nonregular_ends F₀ G₀ R hNull hc hk
    hv hLower (hUpper.imp id And.right) μ rank hRank xp yp hxp hyp f hf θ Z κ _
    (fun u ω => Sum.elim (Zp u ω).1 (Zp u ω).2) s t hst hTθ A₀
    (Eventually.of_forall fun ω j u hu l =>
      inner.inside j (rawState_mem_inner B hB ℱ hBa hind F w x outer inner S hy hY₀ hXIn hYIn j ω u hu l))
    hPatch hMono (fun _ => rfl) hFace (fun j =>
      actual_stopped_test_setIntegral_increment_zero_of_endpoint_regime F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x
        outer inner S hy hY₀ hXIn hPad hYIn hv hLower hUpper hcross hjoint μ rank xp yp hxp hyp
        f hf θ s t hst hTθ A₀ hA₀ j)

include hy hY₀ hXIn hPad hYIn in
/-- The exact killed backward mean for the random-initial charts. The
physical and collision classification is supplied by the chart lifetime. -/
theorem actual_killed_block_setIntegral_increment_zero
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hcross : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B l t ω-B l s ω) P)
    (hjoint : ∀ i l, i ≠ l → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B l t ω-B l s ω)) inferInstance) (ℱ s) P)
    (μ : Measure A) [IsFiniteMeasure μ] (rank : Matrix (Fin nx) (Fin (n+1)) ℝ)
    (hRank : ∀ i j, rank i j ∈ Icc 0 1)
    (xp : A → Fin nx → I) (yp : A → Fin (n+1) → I)
    (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hTθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀)
    (Zp : ℝ≥0 → Ω → (Fin nx → ℝ) × (Fin (n+1) → ℝ))
    (hPatch : ∀ᵐ ω ∂P, ∀ j u, u ≤ κ j ω → Z j u ω = Sum.elim (Zp u ω).1 (Zp u ω).2)
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => κ j ω))
    (hFace : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P, ¬ (u : WithTop ℝ≥0) < lifetime F w x outer inner S ω →
      FellerBlockDeathFace a b I c k v (fun j => Z j (min u (κ j ω)) ω)) :
    let Q := actualFellerBlockTest F₀ G₀ R hNull hc hk μ rank xp yp f θ
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < lifetime F w x outer inner S ω then
      Q u (Sum.elim (Zp u ω).1 (Zp u ω).2) else 0
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 :=
  actual_killed_block_setIntegral_increment_zero_of_endpoint_regime F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind F w x outer inner S hy hY₀ hXIn hPad hYIn
    hv hLower (Or.inl hUpper) hcross hjoint μ rank hRank xp yp hxp hyp f hf θ s t hst hTθ A₀ hA₀
    Zp hPatch hMono hFace

end InterlacingDiffusions.Stochastic.RandomInitialTwoLevelCompactStage
