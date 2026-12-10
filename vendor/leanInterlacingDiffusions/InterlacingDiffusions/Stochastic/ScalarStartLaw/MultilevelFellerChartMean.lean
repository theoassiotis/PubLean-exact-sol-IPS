module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerChartControl
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularFellerMean
public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalFellerMean

/-! Stopped Feller estimates when a compact reflected upper row may retain
the opposite regular physical wall. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {I D : Set ℝ} {c : ℝ} {n : ℕ} {eL eU : Option ℝ}
  {G : MultilevelBuildRowGeometry I D c n eL eU}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
  (F : MultilevelBuildRowCompact P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b G w ξ Y)

variable (R : ScalarDiffusionRegularOn a b I)
    {k v p q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I) (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)

include G R hc hk hv hp hq hpq in
/-- At a tested artificial side the Lyapunov function is smooth on an
open neighbourhood of the physical domain and nonnegative there on
physical states, even when the other end reflects. -/
theorem feller_test_regular_on_domain
    (side : Bool) (hSide : if side then eL = none else eU = none) :
    ∃ U : Set ℝ, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 2 (fellerCutoffTest a b c k v p q side) U ∧
      ∀ z ∈ D, 0 ≤ fellerCutoffTest a b c k v p q side z := by
  have hOrd : ∀ a, eL = some a → a < p := fun a ha => G.left_endpoint a ha p hp
  have hOrd' : ∀ a, eU = some a → q < a := fun a ha => G.right_endpoint a ha q hq
  have hInt : ContDiffOn ℝ 2 (fellerCutoffTest a b c k v p q side) I := by
    obtain ⟨hL,hU⟩ := R.fellerLyapunov_contDiffOn hc hk hv (p := p) (q := q)
    cases side
    · exact hU
    · exact hL
  rcases eL.eq_none_or_eq_some with hEL | ⟨l,hEL⟩ <;>
    rcases eU.eq_none_or_eq_some with hEU | ⟨u,hEU⟩
  · have hDom : D ⊆ I := fun z hz => by simpa only [hEL,hEU,reduceCtorEq,or_false] using G.domain_cases z hz
    exact ⟨I,R.isOpen,hDom,hInt,fun z hz => fellerCutoffTest_nonneg R hc hk hv (hDom hz) side⟩
  · have hTrue : side = true := by cases side <;> simp_all
    subst side
    have hWall := hOrd' u hEU
    have hDom : D ⊆ insert u I := fun z hz => by
      rcases G.domain_cases z hz with h | h | h
      · exact Or.inr h
      · simp [hEL] at h
      · exact Or.inl (Option.some.inj (h.symm.trans hEU))
    obtain ⟨U,hU,hSub,hDiff⟩ := fellerCutoffTest_contDiffOn_regularWall_open
      (reflectLower := false) R hc hk hv hpq hWall
    exact ⟨U,hU,hDom.trans hSub,hDiff,fun z hz =>
      fellerCutoffTest_nonneg_on_regularWall_state (reflectLower := false) R hc hk hv hpq hWall (hDom hz)⟩
  · have hFalse : side = false := by cases side <;> simp_all
    subst side
    have hWall := hOrd l hEL
    have hDom : D ⊆ insert l I := fun z hz => by
      rcases G.domain_cases z hz with h | h | h
      · exact Or.inr h
      · exact Or.inl (Option.some.inj (h.symm.trans hEL))
      · simp [hEU] at h
    obtain ⟨U,hU,hSub,hDiff⟩ := fellerCutoffTest_contDiffOn_regularWall_open
      (reflectLower := true) R hc hk hv hpq hWall
    exact ⟨U,hU,hDom.trans hSub,hDiff,fun z hz =>
      fellerCutoffTest_nonneg_on_regularWall_state (reflectLower := true) R hc hk hv hpq hWall (hDom hz)⟩
  · cases side <;> simp_all

include F R hc hk hv hp hq hpq in
/-- The stopped generator estimate with the clipped initial values of
the actual compact equations. -/
theorem exists_feller_test_prefix_means
    (hLeft : ∀ e, eL = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (hRight : ∀ e, eU = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (side : Bool) (hSide : if side then eL = none else eU = none) (i : ι)
    (sensor : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ j, StronglyAdapted ℱ (sensor j))
    (hs : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => sensor j t ω))
    (T : ℕ → ℝ≥0)
    (hCap : ∀ j ω, boundedClosedExitTime (sensor j) (T j) ω ≤ F.clock j ω)
    (hClear : ∀ j, ∀ᵐ ω ∂P, 0 < boundedClosedExitTime (sensor j) (T j) ω →
      ∀ t ≤ boundedClosedExitTime (sensor j) (T j) ω,
      (F.path j t ω i = F.lower j i ω t ∨ F.path j t ω i = F.upper j i ω t) →
        if side then q < F.path j t ω i else F.path j t ω i < p) :
    let f := fellerCutoffTest a b c k v p q side
    let Z (j : ℕ) (ω : Ω) := F.path j (boundedClosedExitTime (sensor j) (T j) ω) ω i
    ∃ C : ℝ≥0, ∀ j, Integrable (fun ω => f (F.path j 0 ω i)) P ∧ Integrable (fun ω => f (Z j ω)) P ∧
      (∫ ω, f (Z j ω) ∂P) ≤ (∫ ω, f (F.path j 0 ω i) ∂P) + (C : ℝ) * (T j : ℝ) := by
  intro f Z
  let S := fun j => F.stagePrefix j i
  have hPath (j : ℕ) (t : ℝ≥0) (ω : Ω) : (S j).path t ω = F.path j t ω i := rfl
  have hDomain (j : ℕ) (t : ℝ≥0) (ω : Ω) :
      F.path j t ω i ∈ Icc (G.outerLower j) (G.outerUpper j) := (F.family j).domain i ω t
  obtain ⟨U,hU,hUD,hTest,_⟩ := feller_test_regular_on_domain (G := G) R hc hk hv hp hq hpq side hSide
  have hInitial (j : ℕ) : Integrable (fun ω => f (F.path j 0 ω i)) P := by
    have hSeg := (G.outer_mem j).trans hUD
    obtain ⟨g,hg,_,_,he⟩ := exists_scalar_C2_segment_extension hU hTest (G.outer_order j).le hSeg
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
    have hM0 := ((S j).adapted 0).mono (ℱ.le 0)
    have hI : Integrable (fun ω => g (F.path j 0 ω i)) P :=
      Integrable.of_bound (hg.continuous.comp_aestronglyMeasurable hM0.aestronglyMeasurable) M
        (Eventually.of_forall fun ω => hM _ (hDomain j 0 ω))
    exact hI.congr (Eventually.of_forall fun ω => (he _ (hDomain j 0 ω)).self_of_nhds)
  have hEval (j : ℕ) (ω : Ω) :
      min (T j) (boundedClosedExitTime (sensor j) (T j) ω) =
        boundedClosedExitTime (sensor j) (T j) ω :=
    min_eq_right (boundedClosedExitTime_le _ _ _)
  have hCut (j : ℕ) : ∀ᵐ ω ∂P,
      min (T j) (boundedClosedExitTime (sensor j) (T j) ω) ≤ F.clock j ω :=
    Eventually.of_forall fun ω => (hEval j ω).le.trans (hCap j ω)
  have hD (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ min (T j) (boundedClosedExitTime (sensor j) (T j) ω),
      (S j).path t ω ∈ Icc (G.outerLower j) (G.outerUpper j) :=
    Eventually.of_forall fun ω t _ => hDomain j t ω
  have hContact (j : ℕ) : ∀ᵐ ω ∂P, 0 < min (T j) (boundedClosedExitTime (sensor j) (T j) ω) →
      ∀ t ≤ min (T j) (boundedClosedExitTime (sensor j) (T j) ω),
      ((S j).path t ω = F.lower j i ω t ∨ (S j).path t ω = F.upper j i ω t) →
        if side then q < (S j).path t ω else (S j).path t ω < p := by
    simpa only [hEval, hPath] using hClear j
  have hi : ∀ j, ∀ᵐ ω ∂P, (S j).path 0 ω = F.path j 0 ω i :=
    fun _ => Eventually.of_forall fun _ => rfl
  have hMean : ∃ C : ℝ≥0, ∀ j, Integrable (fun ω => f (Z j ω)) P ∧
        (∫ ω, f (Z j ω) ∂P) ≤ (∫ ω, f (F.path j 0 ω i) ∂P) + (C : ℝ) * (T j : ℝ) := by
    rcases eL.eq_none_or_eq_some with heL | ⟨l,heL⟩ <;>
      rcases eU.eq_none_or_eq_some with heU | ⟨u,heU⟩
    · have hin : ∀ j, Icc (G.outerLower j) (G.outerUpper j) ⊆ I := by
        intro j
        simpa only [MultilevelBuildRowGeometry.outerLower,MultilevelBuildRowGeometry.outerUpper,
          heL,heU,Option.getD_none] using G.outer.inside j
      simpa only [hEval, hPath, f, Z] using exists_multilevel_random_fellerCutoffTest_mean S R
        hc hk hv hp hq hpq side G.outerLower G.outerUpper (fun j => (G.outer_order j).le) hin
        hi hInitial sensor ha hs T T (fun _ => le_rfl) hCut hD hContact
    · have he : side = true := by cases side <;> simp_all
      subst side
      obtain ⟨hw,hLimits⟩ := hRight u heU
      let E : ScalarOneWallExhaustion I false u :=
        ScalarOneWallExhaustion.ofInterior G.outer R.ordConnected hw (fun z hz => G.right_endpoint u heU z hz)
      have hL (j : ℕ) : E.lower j = G.outerLower j := by
        simp [E,ScalarOneWallExhaustion.lower,ScalarOneWallExhaustion.ofInterior,
          MultilevelBuildRowGeometry.outerLower,heL]
      have hU' (j : ℕ) : E.upper j = G.outerUpper j := by
        simp [E,ScalarOneWallExhaustion.upper,MultilevelBuildRowGeometry.outerUpper,heU]
      have hWall : q < u := G.right_endpoint u heU q hq
      simpa only [hEval, hPath, f, Z, Bool.not_false] using
        exists_random_fellerCutoffTest_mean_on_regularWall_charts S E R hLimits
          hc hk hv hp hq hpq hWall hi hInitial sensor ha hs T T (fun _ => le_rfl) hCut
          (fun j => by simpa only [hL,hU'] using hD j) hContact
    · have he : side = false := by cases side <;> simp_all
      subst side
      obtain ⟨hw,hLimits⟩ := hLeft l heL
      let E : ScalarOneWallExhaustion I true l :=
        ScalarOneWallExhaustion.ofInterior G.outer R.ordConnected hw (fun z hz => G.left_endpoint l heL z hz)
      have hL (j : ℕ) : E.lower j = G.outerLower j := by
        simp [E,ScalarOneWallExhaustion.lower,MultilevelBuildRowGeometry.outerLower,heL]
      have hU' (j : ℕ) : E.upper j = G.outerUpper j := by
        simp [E,ScalarOneWallExhaustion.upper,ScalarOneWallExhaustion.ofInterior,
          MultilevelBuildRowGeometry.outerUpper,heU]
      have hWall : l < p := G.left_endpoint l heL p hp
      simpa only [hEval, hPath, f, Z, Bool.not_true] using
        exists_random_fellerCutoffTest_mean_on_regularWall_charts S E R hLimits
          hc hk hv hp hq hpq hWall hi hInitial sensor ha hs T T (fun _ => le_rfl) hCut
          (fun j => by simpa only [hL,hU'] using hD j) hContact
    · cases side <;> simp_all
  obtain ⟨C,hC⟩ := hMean
  exact ⟨C,fun j => ⟨hInitial j,(hC j).1,(hC j).2⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact
