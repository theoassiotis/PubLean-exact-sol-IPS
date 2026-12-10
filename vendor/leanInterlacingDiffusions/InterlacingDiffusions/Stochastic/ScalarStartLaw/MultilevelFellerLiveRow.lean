module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerChartMean

/-! No upper coordinate can reach an inaccessible endpoint before its
supplied, already live lower row exits the current clearance strip. -/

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

private theorem exists_clearance_pair (R : ScalarDiffusionRegularOn a b I)
    (j : ℕ) (side : Bool) :
    ∃ p q : ℝ, p ∈ I ∧ q ∈ I ∧ p < q ∧
      (if side then q < G.lower.charts.lower j else G.lower.charts.upper j < p) := by
  let E := G.lower.charts
  have he := ((E.lower_initial j).trans (E.upper_initial j)).le
  cases side
  · have hu := E.inside j (show E.upper j ∈ Icc (E.lower j) (E.upper j) from ⟨he,le_rfl⟩)
    obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hu
    exact ⟨(2*E.upper j+u)/3,(E.upper j+2*u)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,by change E.upper j < _; linarith⟩
  · have hl := E.inside j (show E.lower j ∈ Icc (E.lower j) (E.upper j) from ⟨le_rfl,he⟩)
    obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hl
    exact ⟨(2*l+E.lower j)/3,(l+2*E.lower j)/3,
      hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,by linarith,by change _ < E.lower j; linarith⟩

include F in
private theorem before_clearance_contact
    {j k : ℕ} {i : ι} {ω : Ω} {t : ℝ≥0} (hClock : 0 < F.clock k ω)
    (hLower : 0 < F.lowerClock j ω) (ht : t ≤ F.clock k ω) (htj : t ≤ F.lowerClock j ω)
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (side : Bool)
    (hSide : if side then eL = none else eU = none)
    (hClear : if side then q < G.lower.charts.lower j else G.lower.charts.upper j < p)
    (hWall : F.path k t ω i = F.lower k i ω t ∨ F.path k t ω i = F.upper k i ω t) :
    if side then q < F.path k t ω i else F.path k t ω i < p := by
  have hy (r : Fin (n+1)) : F.Z t ω r ∈ Icc (G.lower.charts.lower j) (G.lower.charts.upper j) := by
    rw [← G.lower.frozen_eq F.Z j ω hLower htj]
    exact (G.lower.frozen_mem F.Z F.Z_continuous F.Z_order j ω t).2 r
  have h : (∃ r, F.path k t ω i = F.Z t ω r) ∨
      (∃ e, eL = some e ∧ F.path k t ω i = e) ∨
      (∃ e, eU = some e ∧ F.path k t ω i = e) := by
    rcases hWall with hl | hu
    · rcases F.lower_contact_of_eq k i ω hClock t ht hl with ⟨r,_,hr⟩ | ⟨e,_,he,hr⟩
      · exact Or.inl ⟨r,hr⟩
      · exact Or.inr (Or.inl ⟨e,he,hr⟩)
    · rcases F.upper_contact_of_eq k i ω hClock t ht hu with ⟨r,_,hr⟩ | ⟨e,_,he,hr⟩
      · exact Or.inl ⟨r,hr⟩
      · exact Or.inr (Or.inr ⟨e,he,hr⟩)
  rcases h with ⟨r,hr⟩ | ⟨e,he,hr⟩ | ⟨e,he,hr⟩
  · rw [hr]
    cases side
    · exact (hy r).2.trans_lt hClear
    · exact hClear.trans_le (hy r).1
  · cases side
    · exact hr.trans_lt (G.left_endpoint e he p hp)
    · simp [he] at hSide
  · cases side
    · simp [he] at hSide
    · exact (G.right_endpoint e he q hq).trans_eq hr.symm

include F in
private theorem exists_localized_feller_mean
    (R : ScalarDiffusionRegularOn a b I) {k v p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I) (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (hLeft : ∀ e, eL = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (hRight : ∀ e, eU = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (j : ℕ) (i : ι) (side : Bool) (hSide : if side then eL = none else eU = none)
    (hClear : if side then q < G.lower.charts.lower j else G.lower.charts.upper j < p) :
    let A := {ω | 0 < F.clock j ω}
    let f := fellerCutoffTest a b c k v p q side
    let Z (m : ℕ) (ω : Ω) := F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i
    ∃ M : ℝ, ∀ m, Integrable (A.indicator (fun ω => f (Z m ω))) P ∧
      (∫ ω, A.indicator (fun ω => f (Z m ω)) ω ∂P) ≤ M := by
  intro A f Z
  let r (m : ℕ) (t : ℝ≥0) (ω : Ω) := min (F.jointSensor m t ω) (F.q j t ω)
  let qA (m : ℕ) := multilevelInitialEventSensor A (r m)
  let T (m : ℕ) := min (scalarInteriorHorizon m) (scalarInteriorHorizon j)
  let ρ (m : ℕ) := boundedClosedExitTime (qA m) (T m)
  have hA : MeasurableSet[ℱ 0] A := F.clock_pos_event j
  have hAm : MeasurableSet A := ℱ.le 0 A hA
  have hqa (m : ℕ) : StronglyAdapted ℱ (qA m) :=
    multilevelInitialEventSensor_adapted ℱ hA fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((F.jointSensor_adapted m t).prodMk (F.q_adapted j t))
  have hqc (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => qA m t ω) :=
    Eventually.of_forall fun ω => multilevelInitialEventSensor_continuous
      ((F.jointSensor_continuous m ω).min (F.q_continuous j ω))
  have hEval (m : ℕ) (ω : Ω) : ρ m ω = A.indicator (fun v => min (F.clock m v) (F.lowerClock j v)) ω := by
    rw [show ρ m ω = _ from multilevelInitialEventSensor_exit A (r m) (T m) ω]
    by_cases hm : ω ∈ A
    · simp only [indicator_of_mem hm, F.clock_eq m]
      exact boundedClosedExitTime_min_sensor_horizon (F.jointSensor m) (F.q j) _ _ ω
    · simp only [indicator_of_notMem hm]
  have hCut (m : ℕ) (ω : Ω) : ρ m ω ≤ F.clock m ω := by
    rw [hEval]
    by_cases hm : ω ∈ A
    · rw [indicator_of_mem hm]
      exact min_le_left _ _
    · rw [indicator_of_notMem hm]
      exact bot_le
  have hWall (m : ℕ) : ∀ᵐ ω ∂P, 0 < ρ m ω → ∀ t ≤ ρ m ω,
      (F.path m t ω i = F.lower m i ω t ∨ F.path m t ω i = F.upper m i ω t) →
        if side then q < F.path m t ω i else F.path m t ω i < p := by
    apply Eventually.of_forall
    intro ω h t ht hw
    have hω : ω ∈ A := by
      by_contra hn
      rw [hEval,indicator_of_notMem hn] at h
      exact (lt_irrefl (0 : ℝ≥0)) h
    have hT : t ≤ F.lowerClock j ω := by
      rw [hEval,indicator_of_mem hω] at ht
      exact ht.trans (min_le_right _ _)
    exact F.before_clearance_contact (h.trans_le (hCut m ω))
      (hω.trans_le (F.clock_le_lower j ω)) (ht.trans (hCut m ω)) hT hp hq side hSide hClear hw
  obtain ⟨C,hC⟩ := F.exists_feller_test_prefix_means R hc hk hv hp hq hpq
    hLeft hRight side hSide i qA hqa hqc T hCut hWall
  obtain ⟨U,_,hUD,hTest,_⟩ := feller_test_regular_on_domain (G := G) R hc hk hv hp hq hpq side hSide
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hTest.continuousOn.mono ((G.outer_mem j).trans hUD))
  refine ⟨max M 0 + (C : ℝ)*(scalarInteriorHorizon j : ℝ),?_⟩
  intro m
  have hOff : ∀ ω, ω ∉ A → f (F.path m (ρ m ω) ω i) = f (F.path m 0 ω i) := by
    intro ω h
    rw [hEval,indicator_of_notMem h]
  obtain ⟨hInt,hMean⟩ := multilevel_initialEvent_mean_le hAm (hC m).2.1 (hC m).1
    (Eventually.of_forall hOff) ((C : ℝ)*(T m : ℝ)) (hC m).2.2
  have he : A.indicator (fun ω => f (F.path m (ρ m ω) ω i)) = A.indicator (fun ω => f (Z m ω)) := by
    ext ω
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h, hEval, Z]
    · simp only [indicator_of_notMem h]
  rw [he] at hInt hMean
  refine ⟨hInt,hMean.trans (add_le_add ?_ ?_)⟩
  · have hB : A.indicator (fun ω => f (F.path m 0 ω i)) ≤ᵐ[P] fun _ => max M 0 := by
      filter_upwards [F.ae_initial_mem_outer_of_positive_clock j] with ω hb
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (le_abs_self _).trans ((hM _ (hb h m i)).trans (le_max_left _ _))
      · rw [indicator_of_notMem h]
        exact le_max_right _ _
    have hm := integral_mono_ae ((hC m).1.indicator hAm) (integrable_const (max M 0)) hB
    rwa [integral_const,probReal_univ,one_smul] at hm
  · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) C.coe_nonneg

include F in
/-- An already live interior lower row gives an infinite lifetime for
the original upper construction. The only endpoints tested for
nonarrival are the artificial sides. -/
theorem ae_lifetime_eq_top_of_feller
    (R : ScalarDiffusionRegularOn a b I) {k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hLeft : ∀ e, eL = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (hRight : ∀ e, eU = some e → e ∈ closure I ∧ ScalarRegularEndpointLimits a b I e)
    (hSigmaL : eL = none → scalarFellerLowerSigma a b I c k v = ⊤)
    (hSigmaU : eU = none → scalarFellerUpperSigma a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, (⨆ m, (F.clock m ω : WithTop ℝ≥0)) = ⊤ := by
  classical
  let Sides := {s : Bool // if s then eL = none else eU = none}
  let Idx := ι × Sides
  haveI : Fintype Sides := Fintype.ofFinite _
  haveI : Fintype Idx := inferInstanceAs (Fintype (ι × Sides))
  let side (i : Idx) : Bool := i.2.val
  choose p q hp hq hpq hClear using fun (j : ℕ) (i : Idx) => exists_clearance_pair (G := G) R j (side i)
  let A (j : ℕ) : Set Ω := {ω | 0 < F.clock j ω}
  let f (j : ℕ) (i : Idx) := fellerCutoffTest a b c k v (p j i) (q j i) (side i)
  let Z (j : ℕ) (i : Idx) (m : ℕ) (ω : Ω) := F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i.1
  let d (j : ℕ) (i : Idx) (m : ℕ) := f j i (fellerCutoffEnd G.inner (side i) m)
  let W (j : ℕ) (i : Idx) (m : ℕ) := (A j).indicator fun ω => f j i (Z j i m ω)
  apply ae_multilevel_lifetime_eq_top_of_localized_feller A W d F.clock F.lowerClock
    F.ae_exists_positive_clock_and_lowerClock_gt
  · intro j i
    exact F.exists_localized_feller_mean R hc hk hv (hp j i) (hq j i) (hpq j i)
      hLeft hRight j i.1 (side i) i.2.property (hClear j i)
  · intro j i m
    obtain ⟨_,_,_,_,hPos⟩ := feller_test_regular_on_domain (G := G) R hc hk hv (hp j i) (hq j i)
      (hpq j i) (side i) i.2.property
    apply Eventually.of_forall
    intro ω
    by_cases hω : ω ∈ A j
    · rw [show W j i m ω = f j i (Z j i m ω) from indicator_of_mem hω _]
      exact hPos _ (G.outer_mem m ((F.family m).domain i.1 ω _))
    · rw [show W j i m ω = 0 from indicator_of_notMem hω _]
      exact le_rfl
  · intro j i
    refine fellerCutoffTest_tendsto G.inner R hc hk hv (hp j i) (hq j i) (hpq j i) (side i) ?_
    have h := i.2.property
    change (if side i then eL = none else eU = none) at h
    cases hs : side i
    · exact hSigmaU (by simpa only [hs,Bool.false_eq_true,ite_false] using h)
    · exact hSigmaL (by simpa only [hs,ite_true] using h)
  · intro j
    filter_upwards [F.ae_eventually_artificial_hit_of_early j] with ω h hA hEarly
    filter_upwards [h hA hEarly] with m hm
    obtain ⟨i,hi⟩ := hm
    have hMin := min_eq_left (hEarly m).le
    rcases hi with ⟨he,hx⟩ | ⟨he,hx⟩
    · let ix : Idx := ⟨i,⟨true,he⟩⟩
      refine ⟨ix,?_⟩
      change _ ≤ (A j).indicator (fun v => f j ix (Z j ix m v)) ω
      rw [indicator_of_mem hA]
      change f j ix (G.inner.lower m) ≤ f j ix (F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i)
      rw [hMin,hx]
    · let ix : Idx := ⟨i,⟨false,he⟩⟩
      refine ⟨ix,?_⟩
      change _ ≤ (A j).indicator (fun v => f j ix (Z j ix m v)) ω
      rw [indicator_of_mem hA]
      change f j ix (G.inner.upper m) ≤ f j ix (F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i)
      rw [hMin,hx]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact
