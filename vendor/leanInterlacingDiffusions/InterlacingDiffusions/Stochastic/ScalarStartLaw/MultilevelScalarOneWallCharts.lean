module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallCompactRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.RegularOneWallConstruction

/-! Common physical charts for the maximal reflecting diffusion under
(R) and (BC+), with natural-scale compact restart. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include R D hNull in
/-- A common chart family and the actual maximal solution at every
start in the original half-closed state space. -/
theorem exists_oneWallLifetimeKernelFamily_of_regular
    (hWall : wall ∈ closure I)
    (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall) :
    Nonempty (OneWallLifetimeKernelFamily a b E hB ℱ hBa hind) := by
  let A (n : ℕ) := (E.exists_twoRegularExtension_of_bcPlus R D n).some
  have hEx (n : ℕ) (x : Icc (E.lower n) (E.upper n)) :=
    exists_compactScalarOneWallSolution_of_regular_chart hB ℱ hBa hind (fun N _ => hNull N)
      (A n).regular isLower (E.lower n) (E.upper n) (E.lower_lt_upper n) (fun _ => x.val)
      stronglyMeasurable_const (fun _ => x.property)
  let C : OneWallLifetimeCharts a b E hB ℱ hBa hind := fun n x => (hEx n x).some.congrCoefficients
    (fun _ => x.property) _ _
      (fun _ hz => congrArg (fun d : ℝ => Real.sqrt (2*d)) ((A n).diffusion_eq hz)) (A n).drift_eq
  have hActual (x : ↑(insert wall I : Set ℝ)) :=
    exists_scalarOneWallLifetime_of_bcPlus_noYW hB ℱ hBa hind (fun N _ => hNull N)
      R isLower D hWall hSide x.property
  exact ⟨⟨C,fun x => (hActual x).choose,fun x => (hActual x).choose_spec.some⟩⟩

variable (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)

include R D in
/-- The actual physical chart laws agree up to each earlier chart's
cutoff. Only natural-scale uniqueness is used. -/
theorem oneWallLifetimeChart_consistent_of_regular
    (x : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, oneWallLifetimeChartClock C n x ω ≤ oneWallLifetimeChartClock C m x ω ∧
      ∀ t ≤ oneWallLifetimeChartClock C n x ω,
        oneWallLifetimeChartPath C n x t ω = oneWallLifetimeChartPath C m x t ω := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · have hy := E.chart_mono hnm hx
    let A := (E.exists_twoRegularExtension_of_bcPlus R D m).some
    have h := compactScalarOneWall_nested_consistency_of_regular_chart hnm A
      (C n ⟨x,hx⟩) (C m ⟨x,hy⟩) (fun _ => hx) (fun _ => hy)
    filter_upwards [h] with ω h
    simp only [oneWallLifetimeChartClock,dite_eq_left hx,dite_eq_left hy,oneWallLifetimeChartPath]
    exact ⟨h.1,fun t ht => (h.2 t ht).1⟩
  · apply Eventually.of_forall
    intro ω
    simp only [oneWallLifetimeChartClock,dite_eq_right hx,zero_le,true_and]
    intro t ht
    have he : t = 0 := le_antisymm ht zero_le
    subst t
    by_cases hy : x ∈ Icc (E.lower m) (E.upper m)
    · simp only [oneWallLifetimeChartPath,dite_eq_right hx,dite_eq_left hy,(C m ⟨x,hy⟩).initial]
    · simp only [oneWallLifetimeChartPath,dite_eq_right hx,dite_eq_right hy]

private theorem chartEventuallyOutside (E G : ScalarOneWallExhaustion I isLower wall)
    (n : ℕ) :
    ∃ m, n ≤ m ∧ if isLower then E.cutoff n ≤ G.cutoff m else G.cutoff m ≤ E.cutoff n := by
  obtain ⟨N,hN⟩ := G.covers (E.cutoff n) (E.cutoff_mem n)
  let m := max n N
  have hm := G.ordered N m (le_max_right _ _)
  refine ⟨m,le_max_left _ _,?_⟩
  cases isLower
  · exact hm.trans hN.le
  · exact hN.le.trans hm

include R D in
/-- The actual source lifetime and path are recovered by one common
exhaustion, even when the source witness uses a start-dependent exhaustion. -/
theorem oneWallLifetimeChart_recovers_source_of_regular
    {G : ScalarOneWallExhaustion I isLower wall} {x : ℝ}
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b G (fun _ => x)) :
    ∀ᵐ ω ∂P,
      ((⨆ n, (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0)) = F.lifetime ω) ∧
      ∀ n t, t ≤ oneWallLifetimeChartClock C n x ω →
        oneWallLifetimeChartPath C n x t ω = F.path t ω := by
  have h₁ (n : ℕ) : ∀ᵐ ω ∂P,
      (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0) ≤ F.lifetime ω ∧
      ∀ t ≤ oneWallLifetimeChartClock C n x ω,
        oneWallLifetimeChartPath C n x t ω = F.path t ω := by
    by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
    · obtain ⟨m,hm,hm'⟩ := chartEventuallyOutside E G n
      let A := (G.exists_twoRegularExtension_of_bcPlus R D m).some
      have h := compactScalarOneWall_cross_consistency_of_regular_chart hm hm' A
        (C n ⟨x,hx⟩) (F.compact m) (fun _ => hx) (F.initial_mem m)
      filter_upwards [h,F.path_push_prefix] with ω h hF
      simp only [oneWallLifetimeChartClock,dite_eq_left hx,oneWallLifetimeChartPath]
      exact ⟨(WithTop.coe_le_coe.mpr h.1).trans
        (le_iSup (fun j => (F.clock j ω : WithTop ℝ≥0)) m),
        fun t ht => ((h.2 t ht).1).trans ((hF m t (ht.trans h.1)).1.symm)⟩
    · apply Eventually.of_forall
      intro ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,WithTop.coe_zero,zero_le,true_and,
        oneWallLifetimeChartPath]
      intro t ht
      have ht' : t = 0 := le_antisymm ht zero_le
      simpa only [ht'] using (F.path_initial ω).symm
  have h₂ (m : ℕ) : ∀ᵐ ω ∂P, (F.clock m ω : WithTop ℝ≥0) ≤
      ⨆ n, (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0) := by
    obtain ⟨n,hn,hn'⟩ := chartEventuallyOutside G E m
    have hx : x ∈ Icc (E.lower n) (E.upper n) := by
      obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
      have h := F.initial_mem m ω₀
      cases isLower
      · exact ⟨hn'.trans h.1,h.2⟩
      · exact ⟨h.1,h.2.trans hn'⟩
    let A := (E.exists_twoRegularExtension_of_bcPlus R D n).some
    have h := compactScalarOneWall_cross_consistency_of_regular_chart hn hn' A
      (F.compact m) (C n ⟨x,hx⟩) (F.initial_mem m) (fun _ => hx)
    filter_upwards [h] with ω h
    apply le_trans _ (le_iSup (fun j => (oneWallLifetimeChartClock C j x ω : WithTop ℝ≥0)) n)
    simpa only [oneWallLifetimeChartClock,dite_eq_left hx,WithTop.coe_le_coe,
      InterlacingDiffusions.Stochastic.ScalarOneWallFamily.clock] using h.1
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr h₂] with ω h1 h2
  exact ⟨le_antisymm (iSup_le fun n => (h1 n).1) (iSup_le h2),fun n t ht => (h1 n).2 t ht⟩


end InterlacingDiffusions.Stochastic.ScalarStartLaw
