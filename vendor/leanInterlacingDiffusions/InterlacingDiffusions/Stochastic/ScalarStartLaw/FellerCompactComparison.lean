module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedLimit

/-! Same-basis comparisons for the reflected and fully absorbed compact
approximations, with every actual stopped scalar observation retained. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

namespace ScalarCompactReflectedScaleFamily

variable {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

/-- The compact reflected path itself agrees with the same-basis
unreflected driver up to first wall contact. -/
theorem reflectedPath_agrees_with_regular_compact_prefix
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {T : ℝ≥0} (hT : 0 < T)
    (V : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b l u x T)
    (D : ℝ≥0) (hD : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (D : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t ≤ scalarInteriorExit V.path l u T ω, F.path t ω = V.path t ω := by
  let β := scalarInteriorExit V.path l u T
  have hlu := hlx.trans hxu
  filter_upwards [F.mixedPath_agrees_with_regular_compact_prefix R hc hAl hlx hxu huC hseg
    hnull hT V D hD true, F.mixedClock_eq_source_exit R hc hAl hlu huC hseg true]
    with ω hAgree hClock t ht
  have hβT : β ω ≤ T := boundedClosedExitTime_le _ _ _
  have hαmin : scalarInteriorExit F.path l u T ω =
      min (compactScalarOneWallExit false l u F.path T ω)
        (compactScalarOneWallExit true l u F.path T ω) := by
    change boundedClosedExitTime (fun t ω =>
      min (halfLineSensor true l F.path t ω) (halfLineSensor false u F.path t ω)) T ω =
      min (boundedClosedExitTime (halfLineSensor true l F.path) T ω)
        (boundedClosedExitTime (halfLineSensor false u F.path) T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon
      (halfLineSensor true l F.path) (halfLineSensor false u F.path) T T ω
  have hbρ : β ω ≤ F.mixedClock true T ω := by
    change scalarInteriorExit V.path l u T ω ≤ F.mixedClock true T ω
    rw [← hAgree.1, hαmin, hClock T]
    exact min_le_right _ _
  have hEq := hAgree.2 t ht
  rw [mixedPath, F.mixedClock_prefix true (ht.trans hβT) ω, min_eq_left (ht.trans hbρ)] at hEq
  exact hEq

end ScalarCompactReflectedScaleFamily

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

private theorem exists_cofinal_prefix_reindexed
    (x : I) {n : ℕ} (hn : startingStage E x ≤ n) :
    let K := F.interior x
    ∃ V : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2 * a y)) b
      (E.lower n) (E.upper n) x.val (scalarInteriorHorizon n),
      V.path = (K.prefix_data n).path ∧ V.noise = (K.prefix_data n).noise ∧
      scalarInteriorExit V.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) = K.clock n := by
  let K := F.interior x
  let U := K.prefix_data n
  have hLow : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).lower n =
      E.lower n := congrArg E.lower (max_eq_left hn)
  have hHigh : (exhaustionAtStart E (startingStage E x) (mem_startingStage E x)).upper n =
      E.upper n := congrArg E.upper (max_eq_left hn)
  generalize hL : E.lower n = ell at hLow ⊢
  generalize hU : E.upper n = up at hHigh ⊢
  rw [← hLow, ← hHigh]
  exact ⟨U, rfl, rfl, rfl⟩

/-- The real reflected observation equals the actual compact observation
at every time through the same physical compact clock. -/
theorem reflectedPath_eq_actual_compactAbsorbedObservation_before_clock
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {n : ℕ} (hn : startingStage E x ≤ n)
    {A C : ℝ} (hAl : A < E.lower n) (huC : E.upper n < C) (hSeg : Icc A C ⊆ I)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A
      (E.lower n) x.val (E.upper n) C c) (t : ℝ≥0) :
    let K := F.interior x
    ∀ᵐ ω ∂P, t ≤ K.clock n ω → G.path t ω = K.compactAbsorbedObservation n t ω := by
  let K := F.interior x
  obtain ⟨V,hPath,hNoise,hClock⟩ := F.exists_cofinal_prefix_reindexed x hn
  have hBound : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (K.noise_cap n : ℝ) := by
    rw [hNoise]
    exact K.noise_bound n
  have hx := stage_inside hn (mem_startingStage E x)
  have hAgree := G.reflectedPath_agrees_with_regular_compact_prefix R hc hAl hx.1 hx.2 huC hSeg
      hnull (scalarInteriorHorizon_pos n) V (K.noise_cap n) hBound
  rw [hClock, hPath] at hAgree
  filter_upwards [hAgree] with ω hAgree ht
  rw [ScalarInteriorFamily.compactAbsorbedObservation, min_eq_right ht]
  exact hAgree t ht

/-- A cofinal stage's conservative absorbing path agrees with the
start-specific stopped observation even when the clock precedes the
observation. Both retain the genuine compact exit value. -/
theorem absorbingPath_eq_actual_compactAbsorbedObservation
    (R : ScalarDiffusionRegularOn a b I) (x : I) {n : ℕ} (hn : startingStage E x ≤ n)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (E.lower n) (E.upper n) x.val)
    (t : ℝ≥0) (ht : t ≤ scalarInteriorHorizon n) :
    ∀ᵐ ω ∂P, G.path t ω = (F.interior x).compactAbsorbedObservation n t ω := by
  let K := F.interior x
  obtain ⟨V,hPath,hNoise,hClock⟩ := F.exists_cofinal_prefix_reindexed x hn
  have hBound : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (K.noise_cap n : ℝ) := by
    rw [hNoise]
    exact K.noise_bound n
  have hx := stage_inside hn (mem_startingStage E x)
  have hAgree := ScalarStoppedPrefixSDE.pathwise_unique_of_regular hB ℱ hBa hind
    R hx.1 hx.2 (E.inside n) (scalarInteriorHorizon_pos n) (G.prefix_data n) V
    (G.noise_cap n) (K.noise_cap n) (G.noise_bound n) hBound
  rw [hClock, hPath] at hAgree
  filter_upwards [G.path_prefix R hx.1 hx.2 (E.inside n), hAgree] with ω hG hagree
  rw [← hG n t ht]
  change (G.prefix_data n).path (min t (G.clock n ω)) ω =
    (K.prefix_data n).path (min (K.clock n ω) t) ω
  have he : G.clock n ω = K.clock n ω := hagree.1
  rw [← he, min_comm]
  have hTime : min (G.clock n ω) t ≤ G.clock n ω := min_le_left _ _
  exact hagree.2 _ hTime

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
