module

public import InterlacingDiffusions.Stochastic.OneWallAbsorbedLaw
public import InterlacingDiffusions.Stochastic.OneWallRegularChartConsistency
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSourceSDER
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Same-basis agreement with the finite-chart mixed CDF paths. The genuine
regular wall is retained, while the opposite compact wall is absorbing. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall x : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E (fun _ => x))

/-- The same compact CDF process has the actual one-wall path and its
opposite-cutoff absorption on the original Brownian basis. -/
theorem mixedPath_eq_compactAbsorbedObservation_of_regular_chart
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (n : ℕ) (A : ScalarTwoRegularExtension a b (E.lower n) (E.upper n))
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind A.diffusion A.drift univ
      (E.lower n - 1) (E.lower n) x (E.upper n) (E.upper n + 1) ((E.lower n + E.upper n) / 2)) :
    ∀ᵐ ω ∂P, G.mixedClock isLower (scalarInteriorHorizon n) ω = F.clock n ω ∧
      (∀ t ≤ F.clock n ω, G.path t ω = F.path t ω) ∧
      ∀ t ≤ scalarInteriorHorizon n, G.mixedPath isLower t ω = F.compactAbsorbedObservation n t ω := by
  let l := E.lower n
  let u := E.upper n
  let T := scalarInteriorHorizon n
  let κ := F.clock n
  let τ := G.mixedClock isLower T
  let w : Ω → C(ℝ≥0, ℝ) := scalarConstantWall wall
  have hWeq : compactScalarOneWall isLower l u = w := by cases isLower <;> rfl
  have hw : wall ∈ Icc l u := by
    cases isLower
    · exact ⟨(E.lower_lt_upper n).le,le_rfl⟩
    · exact ⟨le_rfl,(E.lower_lt_upper n).le⟩
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact n).path ω t
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  have hlu : l < u := E.lower_lt_upper n
  have h₀ := G.path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
  obtain ⟨S,hS,_⟩ : ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * A.diffusion z)) A.drift isLower w τ,
      S.path = G.path ∧ ∀ ω t, t ≤ τ ω → S.path t ω = G.mixedPath isLower t ω := by
    rw [← hWeq]
    exact G.exists_mixed_source_oneWallPrefixEquation A.regular (mem_univ _)
      hAl hlu huC (subset_univ _) hnull isLower T
  have hRange : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ Icc l u := by
    rw [hS]
    exact h₀.mono fun _ h => h.2
  obtain ⟨V₀,hV₀,_⟩ : ∃ V : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower w κ, V.path = X ∧ V.push = (F.compact n).push := by
    rw [← hWeq]
    exact (F.compact n).prefix_equation T
  have hVRange : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, V₀.path t ω ∈ Icc l u := by
    rw [hV₀]
    filter_upwards [F.path_mem_prefix,F.path_push_prefix] with ω hm hp t ht
    change (F.compact n).path ω t ∈ Icc l u
    rw [← (hp n t ht).1]
    exact hm n t ht
  let V := V₀.congrCoefficients (fun z => Real.sqrt (2 * A.diffusion z)) A.drift
    (hVRange.mono fun _ h t ht => congrArg (fun f : ℝ => Real.sqrt (2 * f)) (A.diffusion_eq (h t ht)).symm)
    (hVRange.mono fun _ h t ht => (A.drift_eq (h t ht)).symm)
  have hV : V.path = X := hV₀
  let q := halfLineSensor (!isLower) (E.cutoff n) G.path
  let r := halfLineSensor (!isLower) (E.cutoff n) X
  let z := fun t ω => min (q t ω) (r t ω)
  let η := boundedClosedExitTime z T
  have hraw : ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime q T ω := by
    have h := G.mixedClock_eq_source_exit A.regular (mem_univ _) hAl hlu huC (subset_univ _) isLower
    filter_upwards [h] with ω hw
    simpa only [τ, q,compactScalarOneWallExit,E.artificial_cutoff,halfLineExitClock] using hw T
  have hraw' : κ = boundedClosedExitTime r T := scalarOneWallClock_eq_closedExit E n X
  have hη : ∀ᵐ ω ∂P, η ω = min (τ ω) (κ ω) := by
    filter_upwards [hraw] with ω he
    rw [he,hraw']
    simpa only [η,z,min_self] using boundedClosedExitTime_min_sensor_horizon q r T T ω
  have hηS : ∀ᵐ ω ∂P, η ω ≤ τ ω := hη.mono fun _ he => he.trans_le (min_le_left _ _)
  have hηV : ∀ᵐ ω ∂P, η ω ≤ κ ω := hη.mono fun _ he => he.trans_le (min_le_right _ _)
  have hrC (ω : Ω) : Continuous (r · ω) :=
    halfLineSensor_continuous (!isLower) (E.cutoff n) X ω ((F.compact n).path ω).continuous
  have hqC : ∀ᵐ ω ∂P, Continuous (q · ω) := h₀.mono fun ω h =>
    halfLineSensor_continuous (!isLower) (E.cutoff n) G.path ω h.1
  have hzC : ∀ᵐ ω ∂P, Continuous (z · ω) := hqC.mono fun ω h => h.min (hrC ω)
  have hza : StronglyAdapted ℱ z := by
    have hqa : StronglyAdapted ℱ q := halfLineSensor_stronglyAdapted G.path_adapted _ _
    have hra : StronglyAdapted ℱ r := halfLineSensor_stronglyAdapted (F.compact n).adapted _ _
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hSdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, S.path t ω ∈ Icc l u :=
    hRange.mono fun _ h t _ => h t
  have hVdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, V.path t ω ∈ Icc l u := by
    filter_upwards [hVRange,hηV] with ω hRange hη t ht
    exact hRange t (ht.trans hη)
  have hInit : S.path 0 =ᵐ[P] V.path 0 := by
    rw [hS,hV]
    exact Eventually.of_forall fun ω =>
      (G.path_initial A.regular (mem_univ _) (subset_univ _)
        (Icc_subset_Icc hAl.le huC.le (F.initial_mem n ω)) ω).trans ((F.compact n).initial ω).symm
  have hAgree := S.path_push_consistent_of_regular_chart V A.regular hw z T hza hzC
    hηS hηV hSdom hVdom hInit
  filter_upwards [hAgree,hraw,hη,hqC,F.path_push_prefix] with ω hAgree hraw hη hqC hPrefix
  have hEq (t : ℝ≥0) (ht : t ≤ min (τ ω) (κ ω)) : G.path t ω = X t ω := by
    have ht' : t ≤ η ω := hη.symm ▸ ht
    simpa only [hS,hV] using (hAgree t ht').1
  have hClock : τ ω = κ ω := by
    rw [hraw,hraw']
    apply scalar_closedExit_eq_of_shared_prefix q r T ω hqC (hrC ω)
    intro t ht
    rw [← hraw,← hraw'] at ht
    simp only [q,r,halfLineSensor,hEq t ht]
  refine ⟨hClock,?_,?_⟩
  · intro t ht
    exact (hEq t (le_min (hClock.symm ▸ ht) ht)).trans (hPrefix n t ht).1.symm
  · intro t ht
    rw [ScalarCompactReflectedScaleFamily.mixedPath,G.mixedClock_prefix isLower ht ω]
    change G.path (min t (τ ω)) ω = F.compactAbsorbedObservation n t ω
    rw [hClock,compactAbsorbedObservation]
    exact hEq (min t (κ ω)) (le_min (hClock.symm ▸ min_le_right t (κ ω)) (min_le_right _ _))

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
