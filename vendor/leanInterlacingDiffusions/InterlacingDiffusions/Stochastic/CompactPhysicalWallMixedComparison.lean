module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSourceSDER
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallData
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Same-Brownian agreement of an original compact one-wall carrier with
the extended-coefficient mixed model up to the artificial absorbing
cutoff. The physical reflecting endpoint is retained. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.CompactScalarOneWallSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {l u x c : ℝ}
  (F : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b isLower l u
    (fun _ => x))

open Analysis in
theorem mixedPath_eq_stoppedObservation (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hDom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l < u) (hx : x ∈ Icc l u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (A : ScalarTwoRegularExtension a b l u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind A.diffusion A.drift univ
      (l-1) l x u (u+1) c)
    (T : ℝ≥0) :
    let X := fun t ω => F.path ω t
    let κ := compactScalarOneWallExit isLower l u X T
    ∀ᵐ ω ∂P, G.mixedClock isLower T ω = κ ω ∧
      (∀ t ≤ κ ω, G.path t ω = X t ω) ∧
      ∀ t ≤ T, G.mixedPath isLower t ω = X (min t (κ ω)) ω := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => F.path ω t
  let κ := compactScalarOneWallExit isLower l u X T
  let τ := G.mixedClock isLower T
  let w : Ω → C(ℝ≥0,ℝ) := compactScalarOneWall isLower l u
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have h₀ := G.path_regular A.regular (mem_univ _) hAl hlu huC (subset_univ _)
  obtain ⟨U,hU,_⟩ := G.exists_mixed_source_oneWallPrefixEquation A.regular (mem_univ _)
    hAl hlu huC (subset_univ _) hnull isLower T
  have hRange : ∀ᵐ ω ∂P, ∀ t, U.path t ω ∈ Icc l u := by
    rw [hU]
    exact h₀.mono fun _ h => h.2
  let S : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b isLower w τ := {
    U with
    noise_prefix := by
      filter_upwards [U.noise_prefix,hRange] with ω hUn hI t ht
      rw [hUn t ht,A.diffusion_eq (hI t)]
    drift_prefix := by
      filter_upwards [U.drift_prefix,hRange] with ω hUd hI t ht
      exact (hUd t ht).trans (A.drift_eq (hI t))
  }
  have hS : S.path = G.path := hU
  obtain ⟨V,hV,_⟩ : ∃ V : OneWallPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b isLower w κ, V.path = X ∧ V.push = F.push :=
    F.prefix_equation T
  let q := halfLineSensor (!isLower) (if isLower then u else l) G.path
  let r := halfLineSensor (!isLower) (if isLower then u else l) X
  let z := fun t ω => min (q t ω) (r t ω)
  let η := boundedClosedExitTime z T
  have hraw : ∀ᵐ ω ∂P, τ ω = boundedClosedExitTime q T ω := by
    have h := G.mixedClock_eq_source_exit A.regular (mem_univ _) hAl hlu huC (subset_univ _) isLower
    filter_upwards [h] with ω hw
    simpa only [τ,q,compactScalarOneWallExit,halfLineExitClock] using hw T
  have hraw' : κ = boundedClosedExitTime r T := rfl
  have hη : ∀ᵐ ω ∂P, η ω = min (τ ω) (κ ω) := by
    filter_upwards [hraw] with ω he
    rw [he,hraw']
    simpa only [η,z,min_self] using boundedClosedExitTime_min_sensor_horizon q r T T ω
  have hηS : ∀ᵐ ω ∂P, η ω ≤ τ ω := hη.mono fun _ he => he.trans_le (min_le_left _ _)
  have hηV : ∀ᵐ ω ∂P, η ω ≤ κ ω := hη.mono fun _ he => he.trans_le (min_le_right _ _)
  have hrC (ω : Ω) : Continuous (r · ω) :=
    halfLineSensor_continuous (!isLower) _ X ω (F.path ω).continuous
  have hqC : ∀ᵐ ω ∂P, Continuous (q · ω) := h₀.mono fun ω h =>
    halfLineSensor_continuous (!isLower) _ G.path ω h.1
  have hzC : ∀ᵐ ω ∂P, Continuous (z · ω) := hqC.mono fun ω h => h.min (hrC ω)
  have hza : StronglyAdapted ℱ z := by
    have hqa : StronglyAdapted ℱ q := halfLineSensor_stronglyAdapted G.path_adapted _ _
    have hra : StronglyAdapted ℱ r := halfLineSensor_stronglyAdapted F.adapted _ _
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hSdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, S.path t ω ∈ Icc l u :=
    hRange.mono fun _ h t _ => h t
  have hVdom : ∀ᵐ ω ∂P, ∀ t ≤ η ω, V.path t ω ∈ Icc l u := by
    rw [hV]
    filter_upwards [F.wall_bound,hηV] with ω hm hcut t ht
    exact compactScalarOneWallExit_prefix_mem isLower l u (F.path ω).continuous
      (by rw [show X 0 ω = x from F.initial ω]; exact hx) hm (ht.trans hcut)
  obtain ⟨hL,_,hN⟩ := D.compact_coefficients R isLower hlu hDom L hb hρ hnoise
  have hInit : S.path 0 =ᵐ[P] V.path 0 := by
    rw [hS,hV]
    exact Eventually.of_forall fun ω =>
      (G.path_initial A.regular (mem_univ _) (subset_univ _)
        (Icc_subset_Icc hAl.le huC.le hx) ω).trans (F.initial ω).symm
  have hAgree := S.path_push_consistent V z T hηS hηV hza hzC hρ 2 hN hSdom hVdom L hL hInit
  filter_upwards [hAgree,hraw,hη,hqC] with ω hAgree hraw hη hqC
  have hEq (t : ℝ≥0) (ht : t ≤ min (τ ω) (κ ω)) : G.path t ω = X t ω := by
    have ht' : t ≤ η ω := hη.symm ▸ ht
    simpa only [hS,hV] using (hAgree t ht').1
  have hClock : τ ω = κ ω := by
    rw [hraw,hraw']
    apply scalar_closedExit_eq_of_shared_prefix q r T ω hqC (hrC ω)
    intro t ht
    rw [← hraw,← hraw'] at ht
    simp only [q,r,halfLineSensor,hEq t ht]
  refine ⟨hClock,fun t ht => hEq t (le_min (hClock.symm ▸ ht) ht),?_⟩
  intro t ht
  rw [ScalarCompactReflectedScaleFamily.mixedPath,G.mixedClock_prefix isLower ht ω]
  change G.path (min t (τ ω)) ω = X (min t (κ ω)) ω
  rw [hClock]
  exact hEq _ (le_min (hClock.symm ▸ min_le_right t (κ ω)) (min_le_right _ _))

end InterlacingDiffusions.Stochastic.CompactScalarOneWallSolution
