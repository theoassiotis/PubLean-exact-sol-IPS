module

public import InterlacingDiffusions.Stochastic.CompactPhysicalWallMixedComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryTimeIntegral

/-! Bounded tests vanishing at the artificial wall identify the occupation
of the genuine killed one-wall chart with that of the compact mixed model.
The equality preserves a hit exactly at an observation time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.CompactScalarOneWallSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {l u x c : ℝ}
  (F : CompactScalarOneWallSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b isLower l u
    (fun _ => x))

/-- At strict survival the mixed readout equals the genuine chart value.
At a hit (including equality) a test vanishing at the absorbing face reads
zero. A common event suffices for every finite observation. -/
theorem mixedPath_test_eq_strictLifetime
    (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hDom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l < u) (hx : x ∈ Icc l u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (A : ScalarTwoRegularExtension a b l u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind A.diffusion A.drift univ (l-1) l x u (u+1) c)
    (g : ℝ → ℝ) (hg : g (if isLower then u else l) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, g (G.mixedPath isLower t ω) =
      if (t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u (fun s v => F.path v s) ω then
        g (F.path ω t) else 0 := by
  have h := ae_all_iff.mpr (fun n : ℕ =>
    F.mixedPath_eq_stoppedObservation R D hDom hlu hx L hb hρ hnoise hnull A G (scalarInteriorHorizon n))
  filter_upwards [h,F.wall_bound] with ω hComp hWall t
  obtain ⟨n,ht⟩ := scalarInteriorHorizon_covers t
  let X : ℝ≥0 → Ω → ℝ := fun s v => F.path v s
  let ζ := compactScalarOneWallLifetime isLower l u X ω
  let T := scalarInteriorHorizon n
  let κ := compactScalarOneWallExit isLower l u X T ω
  rw [(hComp n).2.2 t ht.le]
  change g (X (min t κ) ω) = if (t : WithTop ℝ≥0) < ζ then g (X t ω) else 0
  by_cases hLive : (t : WithTop ℝ≥0) < ζ
  · have hc : t < κ := (compactScalarOneWallExit_lt_iff_lifetime isLower l u X T t ω ht).mpr hLive
    rw [ite_eq_left hLive,min_eq_left hc.le]
  · have hc : κ ≤ t :=
      le_of_not_gt (fun h => hLive ((compactScalarOneWallExit_lt_iff_lifetime isLower l u X T t ω ht).mp h))
    have hcT : κ < T := hc.trans_lt ht
    let q := halfLineSensor (!isLower) (if isLower then u else l) X
    have hq := boundedClosedExitTime_touch q T ω
      (halfLineSensor_continuous _ _ X ω (F.path ω).continuous) hcT
    change q κ ω ≤ 0 at hq
    have hmem := compactScalarOneWallExit_prefix_mem isLower l u (F.path ω).continuous
      (by change F.path ω 0 ∈ Icc l u; rw [F.initial]; exact hx) hWall
      (T := T) (t := κ) le_rfl
    have hFace : X κ ω = if isLower then u else l := by
      cases isLower
      · change X κ ω - l ≤ 0 at hq
        exact le_antisymm (sub_nonpos.mp hq) hmem.1
      · change u - X κ ω ≤ 0 at hq
        exact le_antisymm hmem.2 (sub_nonpos.mp hq)
    rw [ite_eq_right hLive,min_eq_right hc,hFace,hg]

/-- The strict killed resolvent of the source chart is the very same mixed
occupation expectation for tests that vanish at the artificial endpoint. -/
theorem killed_timeIntegral_eq_mixedOccupation
    (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hDom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l < u) (hx : x ∈ Icc l u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (A : ScalarTwoRegularExtension a b l u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind A.diffusion A.drift univ (l-1) l x u (u+1) c)
    (g : ℝ →ᵇ ℝ) (hg : g (if isLower then u else l) = 0) {rate : ℝ} (hRate : 0 < rate) :
    let X := fun s v => F.path v s
    let ζ := compactScalarOneWallLifetime isLower l u X
    (∫ t, (∫ y, g y ∂Measure.map (X t.toNNReal)
      (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < ζ ω})) ∂scalarResolventTimeMeasure rate) =
      ∫ ω, G.mixedDiscountOccupation isLower rate g ω ∂P := by
  let X : ℝ≥0 → Ω → ℝ := fun s ω => F.path ω s
  let ζ := compactScalarOneWallLifetime isLower l u X
  have hτ : Measurable ζ :=
    (compactScalarOneWallLifetime_isStoppingTime F.adapted (fun ω => (F.path ω).continuous)
      isLower l u).measurable'
  obtain ⟨Y,hYm,hYX,_,hTest⟩ := exists_scalarDiscountedLifetimeMeasure (P := P) X
    (fun t => (F.adapted t).mono (ℱ.le t)) (Eventually.of_forall fun ω => (F.path ω).continuous)
    ζ hτ rate hRate
  change (∫ t, (∫ y, g y ∂Measure.map (X t.toNNReal)
      (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < ζ ω})) ∂scalarResolventTimeMeasure rate) = _
  have hInner (t : ℝ) :
      Measure.map (X t.toNNReal) (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < ζ ω}) =
        Measure.map (Y t.toNNReal) (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < ζ ω}) :=
    Measure.map_congr (ae_restrict_of_ae (hYX.mono fun _ h => (h t.toNNReal).symm))
  simp_rw [hInner,← integral_scalarDiscountedLifetimeMeasure_eq_timeIntegral P hYm hτ hRate g,hTest g]
  apply integral_congr_ae
  filter_upwards [F.mixedPath_test_eq_strictLifetime R D hDom hlu hx L hb hρ hnoise hnull A G g hg]
    with ω hω
  unfold scalarDiscountOccupation ScalarCompactReflectedScaleFamily.mixedDiscountOccupation
  have hNe : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      (t.toNNReal : WithTop ℝ≥0) ≠ ζ ω := by
    by_cases htop : ζ ω = ⊤
    · exact Eventually.of_forall fun t => htop ▸ WithTop.coe_ne_top
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
      have he := (volume : Measure ℝ).ae_ne (u : ℝ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae he] with t ht hne
      intro heq
      apply hne
      have hc := WithTop.coe_injective (heq.trans hu.symm)
      have h := congrArg (fun q : ℝ≥0 => (q : ℝ)) hc
      simpa only [Real.coe_toNNReal _ ht.le] using h
  apply integral_congr_ae
  filter_upwards [hNe] with t hne
  rw [hω t.toNNReal,ite_eq_left (le_top : (t.toNNReal : WithTop ℝ≥0) ≤ ⊤)]
  change (if (t.toNNReal : WithTop ℝ≥0) ≤ ζ ω then
    Real.exp (-rate*t)*g (X t.toNNReal ω) else 0) =
      Real.exp (-rate*t)*(if (t.toNNReal : WithTop ℝ≥0) < ζ ω then g (X t.toNNReal ω) else 0)
  by_cases ht : (t.toNNReal : WithTop ℝ≥0) < ζ ω
  · simp only [ht,ht.le,ite_true]
  · have hle : ¬ (t.toNNReal : WithTop ℝ≥0) ≤ ζ ω := fun h => ht (lt_of_le_of_ne h hne)
    simp only [ht,hle,ite_false,mul_zero]

end InterlacingDiffusions.Stochastic.CompactScalarOneWallSolution
