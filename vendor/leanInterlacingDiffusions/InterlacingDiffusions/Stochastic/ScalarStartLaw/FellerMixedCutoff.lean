module

public import InterlacingDiffusions.Stochastic.FellerNonarrival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedInteriorAgreement
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeLimit

/-! A compact mixed observation agrees with the actual stopped compact
observation unless the first contact is with its reflecting wall.
At an inaccessible physical wall the exceptional event eventually disappears
almost surely along the physical exhaustion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

namespace ScalarCompactReflectedScaleFamily

variable {A l u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

/-- On the same Brownian basis, the two compact observations agree if the
observation precedes first contact or first contact is at the absorbing
wall. The comparison retains an equality at contact itself. -/
theorem mixedPath_eq_compactStopped_of_first_absorbing
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {T : ℝ≥0} (hT : 0 < T)
    (V : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b l u x T)
    (D : ℝ≥0) (hD : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (D : ℝ)) (reflectLower : Bool) :
    let β := scalarInteriorExit V.path l u T
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (t ≤ β ω ∨ V.path (β ω) ω = if reflectLower then u else l) →
      F.mixedPath reflectLower t ω = V.path (min (β ω) t) ω := by
  let β := scalarInteriorExit V.path l u T
  let α := scalarInteriorExit F.path l u T
  let ρ := F.mixedClock reflectLower T
  have hlu := hlx.trans hxu
  filter_upwards [F.mixedPath_agrees_with_regular_compact_prefix R hc hAl hlx hxu huC hseg
    hnull hT V D hD reflectLower, F.mixedClock_eq_source_exit R hc hAl hlu huC hseg reflectLower]
    with ω hAgree hClock t ht h
  have hβT : β ω ≤ T := boundedClosedExitTime_le _ _ _
  rcases h with hBefore | hAtAbsorb
  · rw [min_eq_right hBefore]
    exact hAgree.2 t hBefore
  have hαmin : α ω = min (compactScalarOneWallExit false l u F.path T ω)
      (compactScalarOneWallExit true l u F.path T ω) := by
    change boundedClosedExitTime (fun t ω =>
      min (halfLineSensor true l F.path t ω) (halfLineSensor false u F.path t ω)) T ω =
      min (boundedClosedExitTime (halfLineSensor true l F.path) T ω)
        (boundedClosedExitTime (halfLineSensor false u F.path) T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon
      (halfLineSensor true l F.path) (halfLineSensor false u F.path) T T ω
  have hbρ : β ω ≤ ρ ω := by
    have hSame : α ω = β ω := hAgree.1
    rw [← hSame, hαmin]
    change _ ≤ F.mixedClock reflectLower T ω
    rw [hClock T]
    cases reflectLower
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hPath : F.path (β ω) ω = if reflectLower then u else l := by
    have hAgreeAt := hAgree.2 (β ω) le_rfl
    rw [mixedPath, F.mixedClock_prefix reflectLower hβT ω, min_eq_left hbρ] at hAgreeAt
    exact hAgreeAt.trans hAtAbsorb
  have hρb : ρ ω ≤ β ω := by
    by_contra! hgt
    change β ω < F.mixedClock reflectLower T ω at hgt
    rw [hClock T] at hgt
    have hp := boundedClosedExitTime_before
      (halfLineSensor (!reflectLower) (if reflectLower then u else l) F.path) T ω (β ω) hgt
    cases reflectLower <;> simp [halfLineSensor, hPath] at hp
  have hEq : F.mixedClock reflectLower T ω = β ω := le_antisymm hρb hbρ
  rw [mixedPath, F.mixedClock_prefix reflectLower ht ω, hEq]
  have hTime : min t (β ω) ≤ β ω := min_le_right _ _
  have hMixed := hAgree.2 (min t (β ω)) hTime
  rw [mixedPath, F.mixedClock_prefix reflectLower (hTime.trans hβT) ω,
    hEq, min_eq_left hTime] at hMixed
  simpa only [min_comm] using hMixed

end ScalarCompactReflectedScaleFamily

namespace ScalarInteriorFamily

variable {E : ScalarInteriorExhaustion I x} (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- With lower physical nonarrival, a late cutoff is either after the
observation or has its actual value at the upper artificial endpoint. -/
theorem eventually_before_clock_or_upper_exit_of_lower_nonarrival
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hLower : P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)} = 0)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ F.clock n ω ∨ F.path (F.clock n ω) ω = E.upper n := by
  have hNo : ∀ᵐ ω ∂P, ¬ (∃ L : ℝ≥0,
      F.lifetime ω = (L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)) := by
    simpa only [ae_iff, not_not] using hLower
  filter_upwards [hNo, F.finite_lifetime_endpoint_boundary hnull R,
    F.upper_endpoint_ae_subset_cutoff_arrival hnull R, F.consistency_event] with ω hNo hB hUp hCons
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · obtain ⟨N,hN⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
    exact (eventually_ge_atTop N).mono fun n hn => Or.inl (hN.le.trans ((hCons N n hn).1))
  · have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
    have hne : F.endpoint ω ≠ (x : EReal) :=
      fun h => (hB L hL.symm).2 ⟨x,hx,h.symm⟩
    have hgt := lt_of_le_of_ne (not_lt.mp (fun h => hNo ⟨L,hL.symm,h⟩)) hne.symm
    obtain ⟨_, _, hh⟩ := hUp ⟨L, hL.symm, hgt⟩
    exact hh.mono fun _ hn => Or.inr hn

/-- Symmetric eventual exclusion of the upper reflecting cutoff. -/
theorem eventually_before_clock_or_lower_exit_of_upper_nonarrival
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hUpper : P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω} = 0)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ F.clock n ω ∨ F.path (F.clock n ω) ω = E.lower n := by
  have hNo : ∀ᵐ ω ∂P, ¬ (∃ L : ℝ≥0,
      F.lifetime ω = (L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω) := by
    simpa only [ae_iff, not_not] using hUpper
  filter_upwards [hNo, F.finite_lifetime_endpoint_boundary hnull R,
    F.lower_endpoint_ae_subset_cutoff_arrival hnull R, F.consistency_event] with ω hNo hB hLo hCons
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · obtain ⟨N,hN⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
    exact (eventually_ge_atTop N).mono fun n hn => Or.inl (hN.le.trans ((hCons N n hn).1))
  · have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
    have hne : F.endpoint ω ≠ (x : EReal) :=
      fun h => (hB L hL.symm).2 ⟨x,hx,h.symm⟩
    have hlt := lt_of_le_of_ne (not_lt.mp (fun h => hNo ⟨L,hL.symm,h⟩)) hne
    obtain ⟨_, _, hh⟩ := hLo ⟨L, hL.symm, hlt⟩
    exact hh.mono fun _ hn => Or.inr hn

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
