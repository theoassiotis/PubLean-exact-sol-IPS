import VandermondeOccupationChartConsumer
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import MatrixBougerol.CanonicalItoTimeShiftBase

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

private theorem isStoppingTime_add_shifted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (s : ℝ≥0) {η : Ω → ℝ≥0}
    (hη : IsStoppingTime (shiftedFiltration F s) (fun ω => (η ω : WithTop ℝ≥0))) :
    IsStoppingTime F (fun ω => ((s + η ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases hst : s ≤ t
  · have hEq : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hSet : {ω | ((s + η ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
        {ω | (η ω : WithTop ℝ≥0) ≤ (t - s : ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq,WithTop.coe_le_coe]
      constructor
      · intro h
        exact le_of_add_le_add_left (show s + η ω ≤ s + (t-s) by rwa [hEq])
      · intro h
        exact (add_le_add le_rfl h).trans_eq hEq
    rw [hSet]
    have hm : MeasurableSet[F (s+(t-s))] {ω | (η ω : WithTop ℝ≥0) ≤ (t - s : ℝ≥0)} :=
      hη (t-s)
    rwa [hEq] at hm
  · have hEmpty : {ω | ((s + η ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} = (∅ : Set Ω) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hw
      exact hst ((le_add_of_nonneg_right bot_le).trans (WithTop.coe_le_coe.mp hw))
    rw [hEmpty]
    exact @MeasurableSet.empty Ω (F t)

/-- The physical chart uses only the coordinate extremes through the
supremum norm. There is no positive-gap requirement at the initial time. -/
def vandermondeChartSensor {N : ℕ} (l u : ℝ) (z : Fin N → ℝ) : ℝ :=
  (u - l) / 2 - ‖z - fun _ => (l + u) / 2‖

theorem vandermondeChartSensor_continuous {N : ℕ} (l u : ℝ) :
    Continuous (vandermondeChartSensor (N := N) l u) := by
  unfold vandermondeChartSensor
  fun_prop

theorem vandermondeChartSensor_pos {N : ℕ} {l u : ℝ} (hlu : l < u)
    {z : Fin N → ℝ} (hz : ∀ i, z i ∈ Ioo l u) : 0 < vandermondeChartSensor l u z := by
  apply sub_pos.mpr
  apply (pi_norm_lt_iff (half_pos (sub_pos.mpr hlu))).mpr
  intro i
  change |z i - (l + u) / 2| < (u - l) / 2
  exact abs_lt.mpr ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩

theorem mem_Icc_of_vandermondeChartSensor_nonneg {N : ℕ} {l u : ℝ} (hlu : l ≤ u)
    {z : Fin N → ℝ} (hz : 0 ≤ vandermondeChartSensor l u z) (i : Fin N) :
    z i ∈ Icc l u := by
  have h : ‖z - fun _ => (l + u) / 2‖ ≤ (u - l) / 2 := sub_nonneg.mp hz
  have hi := (pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.mpr hlu) (by norm_num))).mp h i
  change |z i - (l + u) / 2| ≤ (u - l) / 2 at hi
  exact ⟨by linarith [(abs_le.mp hi).1],by linarith [(abs_le.mp hi).2]⟩

/-- First exit from the physical chart, capped at the observation horizon. -/
def vandermondeChartClock {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (l u : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  boundedClosedExitTime (fun t ω => vandermondeChartSensor l u (X t ω)) T

theorem vandermondeChartClock_le {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N → ℝ)
    (l u : ℝ) (T : ℝ≥0) (ω : Ω) : vandermondeChartClock X l u T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem vandermondeChartClock_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    {X : ℝ≥0 → Ω → Fin N → ℝ} (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (l u : ℝ) (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (vandermondeChartClock X l u T ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous F _
    (fun t => (vandermondeChartSensor_continuous l u).comp_stronglyMeasurable (hXa t))
    (fun ω => (vandermondeChartSensor_continuous l u).comp (hXc ω)) T

theorem vandermondeChartClock_mem_Icc_through
    {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → Fin N → ℝ}
    {l u : ℝ} (hlu : l < u) (T : ℝ≥0) {ω : Ω}
    (hXc : Continuous (fun t => X t ω))
    (hInit : ∀ i, X 0 ω i ∈ Ioo l u)
    (t : ℝ≥0) (ht : t ≤ vandermondeChartClock X l u T ω) :
    ∀ i, X t ω i ∈ Icc l u :=
  mem_Icc_of_vandermondeChartSensor_nonneg hlu.le
    (closedExit_sensor_nonneg_through (fun t ω => vandermondeChartSensor l u (X t ω))
      T ω ((vandermondeChartSensor_continuous l u).comp hXc)
      (vandermondeChartSensor_pos hlu hInit).le t ht)

def vandermondeOccupationThreshold (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private theorem vandermondeOccupationThreshold_antitone : Antitone vandermondeOccupationThreshold := by
  intro m n hmn
  have h : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (add_le_add h le_rfl)

private def occupationGapSensor {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (s : ℝ≥0) (m : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  vandermonde (X (s+t) ω) - vandermondeOccupationThreshold m

private theorem occupationGapSensor_continuous {Ω : Type*} {N : ℕ}
    {X : ℝ≥0 → Ω → Fin N → ℝ} {ω : Ω} (hX : Continuous (fun t => X t ω)) (s : ℝ≥0) (m : ℕ) :
    Continuous (fun t => occupationGapSensor X s m t ω) :=
  ((contDiff_vandermonde_generator (N := N) 0).continuous.comp
    (hX.comp (continuous_const.add continuous_id))).sub continuous_const

/-- Stop additionally when the Vandermonde falls below the positive
threshold, beginning at a strictly positive deterministic time. -/
def vandermondeStrictOccupationClock {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N → ℝ)
    (τ : Ω → ℝ≥0) (T s : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  min (τ ω) (s + boundedClosedExitTime (occupationGapSensor X s m) T ω)

theorem vandermondeStrictOccupationClock_le {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (τ : Ω → ℝ≥0) (T s : ℝ≥0) (m : ℕ) (ω : Ω) :
    vandermondeStrictOccupationClock X τ T s m ω ≤ τ ω := min_le_left _ _

theorem vandermondeStrictOccupationClock_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {N : ℕ}
    {X : ℝ≥0 → Ω → Fin N → ℝ} (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (T s : ℝ≥0) (m : ℕ) :
    IsStoppingTime F (fun ω => (vandermondeStrictOccupationClock X τ T s m ω : WithTop ℝ≥0)) := by
  have hsa : StronglyAdapted (shiftedFiltration F s) (occupationGapSensor X s m) := fun t =>
    (((contDiff_vandermonde_generator (N := N) 0).continuous.comp_stronglyMeasurable
      (hXa (s+t))).sub stronglyMeasurable_const)
  have hGap := boundedClosedExitTime_isStoppingTime_of_continuous (shiftedFiltration F s)
    (occupationGapSensor X s m) hsa (fun ω => occupationGapSensor_continuous (hXc ω) s m) T
  have hShift := isStoppingTime_add_shifted (F := F) s hGap
  simpa only [vandermondeStrictOccupationClock,WithTop.coe_min] using hτ.min hShift

theorem vandermondeStrictOccupationClock_mono {Ω : Type*} {N : ℕ}
    (X : ℝ≥0 → Ω → Fin N → ℝ) (τ : Ω → ℝ≥0) (T s : ℝ≥0) (ω : Ω) :
    Monotone (fun m => vandermondeStrictOccupationClock X τ T s m ω) := by
  intro m n hmn
  apply min_le_min le_rfl
  apply add_le_add le_rfl
  unfold boundedClosedExitTime
  apply csInf_le_csInf ⟨0,fun _ _ => bot_le⟩ ⟨T,Or.inr (mem_singleton T)⟩
  intro t ht
  rcases ht with ht | ht
  · exact Or.inl ⟨ht.1, by
      have he := vandermondeOccupationThreshold_antitone hmn
      dsimp [occupationGapSensor] at ht ⊢
      linarith [ht.2]⟩
  · exact Or.inr ht

theorem vandermonde_ge_through_strictOccupationClock {Ω : Type*} {N : ℕ}
    {X : ℝ≥0 → Ω → Fin N → ℝ} {τ : Ω → ℝ≥0} {ω : Ω}
    (hX : Continuous (fun t => X t ω)) (T s : ℝ≥0) (m : ℕ) {t : ℝ≥0}
    (hst : s < t) (ht : t ≤ vandermondeStrictOccupationClock X τ T s m ω) :
    vandermondeOccupationThreshold m ≤ vandermonde (X t ω) := by
  let η := boundedClosedExitTime (occupationGapSensor X s m) T ω
  have ht' : t ≤ s + η := ht.trans (min_le_right _ _)
  have hη : 0 < η := by
    by_contra! hh
    rw [le_antisymm hh bot_le,add_zero] at ht'
    exact (not_le_of_gt hst) ht'
  have ht0 : s + (t-s) = t := add_tsub_cancel_of_le hst.le
  have htη : t - s ≤ η := by
    exact le_of_add_le_add_left (show s + (t - s) ≤ s + η by rwa [ht0])
  have hInit := (boundedClosedExitTime_before (occupationGapSensor X s m) T ω 0 hη).le
  have hh := closedExit_sensor_nonneg_through (occupationGapSensor X s m) T ω
    (occupationGapSensor_continuous hX s m) hInit _ htη
  unfold occupationGapSensor at hh
  rwa [ht0,sub_nonneg] at hh

/-- For each fixed positive lower time the additional gap stop eventually
equals the physical chart clock exactly on each strictly ordered path. -/
theorem vandermondeStrictOccupationClock_eventually_eq
    {Ω : Type*} {N : ℕ} {X : ℝ≥0 → Ω → Fin N → ℝ} {τ : Ω → ℝ≥0}
    {ω : Ω} (hX : Continuous (fun t => X t ω))
    (hStrict : ∀ t > 0, StrictMono (X t ω))
    {T s : ℝ≥0} (hτT : τ ω ≤ T) (hs : 0 < s) :
    ∀ᶠ m : ℕ in atTop, vandermondeStrictOccupationClock X τ T s m ω = τ ω := by
  by_cases hτs : τ ω ≤ s
  · exact Eventually.of_forall fun m => min_eq_left (hτs.trans (le_add_of_nonneg_right bot_le))
  have hsτ : s ≤ τ ω := (lt_of_not_ge hτs).le
  obtain ⟨v,hv,hV⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hsτ) (((contDiff_vandermonde_generator (N := N) 0).continuous.comp hX).continuousOn)
  have hPos := vandermonde_pos_of_strictMono (hStrict v (hs.trans_le hv.1))
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hPos
  filter_upwards [eventually_ge_atTop m] with n hmn
  apply min_eq_left
  by_contra! hh
  let η := boundedClosedExitTime (occupationGapSensor X s n) T ω
  have hηT : η < T := (le_add_of_nonneg_left bot_le).trans_lt (hh.trans_le hτT)
  have hu : s + η ∈ Icc s (τ ω) := ⟨le_add_of_nonneg_right bot_le,hh.le⟩
  have hV₀ : vandermonde (X v ω) ≤ vandermonde (X (s+η) ω) := hV hu
  have hη := boundedClosedExitTime_touch (occupationGapSensor X s n) T ω
    (occupationGapSensor_continuous hX s n) hηT
  have hSmall := (vandermondeOccupationThreshold_antitone hmn).trans_lt hm
  change vandermonde (X (s+η) ω) - vandermondeOccupationThreshold n ≤ 0 at hη
  linarith

#print axioms vandermondeChartClock_isStoppingTime
#print axioms vandermondeChartClock_mem_Icc_through
#print axioms vandermondeStrictOccupationClock_isStoppingTime
#print axioms vandermonde_ge_through_strictOccupationClock
#print axioms vandermondeStrictOccupationClock_eventually_eq

end ExactSolIPS
