module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangle
public import InterlacingDiffusions.Stochastic.FellerNonarrival
import Mathlib.MeasureTheory.Measure.Continuity

/-! CDF limits for the actual physical EReal endpoints. The inclusive CDF
retains the lower absorbing atom, and the limit from the interior at the
upper end omits the upper atom. The Feller nonarrival criterion removes each
of these atoms exactly at its own inaccessible endpoint. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- An interior real point is strictly below the physical upper end. -/
theorem coe_lt_scalarAbsorbingUpper {I : Set ℝ} (hI : IsOpen I)
    {v : ℝ} (hv : v ∈ I) : (v : EReal) < scalarAbsorbingUpper I := by
  obtain ⟨l, u, hl, hu, hIcc⟩ := scalar_open_interval_margin hI hv
  have huI : u ∈ I := hIcc (right_mem_Icc.mpr (hl.trans hu).le)
  exact (EReal.coe_lt_coe hu).trans_le (coe_mem_scalarAbsorbingBounds huI).2

namespace ScalarStartLaw

/-- The closed lower half-lines at the lower cutoffs converge in finite
measure to the closed lower half-line at the physical lower endpoint. -/
theorem cdfMeasureReal_lower_cutoff_tendsto
    {I : Set ℝ} {c : ℝ} (K : ScalarInteriorExhaustion I c)
    (μ : Measure EReal) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (Iic (K.lower n : EReal))) atTop
      (𝓝 (μ.real (Iic (scalarAbsorbingLower I)))) := by
  apply cdfMeasureReal_tendsto_of_thresholds_above μ _ (scalarInteriorExhaustion_lower_tendsto K)
  intro n
  exact (coe_mem_scalarAbsorbingBounds
    (K.inside n (left_mem_Icc.mpr ((K.lower_initial n).trans (K.upper_initial n)).le))).1

/-- The closed lower half-lines at the upper cutoffs exhaust the open
lower half-line at the physical upper endpoint, also at positive infinity. -/
theorem cdfMeasureReal_upper_cutoff_tendsto
    {I : Set ℝ} {c : ℝ} (K : ScalarInteriorExhaustion I c) (hI : IsOpen I)
    (μ : Measure EReal) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (Iic (K.upper n : EReal))) atTop
      (𝓝 (μ.real (Iio (scalarAbsorbingUpper I)))) := by
  have hu (n : ℕ) : K.upper n ∈ I :=
    K.inside n (right_mem_Icc.mpr ((K.lower_initial n).trans (K.upper_initial n)).le)
  have hUnion : (⋃ n, Iic (K.upper n : EReal)) = Iio (scalarAbsorbingUpper I) := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (coe_lt_scalarAbsorbingUpper hI (hu n))
    · intro hv
      change v < sSup (Real.toEReal '' I) at hv
      obtain ⟨_, ⟨w, hw, rfl⟩, hvw⟩ := lt_sSup_iff.mp hv
      obtain ⟨n, hn⟩ := K.covers w hw
      exact ⟨n, hvw.le.trans (EReal.coe_le_coe hn.2.le)⟩
  have hm : Monotone (fun n => Iic (K.upper n : EReal)) :=
    fun _ _ h => Iic_subset_Iic.mpr (EReal.coe_le_coe (K.upper_monotone h))
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hUnion] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

end ScalarStartLaw

namespace ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

private theorem lower_atom_eq_zero_of_no_lower_arrival
    (hI : IsOpen I)
    (hNA : P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω < (x : EReal)} = 0) (t : ℝ≥0) :
    F.absorbedLaw t {scalarAbsorbingLower I} = 0 := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le, (E.upper_initial 0).le⟩
  have hevent : ∀ᵐ ω ∂P, ¬ ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      F.endpoint ω < (x : EReal) := ae_iff.mpr (by simpa only [not_not] using hNA)
  have hX : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hno : ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ scalarAbsorbingLower I := by
    filter_upwards [F.path_mem_before_lifetime, hevent] with ω hω hn
    by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
    · rw [absorbedPath, ite_eq_left ht]
      exact ne_of_gt (scalarAbsorbingLower_lt_coe hI (hω t ht))
    · rw [absorbedPath, ite_eq_right ht]
      intro he
      obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
      exact hn ⟨L, hL.symm, he ▸ scalarAbsorbingLower_lt_coe hI hx⟩
  rw [absorbedLaw, Measure.map_apply hX (measurableSet_singleton _)]
  simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using ae_iff.mp hno

private theorem upper_atom_eq_zero_of_no_upper_arrival
    (hI : IsOpen I)
    (hNA : P {ω | ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      (x : EReal) < F.endpoint ω} = 0) (t : ℝ≥0) :
    F.absorbedLaw t {scalarAbsorbingUpper I} = 0 := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le, (E.upper_initial 0).le⟩
  have hevent : ∀ᵐ ω ∂P, ¬ ∃ L : ℝ≥0, F.lifetime ω = (L : WithTop ℝ≥0) ∧
      (x : EReal) < F.endpoint ω := ae_iff.mpr (by simpa only [not_not] using hNA)
  have hX : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hno : ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ scalarAbsorbingUpper I := by
    filter_upwards [F.path_mem_before_lifetime, hevent] with ω hω hn
    by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
    · rw [absorbedPath, ite_eq_left ht]
      exact ne_of_lt (coe_lt_scalarAbsorbingUpper hI (hω t ht))
    · rw [absorbedPath, ite_eq_right ht]
      intro he
      obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
      exact hn ⟨L, hL.symm, he ▸ coe_lt_scalarAbsorbingUpper hI hx⟩
  rw [absorbedLaw, Measure.map_apply hX (measurableSet_singleton _)]
  simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using ae_iff.mp hno

theorem absorbedLaw_Ici_upper_eq_singleton
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) : F.absorbedLaw t (Ici (scalarAbsorbingUpper I)) =
      F.absorbedLaw t {scalarAbsorbingUpper I} := by
  have hX : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  rw [absorbedLaw, Measure.map_apply hX measurableSet_Ici,
    Measure.map_apply hX (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [F.absorbedPath_mem_scalarAbsorbingBounds R hnull t] with ω hω
  apply propext
  change scalarAbsorbingUpper I ≤ F.absorbedPath t ω ↔ F.absorbedPath t ω = scalarAbsorbingUpper I
  exact ⟨fun h => le_antisymm hω.2 h, fun h => h.ge⟩

/-- The actual inclusive CDF tends to the retained lower endpoint atom
along every scalar interior exhaustion. -/
theorem absorbedLaw_cdf_lower_cutoff_tendsto
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c : ℝ} (K : ScalarInteriorExhaustion I c) (t : ℝ≥0) :
    Tendsto (fun n => (F.absorbedLaw t).real (Iic (K.lower n : EReal))) atTop
      (𝓝 ((F.absorbedLaw t).real {scalarAbsorbingLower I})) := by
  let : IsProbabilityMeasure (F.absorbedLaw t) := F.absorbedLaw_probability t
  have ht := ScalarStartLaw.cdfMeasureReal_lower_cutoff_tendsto K (F.absorbedLaw t)
  simpa only [Measure.real, F.absorbedLaw_Iic_lower_eq_singleton R hnull t] using ht

/-- The actual inclusive CDF tends to one minus the upper endpoint atom
along every scalar interior exhaustion. -/
theorem absorbedLaw_cdf_upper_cutoff_tendsto
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c : ℝ} (K : ScalarInteriorExhaustion I c) (t : ℝ≥0) :
    Tendsto (fun n => (F.absorbedLaw t).real (Iic (K.upper n : EReal))) atTop
      (𝓝 (1 - (F.absorbedLaw t).real {scalarAbsorbingUpper I})) := by
  let : IsProbabilityMeasure (F.absorbedLaw t) := F.absorbedLaw_probability t
  have he : (F.absorbedLaw t).real (Iio (scalarAbsorbingUpper I)) =
      1 - (F.absorbedLaw t).real {scalarAbsorbingUpper I} := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ, Measure.real,
      F.absorbedLaw_Ici_upper_eq_singleton R hnull t]
    rfl
  simpa only [he] using ScalarStartLaw.cdfMeasureReal_upper_cutoff_tendsto K R.isOpen (F.absorbedLaw t)

theorem absorbedLaw_lower_atom_eq_zero_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q = ⊤) (t : ℝ≥0) :
    F.absorbedLaw t {scalarAbsorbingLower I} = 0 :=
  F.lower_atom_eq_zero_of_no_lower_arrival R.isOpen
    (F.lower_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hSigma) t

theorem absorbedLaw_upper_atom_eq_zero_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q = ⊤) (t : ℝ≥0) :
    F.absorbedLaw t {scalarAbsorbingUpper I} = 0 :=
  F.upper_atom_eq_zero_of_no_upper_arrival R.isOpen
    (F.upper_endpoint_measure_zero_of_fellerSigma_eq_top hnull R hc hk hq hSigma) t

end ScalarInteriorFamily

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- The case (6) lower trace for the actual absorbed CDF when nonarrival
follows from the Appendix 6 lower quantity. -/
theorem absorbedRealCDF_lower_cutoff_tendsto_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q = ⊤)
    (x : I) (t : ℝ≥0) :
    Tendsto (fun n => F.absorbedRealCDF t x.val (E.lower n)) atTop (𝓝 0) := by
  have ht := (F.interior x).absorbedLaw_cdf_lower_cutoff_tendsto R hnull E t
  simpa only [F.absorbedRealCDF_apply x.property, Measure.real,
    (F.interior x).absorbedLaw_lower_atom_eq_zero_of_fellerSigma_eq_top R hnull hc hk hq hSigma t,
    ENNReal.toReal_zero] using ht

/-- The common upper trace in (7) and (9) for the actual absorbed CDF when
nonarrival follows from the Appendix 6 upper quantity. -/
theorem absorbedRealCDF_upper_cutoff_tendsto_of_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k q : ℝ} (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q = ⊤)
    (x : I) (t : ℝ≥0) :
    Tendsto (fun n => F.absorbedRealCDF t x.val (E.upper n)) atTop (𝓝 1) := by
  have ht := (F.interior x).absorbedLaw_cdf_upper_cutoff_tendsto R hnull E t
  simpa only [F.absorbedRealCDF_apply x.property, Measure.real,
    (F.interior x).absorbedLaw_upper_atom_eq_zero_of_fellerSigma_eq_top R hnull hc hk hq hSigma t,
    ENNReal.toReal_zero, sub_zero] using ht

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
