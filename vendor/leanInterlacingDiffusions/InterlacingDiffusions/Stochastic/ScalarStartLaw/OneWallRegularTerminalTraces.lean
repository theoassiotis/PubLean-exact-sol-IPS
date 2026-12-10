module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbedFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityExhaustionTrace
import Mathlib.Tactic

/-! The regular reflecting wall has the correct full primal cumulative
limit and vanishing normalized dual terminal flux along physical cutoffs. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (X : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "khat" => (1/(a c*k))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include R D in
theorem absorbedPath_mem_physicalBounds (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (X.actual x).absorbedPath t ω ∈
      Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
  let F := X.actual x
  have hEnd : scalarAbsorbingLower I ≤ scalarAbsorbingUpper I :=
    (coe_mem_scalarAbsorbingBounds (W.cutoff_mem 0)).1.trans
      (coe_mem_scalarAbsorbingBounds (W.cutoff_mem 0)).2
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  filter_upwards [F.path_mem_before_lifetime] with ω hState
  change F.absorbedPath t ω ∈ _
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht]
    rcases mem_insert_iff.mp (hState t ht) with hAt | hAt
    · rw [hAt]
      cases isLower
      · change (wall : EReal) = scalarAbsorbingUpper I at hWall
        rw [hWall]
        exact ⟨hEnd,le_rfl⟩
      · change (wall : EReal) = scalarAbsorbingLower I at hWall
        rw [hWall]
        exact ⟨le_rfl,hEnd⟩
    · exact coe_mem_scalarAbsorbingBounds hAt
  · rw [ScalarOneWallFamily.absorbedPath,ite_eq_right ht]
    cases isLower
    · exact ⟨le_rfl,hEnd⟩
    · exact ⟨hEnd,le_rfl⟩

include R D in
/-- The lower regular reflecting wall has cumulative trace zero and the
upper regular reflecting wall has trace one. Any opposite absorbing atom
remains part of the full cumulative law. -/
theorem absorbedRealCDF_wall_cutoff_tendsto
    (x : ↑(insert wall I : Set ℝ)) {t : ℝ≥0} (ht : 0 < t)
    {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => X.absorbedRealCDF t x.val (if isLower then J.lower n else J.upper n))
      atTop (𝓝 (if isLower then 0 else 1)) := by
  let F := X.actual x
  let μ := F.absorbedLaw t
  have hm : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hS : ∀ᵐ v ∂μ, v ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr (X.absorbedPath_mem_physicalBounds R D x t)
  have hAtom : μ {(wall : EReal)} = 0 :=
    F.absorbedLaw_singleton_of_mem R D ht (mem_insert wall I)
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  have hVal (y : ℝ) : X.absorbedRealCDF t x.val y = μ.real (Iic (y : EReal)) :=
    X.absorbedRealCDF_apply x.property t y
  cases isLower
  · change (wall : EReal) = scalarAbsorbingUpper I at hWall
    have hz : μ (Ici (scalarAbsorbingUpper I)) = 0 := by
      apply le_antisymm _ bot_le
      change μ (Ici (scalarAbsorbingUpper I)) ≤ (0 : ℝ≥0∞)
      rw [← hAtom]
      apply measure_mono_ae
      filter_upwards [hS] with v hv h
      exact mem_singleton_iff.mpr ((le_antisymm hv.2 h).trans hWall.symm)
    have hOne : μ.real (Iio (scalarAbsorbingUpper I)) = 1 := by
      rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ,measureReal_def,hz,
        ENNReal.toReal_zero,sub_zero]
    have hLim := cdfMeasureReal_upper_cutoff_tendsto J R.isOpen μ
    rw [hOne] at hLim
    exact hLim.congr (fun n => (hVal (J.upper n)).symm)
  · change (wall : EReal) = scalarAbsorbingLower I at hWall
    have hz : μ (Iic (scalarAbsorbingLower I)) = 0 := by
      apply le_antisymm _ bot_le
      change μ (Iic (scalarAbsorbingLower I)) ≤ (0 : ℝ≥0∞)
      rw [← hAtom]
      apply measure_mono_ae
      filter_upwards [hS] with v hv h
      exact mem_singleton_iff.mpr ((le_antisymm h hv.1).trans hWall.symm)
    have hZero : μ.real (Iic (scalarAbsorbingLower I)) = 0 := by
      rw [measureReal_def,hz,ENNReal.toReal_zero]
    have hLim := cdfMeasureReal_lower_cutoff_tendsto J μ
    rw [hZero] at hLim
    exact hLim.congr (fun n => (hVal (J.lower n)).symm)

include W D in
/-- With a regular reflecting primal wall, the actual normalized dual
terminal density vanishes at that wall, uniformly over bounded positive
times and compact sets of fixed interior dual starts. -/
theorem eventually_actualNormalizedDualDensity_abs_lt_compact_at_regularWall
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t z y.val / mhat y.val| < ε := by
  have hN := scalarFellerN_lt_top_at_regularWall (W := W) R D hc hk q₀
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  have hRaw (η : ℝ) (hη : 0 < η) :
      ∀ᶠ y : I in scalarEndpointStartFilter I (wall : EReal),
        ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ z ∈ K, |phat t y.val z| < η := by
    cases isLower
    · change (wall : EReal) = scalarAbsorbingUpper I at hWall
      rw [hWall]
      have hSigma : scalarFellerUpperSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property]
      exact G.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top R.dual hNull hc hkhat
        hK hKI q₀ hSigma T hη
    · change (wall : EReal) = scalarAbsorbingLower I at hWall
      rw [hWall]
      have hSigma : scalarFellerLowerSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property]
      exact G.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top R.dual hNull hc hkhat
        hK hKI q₀ hSigma T hη
  have hInv : ContinuousOn (fun z => (mhat z)⁻¹) K :=
    ((R.scaleDensity_continuousOn hc k).mono hKI).inv₀ (fun z _ => (scalarScaleDensity_pos a b c hk z).ne')
  obtain ⟨D₀,hD⟩ := hK.exists_bound_of_continuousOn hInv
  let M := max D₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hRaw (ε/M) (div_pos hε hM)] with y hy t ht htT z hz
  have hZ := (scalarScaleDensity_pos a b c hk z).ne'
  have hY := (scalarScaleDensity_pos a b c hk y.val).ne'
  have hSwap : phat t z y.val / mhat y.val = phat t y.val z / mhat z := by
    apply (div_eq_div_iff hY hZ).mpr
    exact actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z,hKI hz⟩ y
  rw [hSwap,div_eq_mul_inv,abs_mul]
  have hD' : |(mhat z)⁻¹| ≤ M :=
    ((by simpa only [Real.norm_eq_abs] using hD z hz : |(mhat z)⁻¹| ≤ D₀)).trans (le_max_left _ _)
  calc
    _ ≤ |phat t y.val z| * M := mul_le_mul_of_nonneg_left hD' (abs_nonneg _)
    _ < (ε/M)*M := mul_lt_mul_of_pos_right (hy t ht htT z hz) hM
    _ = ε := div_mul_cancel₀ _ hM.ne'

include W D in
theorem normalizedDualDensity_wall_cutoff_tendsto_zero
    (q₀ y : I) {t : ℝ≥0} (ht : 0 < t)
    {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n =>
      let z := if isLower then J.lower n else J.upper n
      phat t y.val z / mhat z) atTop (𝓝 0) := by
  have hKI : ({y.val} : Set ℝ) ⊆ I := singleton_subset_iff.mpr y.property
  have hTrace : Tendsto (fun z : I => phat t y.val z.val / mhat z.val)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_actualNormalizedDualDensity_abs_lt_compact_at_regularWall
      (W := W) G R D hNull hc hk isCompact_singleton hKI q₀ t hε] with z hz
    rw [Real.dist_eq,sub_zero]
    exact hz t ht le_rfl y.val (mem_singleton y.val)
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  cases isLower
  · change (wall : EReal) = scalarAbsorbingUpper I at hWall
    rw [hWall] at hTrace
    simpa only [Function.comp_def,ite_false, Bool.false_eq_true] using
      hTrace.comp (scalarInteriorExhaustion_tendsto_upperStartFilter J)
  · change (wall : EReal) = scalarAbsorbingLower I at hWall
    rw [hWall] at hTrace
    simpa only [Function.comp_def,ite_true] using
      hTrace.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter J)

include W D in
theorem actualDualDensity_wall_cutoff_tendsto_zero
    (q₀ y : I) {t : ℝ≥0} (ht : 0 < t) {d : ℝ} (J : ScalarInteriorExhaustion I d) :
    Tendsto (fun n => phat t (if isLower then J.lower n else J.upper n) y.val)
      atTop (𝓝 0) := by
  have hKI : ({y.val} : Set ℝ) ⊆ I := singleton_subset_iff.mpr y.property
  have hN := scalarFellerN_lt_top_at_regularWall (W := W) R D hc hk q₀
  have hTrace : Tendsto (fun z : I => phat t z.val y.val)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
    cases isLower
    · change (wall : EReal) = scalarAbsorbingUpper I at hWall
      rw [hWall]
      have hSigma : scalarFellerUpperSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property]
      filter_upwards [G.eventually_actualDensity_abs_lt_compact_of_upperSigma_lt_top
        R.dual hNull hc hkhat isCompact_singleton hKI q₀ hSigma t hε] with z hz
      rw [Real.dist_eq,sub_zero]
      exact hz t ht le_rfl y.val (mem_singleton y.val)
    · change (wall : EReal) = scalarAbsorbingLower I at hWall
      rw [hWall]
      have hSigma : scalarFellerLowerSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property]
      filter_upwards [G.eventually_actualDensity_abs_lt_compact_of_lowerSigma_lt_top
        R.dual hNull hc hkhat isCompact_singleton hKI q₀ hSigma t hε] with z hz
      rw [Real.dist_eq,sub_zero]
      exact hz t ht le_rfl y.val (mem_singleton y.val)
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  cases isLower
  · change (wall : EReal) = scalarAbsorbingUpper I at hWall
    rw [hWall] at hTrace
    simpa only [Function.comp_def,ite_false, Bool.false_eq_true] using
      hTrace.comp (scalarInteriorExhaustion_tendsto_upperStartFilter J)
  · change (wall : EReal) = scalarAbsorbingLower I at hWall
    rw [hWall] at hTrace
    simpa only [Function.comp_def,ite_true] using
      hTrace.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter J)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
