module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFNeumann
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerFiniteScaleDensityTraces
import Mathlib.Tactic

/-! The first source derivative of the actual continued one-wall density
has zero trace at the regular reflecting wall. The estimate is uniform over
compact interior terminal sets and bounded positive times. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

set_option quotPrecheck false
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "khat" => (1/(a c*k))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k
local notation "speedhat" => scalarSpeedDensity a (fun z => deriv a z-b z) c khat

/-- Exact derivative form of speed symmetry, with the physical scale factor
retained. Both differentiations are of the actual killed dual density. -/
theorem actualDualDensity_start_deriv_eq_scale_mul_normalized_terminal_deriv
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    deriv (fun z => phat t z x.val) y.val =
      mhat x.val * deriv (fun z => phat t x.val z / mhat z) y.val := by
  have hd := (actualLifetimeRegularDensity_differentiableAt_start G R.dual hNull hc hkhat
    ht y.property x).hasDerivAt.div_const (mhat x.val)
  have heq : (fun z => phat t x.val z / mhat z) =ᶠ[𝓝 y.val]
      (fun z => phat t z x.val / mhat x.val) := by
    filter_upwards [R.isOpen.mem_nhds y.property] with z hz
    apply (div_eq_div_iff (scalarScaleDensity_pos a b c hk z).ne'
      (scalarScaleDensity_pos a b c hk x.val).ne').mpr
    exact (actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z,hz⟩ x).symm
  have hder := (hd.congr_of_eventuallyEq heq).deriv
  rw [hder]
  exact (mul_div_cancel₀ _ (scalarScaleDensity_pos a b c hk x.val).ne').symm

private theorem normalizedDualDensity_terminal_deriv_eq_dualSpeed
    (t : ℝ≥0) (x : ℝ) {y : ℝ} (hy : y ∈ I) :
    deriv (fun z => phat t x z / mhat z) y =
      deriv (fun z => phat t x z / speedhat z) y := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [R.isOpen.mem_nhds hy] with z hz
  rw [R.dual_speedDensity hc hz hk]


include W D in
/-- The actual normalized dual terminal derivative vanishes uniformly as
its dual starting point approaches the regular reflecting primal wall. -/
theorem eventually_actualNormalizedDualDensity_terminalDeriv_abs_lt_compact_at_regularWall
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ y ∈ K,
        |deriv (fun z => phat t x.val z / mhat z) y| < ε := by
  have hN := scalarFellerN_lt_top_at_regularWall (W := W) R D hc hk q₀
  have hWall := W.physicalWall_eq_scalarAbsorbingEndpoint R.ordConnected D.endpoint_outside
  have hRaw :
      ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal),
        ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ y ∈ K,
          |deriv (fun z => phat t x.val z / speedhat z) y| < ε := by
    cases isLower
    · change (wall : EReal) = scalarAbsorbingUpper I at hWall
      rw [hWall]
      have hSigma : scalarFellerUpperSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerUpperSigma_eq_upperN hc hk q₀.property]
      exact G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_upperSigma_lt_top
        R.dual hNull hc hkhat hK hKI q₀ hSigma T hε
    · change (wall : EReal) = scalarAbsorbingLower I at hWall
      rw [hWall]
      have hSigma : scalarFellerLowerSigma a (fun z => deriv a z-b z) I c khat q₀.val < ⊤ := by
        rwa [R.dual_fellerLowerSigma_eq_lowerN hc hk q₀.property]
      exact G.eventually_actualNormalizedDensity_terminalDeriv_abs_lt_compact_of_lowerSigma_lt_top
        R.dual hNull hc hkhat hK hKI q₀ hSigma T hε
  filter_upwards [hRaw] with x hx t ht htT y hy
  rw [normalizedDualDensity_terminal_deriv_eq_dualSpeed G R hNull hc hk t x.val (hKI hy)]
  exact hx t ht htT y hy

include W D in
/-- The mixed dual derivative giving the A source derivative has zero
trace uniformly over compact terminal points and bounded positive times. -/
theorem eventually_actualDualDensity_startDeriv_abs_lt_compact_at_regularWall
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (q₀ : I) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ y ∈ K,
        |deriv (fun z => phat t z x.val) y| < ε := by
  let M := mhat wall + 1
  have hM : 0 < M := add_pos (scalarScaleDensity_pos a b c hk wall) zero_lt_one
  have hVal : Tendsto (fun x : I => x.val)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝[I] wall) :=
    (map_val_scalarEndpointStartFilter_coe (I := I) wall).le
  have hScale := (scaleDensity_tendsto_regularWall (W := W) R D hc hk).comp hVal
  have hTrace := eventually_actualNormalizedDualDensity_terminalDeriv_abs_lt_compact_at_regularWall
    (W := W) G R D hNull hc hk hK hKI q₀ T (div_pos hε hM)
  filter_upwards [hTrace,hScale.eventually (gt_mem_nhds (lt_add_one (mhat wall)))]
    with x hx hscale t ht htT y hy
  rw [actualDualDensity_start_deriv_eq_scale_mul_normalized_terminal_deriv G R hNull hc hk ht x ⟨y,hKI hy⟩,
    abs_mul,abs_of_pos (scalarScaleDensity_pos a b c hk x.val)]
  calc
    _ ≤ M * |deriv (fun z => phat t x.val z / mhat z) y| :=
      mul_le_mul_of_nonneg_right hscale.le (abs_nonneg _)
    _ < M * (ε/M) := mul_lt_mul_of_pos_left (hx t ht htT y hy) hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

include G R D hNull hc hk L hb hρ hNoise in
/-- The actual continued primal A entry has uniformly vanishing first
starting derivative at its regular reflecting wall. No wall-value density
or wall derivative is assumed by this interior trace theorem. -/
theorem eventually_averagedDensity_startDeriv_abs_lt_compact_at_regularWall
    (q₀ u v : I) (huv : u.val < v.val)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal),
      ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ y ∈ K,
        |deriv (fun z => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v z y) x.val| < ε := by
  filter_upwards [eventually_actualDualDensity_startDeriv_abs_lt_compact_at_regularWall
    (W := W) G R D hNull hc hk hK hKI q₀ T hε] with x hx t ht htT y hy
  rw [(F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
    ht u v x ⟨y,hKI hy⟩ huv).deriv,abs_neg]
  exact hx t ht htT y hy

include G R D hNull hc hk L hb hρ hNoise in
/-- The pointwise Neumann trace of the actual continued A entry on the
physical interior-side neighborhood filter. -/
theorem tendsto_deriv_averagedDensity_start_regularWall
    (q₀ u v y : I) (huv : u.val < v.val)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (deriv (fun x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v x y.val))
      (𝓝[I] wall) (𝓝 0) := by
  have hTrace : Tendsto (fun x : I =>
      deriv (fun z => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v z y.val) x.val)
      (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [F.eventually_averagedDensity_startDeriv_abs_lt_compact_at_regularWall
      G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd isCompact_singleton
      (singleton_subset_iff.mpr y.property) t hε] with x hx
    rw [Real.dist_eq,sub_zero]
    exact hx t ht le_rfl y.val (mem_singleton y.val)
  change Tendsto (deriv (fun x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v x y.val) ∘
    fun x : I => x.val) (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) at hTrace
  rw [Tendsto,← map_map,map_val_scalarEndpointStartFilter_coe] at hTrace
  exact hTrace


private theorem actualDualDensity_terminal_eq_zero_of_notMem (t : ℝ≥0)
    {z : ℝ} (hz : z ∉ I) (x : ℝ) : phat t x z = 0 := by
  simp [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,
    scalarSpeedWeight,indicator_of_notMem hz]

private theorem mixedDualIntegrand_eq_zero_of_notMem (t : ℝ≥0) (y : ℝ)
    {z : ℝ} (hz : z ∉ I) : -deriv (fun x => phat t x z) y = 0 := by
  have heq : (fun x => phat t x z) = fun _ => 0 :=
    funext fun x => actualDualDensity_terminal_eq_zero_of_notMem G R hNull hc hk t hz x
  rw [heq]
  simp

include W D in
private theorem mixedDualIntegrand_regularWall_continuity
    (q₀ y : I) {t : ℝ≥0} (ht : 0 < t) :
    let J := fun z => -deriv (fun x => phat t x z) y.val
    ContinuousOn J I ∧ Measurable J ∧ ContinuousAt J wall ∧ J wall = 0 := by
  classical
  let J := fun z => -deriv (fun x => phat t x z) y.val
  have hJI : ContinuousOn J I :=
    ((actualLifetimeRegularDensity_start_deriv_continuousOn_pair G R.dual hNull hc hkhat ht).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨y.property,hz⟩)).neg
  have hZero {z : ℝ} (hz : z ∉ I) : J z = 0 :=
    mixedDualIntegrand_eq_zero_of_notMem G R hNull hc hk t y.val hz
  have hJwall : J wall = 0 := hZero D.endpoint_outside
  have hMeas : Measurable J := by
    have h := hJI.measurable_piecewise (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const R.isOpen.measurableSet
    have heq : I.piecewise J (fun _ => 0) = J := by
      funext z
      by_cases hz : z ∈ I <;> simp [Set.piecewise,hz,hZero]
    rwa [heq] at h
  have hTrace : Tendsto J (𝓝[I] wall) (𝓝 0) := by
    have h : Tendsto (fun z : I => J z.val)
        (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [eventually_actualDualDensity_startDeriv_abs_lt_compact_at_regularWall
        (W := W) G R D hNull hc hk isCompact_singleton
        (singleton_subset_iff.mpr y.property) q₀ t hε] with z hz
      rw [Real.dist_eq,sub_zero,abs_neg]
      exact hz t ht le_rfl y.val (mem_singleton y.val)
    change Tendsto (J ∘ fun z : I => z.val) (scalarEndpointStartFilter I (wall : EReal)) (𝓝 0) at h
    rw [Tendsto,← map_map,map_val_scalarEndpointStartFilter_coe] at h
    exact h
  have hCI : ContinuousWithinAt J I wall := by
    rw [ContinuousWithinAt,hJwall]
    exact hTrace
  have hCE : ContinuousWithinAt J Iᶜ wall :=
    continuousWithinAt_const.congr (fun z hz => hZero hz) hJwall
  have hC := hCI.union hCE
  rw [union_compl_self,continuousWithinAt_univ] at hC
  exact ⟨hJI,hMeas,hC,hJwall⟩

include W R D in
private theorem uIcc_interior_regularWall_subset (u : I) : uIcc u.val wall ⊆ insert wall I := by
  obtain ⟨n,hn⟩ := W.covers u.val u.property
  have hSide := W.strict_side_of_mem R.ordConnected D.endpoint_outside u.property
  have hU : u.val ∈ Icc (W.lower n) (W.upper n) := by
    cases isLower
    · exact ⟨hn.le,hSide.le⟩
    · exact ⟨hSide.le,hn.le⟩
  have hWall : wall ∈ Icc (W.lower n) (W.upper n) := by
    have hGap := (W.lower_lt_upper n).le
    cases isLower
    · exact ⟨hGap,le_rfl⟩
    · exact ⟨le_rfl,hGap⟩
  exact (uIcc_subset_Icc hU hWall).trans (W.chart_subset_state n)

include W D in
/-- The actual relative-integral extension has zero first derivative at
its regular wall. This does not identify a wall-start transition density. -/
theorem relativeDensity_start_hasDerivAt_zero_regularWall
    (q₀ u y : I) {t : ℝ≥0} (ht : 0 < t) :
    HasDerivAt (fun x => relativeDensity G hNull R hc hk t x u.val y.val) 0 wall := by
  obtain ⟨hJI,hJm,hJwall,hZero⟩ := mixedDualIntegrand_regularWall_continuity
    (W := W) G R D hNull hc hk q₀ y ht
  let J := fun z => -deriv (fun x => phat t x z) y.val
  have hC : ContinuousOn J (insert wall I) := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hJwall.continuousWithinAt
    · exact (hJI.continuousAt (R.isOpen.mem_nhds hz)).continuousWithinAt
  have hi : IntervalIntegrable J volume u.val wall :=
    (hC.mono (uIcc_interior_regularWall_subset (W := W) R D u)).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    hJm.stronglyMeasurable.stronglyMeasurableAtFilter hJwall
  change J wall = 0 at hZero
  rw [hZero] at hd
  exact hd


include G R D hNull hc hk L hb hρ hNoise in
/-- The actual defining relative-integral extension of the averaged A entry
has zero derivative at its regular wall. Matching this wall value with the
wall-start transition law is a separate measure-identification theorem. -/
theorem averagedDensity_start_hasDerivAt_zero_regularWall
    (q₀ u v y : I) (_huv : u.val < v.val) {t : ℝ≥0} (ht : 0 < t) :
    HasDerivAt (fun x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v x y.val)
      0 wall := by
  obtain ⟨hJI,hJm,hJwall,hZero⟩ := mixedDualIntegrand_regularWall_continuity
    (W := W) G R D hNull hc hk q₀ y ht
  let J := fun z => -deriv (fun x => phat t x z) y.val
  let Q := fun x => ∫ z in u.val..x, J z
  have hJU (z : ℝ) (hz : z ∈ I) : IntervalIntegrable J volume u.val z :=
    (hJI.mono (R.ordConnected.uIcc_subset u.property hz)).intervalIntegrable
  have hQd (z : ℝ) (hz : z ∈ I) : HasDerivAt Q (J z) z :=
    intervalIntegral.integral_hasDerivAt_right (hJU z hz)
      hJm.stronglyMeasurable.stronglyMeasurableAtFilter
      (hJI.continuousAt (R.isOpen.mem_nhds hz))
  have hQC : ContinuousOn Q I := fun z hz => (hQd z hz).continuousAt.continuousWithinAt
  have hCW : ContinuousOn J (insert wall I) := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hJwall.continuousWithinAt
    · exact (hJI.continuousAt (R.isOpen.mem_nhds hz)).continuousWithinAt
  have hJW : IntervalIntegrable J volume u.val wall :=
    (hCW.mono (uIcc_interior_regularWall_subset (W := W) R D u)).intervalIntegrable
  have hNear : ∀ᶠ x in 𝓝 wall, IntervalIntegrable J volume wall x :=
    hJwall.tendsto.eventually_intervalIntegrable
      hJm.stronglyMeasurable.stronglyMeasurableAtFilter (volume.finiteAt_nhds wall)
      tendsto_const_nhds tendsto_id
  have hQwall : HasDerivAt Q 0 wall :=
    relativeDensity_start_hasDerivAt_zero_regularWall (W := W) G R D hNull hc hk q₀ u y ht
  let m := scalarSpeedDensity a b c k
  let S := Ioc u.val v.val
  have hSI : Icc u.val v.val ⊆ I := R.ordConnected.out u.property v.property
  have hm : IntegrableOn m S :=
    ((R.speedDensity_continuousOn hc hk).mono hSI).integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hmQ : IntegrableOn (fun z => m z * Q z) S :=
    (((R.speedDensity_continuousOn hc hk).mul hQC).mono hSI).integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  let A₀ := ∫ z in S, m z
  let B₀ := ∫ z in S, m z * Q z
  let C₀ := m y.val * (F.realTimeKernel hNull R D L hb hρ hNoise t y.val).real S
  let mass := (scalarSpeedMeasure a b I c k).real S
  have hD : HasDerivAt (fun x => (C₀ + (A₀ * Q x - B₀)) / mass) 0 wall := by
    simpa only [mul_zero,zero_div] using (((hQwall.const_mul A₀).sub_const B₀).const_add C₀).div_const mass
  apply hD.congr_of_eventuallyEq
  filter_upwards [hNear] with x hx
  have hJX := hJW.trans hx
  have hRel (z : ℝ) (hz : z ∈ S) :
      relativeDensity G hNull R hc hk t x z y.val = Q x - Q z := by
    exact (intervalIntegral.integral_interval_sub_left hJX
      (hJU z (hSI (Ioc_subset_Icc_self hz)))).symm
  have hInt : (∫ z in S, m z * relativeDensity G hNull R hc hk t x z y.val) = A₀ * Q x - B₀ := by
    calc
      _ = ∫ z in S, m z * Q x - m z * Q z := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        change m z * relativeDensity G hNull R hc hk t x z y.val = m z * Q x - m z * Q z
        rw [hRel z hz,mul_sub]
      _ = _ := by
        rw [integral_sub (hm.mul_const (Q x)) hmQ,integral_mul_const]
  change (C₀ + ∫ z in S, m z * relativeDensity G hNull R hc hk t x z y.val) / mass = _
  rw [hInt]

include G R D hNull hc hk L hb hρ hNoise in
/-- Physical one-sided Neumann data of the defined averaged A extension. -/
theorem averagedDensity_start_hasDerivWithinAt_zero_regularWall
    (q₀ u v y : I) (huv : u.val < v.val) {t : ℝ≥0} (ht : 0 < t) :
    HasDerivWithinAt
      (fun x => F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v x y.val)
      0 (insert wall I) wall :=
  (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v y huv ht).hasDerivWithinAt

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
