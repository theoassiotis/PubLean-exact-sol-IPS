module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityAtStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFContinuity
import Mathlib.Analysis.Calculus.MeanValue

/-! Joint continuations of the actual reflecting one-wall density and cumulative, including the first Neumann jets. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 750000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

private theorem continuousOn_insertWall_of_uniform_bound
    {I : Set ℝ} (hI : IsOpen I) {wall : ℝ} (hWall : wall ∈ closure I)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hInt : ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)))
    (hB : ∀ (T : ℝ) (K : Set ℝ), IsCompact K → K ⊆ I →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ I ∩ Metric.ball wall δ,
        ∀ y ∈ K, |f t x y - f t wall y| ≤ |x-wall|) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) := by
  let Dom := Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)
  intro w hw
  rcases mem_insert_iff.mp hw.2.1 with hWallX | hx
  · obtain ⟨l,r,hl,hr,hKI⟩ := scalar_open_interval_margin hI hw.2.2
    let K := Icc l r
    let T := w.1 + 1
    have htT : w.1 < T := by dsimp [T]; linarith
    obtain ⟨δ,hδ,hBound⟩ := hB T K isCompact_Icc hKI
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨x₀,hx₀,hxDist⟩ := (Metric.mem_closure_iff.mp hWall)
      (min δ (ε/8)) (lt_min hδ (by positivity))
    have hDist₀ : |x₀-wall| < min δ (ε/8) := by
      simpa only [Real.dist_eq,abs_sub_comm] using hxDist
    have hxBall : x₀ ∈ Metric.ball wall δ := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact hDist₀.trans_le (min_le_left _ _)
    let e (v : ℝ × ℝ × ℝ) := (v.1,x₀,v.2.2)
    have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd)
    have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) := isOpen_Ioi.prod (hI.prod hI)
    have hMem : e w ∈ Ioi (0 : ℝ) ×ˢ (I ×ˢ I) := ⟨hw.1,hx₀,hw.2.2⟩
    have hg : ContinuousAt (fun v : ℝ × ℝ × ℝ => f v.1 x₀ v.2.2) w :=
      (hInt.continuousAt (hOpen.mem_nhds hMem)).comp he.continuousAt
    have hgNear : ∀ᶠ v in 𝓝[Dom] w, |f v.1 x₀ v.2.2 - f w.1 x₀ w.2.2| < ε/4 :=
      (Metric.tendsto_nhds.mp (hg.tendsto.mono_left nhdsWithin_le_nhds) (ε/4)
        (by positivity)).mono fun _ h => by simpa only [Real.dist_eq] using h
    have hTime : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.1 < T :=
      (continuous_fst.continuousAt.tendsto.eventually (Iio_mem_nhds htT)).filter_mono nhdsWithin_le_nhds
    have hTerm : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.2.2 ∈ K :=
      (continuous_snd.snd.continuousAt.tendsto.eventually (Icc_mem_nhds hl hr)).filter_mono
        nhdsWithin_le_nhds
    have hStart : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.2.1 ∈ Metric.ball wall (min δ (ε/4)) := by
      have hN : Metric.ball wall (min δ (ε/4)) ∈ 𝓝 w.2.1 := by
        rw [hWallX]
        exact Metric.ball_mem_nhds wall (lt_min hδ (by positivity))
      exact (continuous_snd.fst.continuousAt.tendsto.eventually hN).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Dom) (a := w),hgNear,hTime,hTerm,hStart]
      with v hv hgV htV hyV hxV
    have hDistV : |v.2.1-wall| < min δ (ε/4) := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hxV
    have hvWall : |f v.1 v.2.1 v.2.2 - f v.1 wall v.2.2| ≤ |v.2.1-wall| := by
      rcases mem_insert_iff.mp hv.2.1 with hEq | hI'
      · simp [hEq]
      · exact hBound v.1 hv.1 htV.le v.2.1
          ⟨hI',by simpa only [Metric.mem_ball,Real.dist_eq] using hDistV.trans_le (min_le_left _ _)⟩
          v.2.2 hyV
    have hV₀ := hBound v.1 hv.1 htV.le x₀ ⟨hx₀,hxBall⟩ v.2.2 hyV
    have hW₀ := hBound w.1 hw.1 htT.le x₀ ⟨hx₀,hxBall⟩ w.2.2 ⟨hl.le,hr.le⟩
    have h₁ := abs_sub_le (f v.1 v.2.1 v.2.2) (f v.1 wall v.2.2) (f w.1 wall w.2.2)
    have h₂ := abs_sub_le (f v.1 wall v.2.2) (f v.1 x₀ v.2.2) (f w.1 wall w.2.2)
    have h₃ := abs_sub_le (f v.1 x₀ v.2.2) (f w.1 x₀ w.2.2) (f w.1 wall w.2.2)
    change dist (f v.1 v.2.1 v.2.2) (f w.1 w.2.1 w.2.2) < ε
    rw [Real.dist_eq,hWallX]
    rw [abs_sub_comm (f v.1 wall v.2.2) (f v.1 x₀ v.2.2)] at h₂
    have hSmV : |v.2.1-wall| < ε/4 := hDistV.trans_le (min_le_right _ _)
    have hSm₀ : |x₀-wall| < ε/8 := hDist₀.trans_le (min_le_right _ _)
    linarith only [h₁,h₂,h₃,hvWall,hV₀,hW₀,hgV,hSmV,hSm₀,hε]
  · exact (hInt.continuousAt ((isOpen_Ioi.prod (hI.prod hI)).mem_nhds
      ⟨hw.1,hx,hw.2.2⟩)).continuousWithinAt


private theorem continuousOn_insertWall_of_uniform_zero
    {I : Set ℝ} (hI : IsOpen I) {wall : ℝ}
    (f : ℝ → ℝ → ℝ → ℝ)
    (hInt : ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)))
    (hZero : ∀ t : ℝ, 0 < t → ∀ y ∈ I, f t wall y = 0)
    (hB : ∀ (T : ℝ) (K : Set ℝ), IsCompact K → K ⊆ I → ∀ ε > (0 : ℝ),
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ I ∩ Metric.ball wall δ,
        ∀ y ∈ K, |f t x y| < ε) :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) := by
  let Dom := Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)
  intro w hw
  rcases mem_insert_iff.mp hw.2.1 with hWallX | hx
  · obtain ⟨l,r,hl,hr,hKI⟩ := scalar_open_interval_margin hI hw.2.2
    let T := w.1+1
    have htT : w.1 < T := by dsimp [T]; linarith
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hBound⟩ := hB T (Icc l r) isCompact_Icc hKI ε hε
    have hTime : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.1 < T :=
      (continuous_fst.continuousAt.tendsto.eventually (Iio_mem_nhds htT)).filter_mono nhdsWithin_le_nhds
    have hTerm : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.2.2 ∈ Icc l r :=
      (continuous_snd.snd.continuousAt.tendsto.eventually (Icc_mem_nhds hl hr)).filter_mono
        nhdsWithin_le_nhds
    have hStart : ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝[Dom] w, v.2.1 ∈ Metric.ball wall δ := by
      have hN : Metric.ball wall δ ∈ 𝓝 w.2.1 := by
        rw [hWallX]
        exact Metric.ball_mem_nhds wall hδ
      exact (continuous_snd.fst.continuousAt.tendsto.eventually hN).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Dom) (a := w),hTime,hTerm,hStart]
      with v hv htV hyV hxV
    rw [Real.dist_eq,hWallX,hZero w.1 hw.1 w.2.2 hw.2.2,sub_zero]
    rcases mem_insert_iff.mp hv.2.1 with hEq | hI'
    · rw [hEq,hZero v.1 hv.1 v.2.2 hv.2.2,abs_zero]; exact hε
    · exact hBound v.1 hv.1 htV.le v.2.1 ⟨hI',hxV⟩ v.2.2 hyV
  · exact (hInt.continuousAt ((isOpen_Ioi.prod (hI.prod hI)).mem_nhds
      ⟨hw.1,hx,hw.2.2⟩)).continuousWithinAt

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

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk

include W R D in
private theorem wall_segment_subset_state (u : I) : uIcc u.val wall ⊆ insert wall I := by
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

variable (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))


include W in
/-- The physical wall of the half-closed exhaustion lies in the closure of the scalar interior. -/
theorem physicalWall_mem_closure : wall ∈ closure I := by
  have hGap := W.wall_gap 0
  cases isLower
  · change W.cutoff 0 < wall at hGap
    apply closure_mono (W.inside 0)
    change wall ∈ closure (Ico (W.cutoff 0) wall)
    rw [closure_Ico hGap.ne]
    exact right_mem_Icc.mpr hGap.le
  · change wall < W.cutoff 0 at hGap
    apply closure_mono (W.inside 0)
    change wall ∈ closure (Ioc wall (W.cutoff 0))
    rw [closure_Ioc hGap.ne]
    exact left_mem_Icc.mpr hGap.le

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
private theorem averagedDensity_uniform_bound_boundedTime (T : ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ I ∩ Metric.ball wall δ,
      ∀ y ∈ K, |p t.toNNReal u v x y - p t.toNNReal u v wall y| ≤ |x-wall| := by
  have hTrace := F.eventually_averagedDensity_startDeriv_abs_lt_compact_at_regularWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hK hKI T.toNNReal zero_lt_one
  have hB : ∀ᶠ x in 𝓝[I] wall, ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
      |deriv (fun z => p t.toNNReal u v z y) x| ≤ 1 := by
    rw [← map_val_scalarEndpointStartFilter_coe]
    change ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal), ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
      |deriv (fun z => p t.toNNReal u v z y) x.val| ≤ 1
    filter_upwards [hTrace] with x hx t ht hT y hy
    exact (hx t.toNNReal (Real.toNNReal_pos.mpr ht) (Real.toNNReal_mono hT) y hy).le
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhdsWithin_iff.mp hB
  refine ⟨r,hr,?_⟩
  intro t ht hT x hx y hy
  have ht' := Real.toNNReal_pos.mpr ht
  have hSeg := wall_segment_subset_state (W := W) R D ⟨x,hx.1⟩
  have hBall : uIcc x wall ⊆ Metric.ball wall r := by
    rw [← segment_eq_uIcc]
    exact (convex_ball wall r).segment_subset hx.2 (Metric.mem_ball_self hr)
  have hDiff (z : ℝ) (hz : z ∈ uIcc x wall) :
      DifferentiableAt ℝ (fun w => p t.toNNReal u v w y) z := by
    rcases mem_insert_iff.mp (hSeg hz) with rfl | hzI
    · exact (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v ⟨y,hKI hy⟩ huv ht').differentiableAt
    · exact (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
        ht' u v ⟨z,hzI⟩ ⟨y,hKI hy⟩ huv).differentiableAt
  have hNorm (z : ℝ) (hz : z ∈ uIcc x wall) : ‖deriv (fun w => p t.toNNReal u v w y) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    rcases mem_insert_iff.mp (hSeg hz) with rfl | hzI
    · rw [(F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v ⟨y,hKI hy⟩ huv ht').deriv]
      norm_num
    · exact hrB ⟨hBall hz,hzI⟩ t ht hT y hy
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_uIcc x wall).norm_image_sub_le_of_norm_deriv_le hDiff hNorm right_mem_uIcc left_mem_uIcc

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The actual A density is jointly continuous through the regular
reflecting start at positive time and for interior terminal coordinates. -/
theorem averagedDensity_joint_continuousOn_insertWall :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => p w.1.toNNReal u v w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) :=
  continuousOn_insertWall_of_uniform_bound R.isOpen (physicalWall_mem_closure (W := W))
    (fun t x y => p t.toNNReal u v x y)
    (F.averagedDensity_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd u v huv.le)
    (fun T _ hK hKI => F.averagedDensity_uniform_bound_boundedTime G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd T hK hKI)

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The actual first A start derivative extends jointly continuously
through the regular reflecting wall and vanishes there. -/
theorem averagedDensity_start_deriv_joint_continuousOn_insertWall :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => deriv (fun s => p w.1.toNNReal u v s w.2.2) w.2.1)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) := by
  refine continuousOn_insertWall_of_uniform_zero R.isOpen
    (fun t x y => deriv (fun s => p t.toNNReal u v s y) x)
    (F.averagedDensity_start_deriv_joint_continuousOn G hNull R D L hb hρ hNoise hc hk
      q₀.property hEnd u v huv) (fun t ht y hy => ?_) (fun T K hK hKI ε hε => ?_)
  · exact (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v ⟨y,hy⟩ huv (Real.toNNReal_pos.mpr ht)).deriv
  · have hTrace := F.eventually_averagedDensity_startDeriv_abs_lt_compact_at_regularWall
      G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hK hKI T.toNNReal hε
    have hB : ∀ᶠ x in 𝓝[I] wall, ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
        |deriv (fun z => p t.toNNReal u v z y) x| < ε := by
      rw [← map_val_scalarEndpointStartFilter_coe]
      change ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal), ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
        |deriv (fun z => p t.toNNReal u v z y) x.val| < ε
      filter_upwards [hTrace] with x hx t ht hT y hy
      exact hx t.toNNReal (Real.toNNReal_pos.mpr ht) (Real.toNNReal_mono hT) y hy
    obtain ⟨δ,hδ,hBδ⟩ := Metric.mem_nhdsWithin_iff.mp hB
    exact ⟨δ,hδ,fun t ht hT x hx y hy => hBδ ⟨hx.2,hx.1⟩ t ht hT y hy⟩

private def cumulativeStartJet (t x y : ℝ) : ℝ := by
  classical
  exact if x = wall then 0 else deriv (fun z => F.absorbedRealCDF t.toNNReal z y) x

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
private theorem cumulativeStartJet_uniform_small_boundedTime (T : ℝ) {K : Set ℝ}
    (hK : IsCompact K) (hKI : K ⊆ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ I ∩ Metric.ball wall δ,
      ∀ y ∈ K, |cumulativeStartJet F t x y| < ε := by
  let m := scalarScaleDensity a b c k
  let M := m wall+1
  have hM : 0 < M := add_pos (scalarScaleDensity_pos a b c hk _) zero_lt_one
  let ℓ := scalarEndpointStartFilter I (wall : EReal)
  have hm := (scaleDensity_tendsto_regularWall (W := W) R D hc hk).comp
    (map_val_scalarEndpointStartFilter_coe (I := I) wall).le
  have hM' : ∀ᶠ x : I in ℓ, |m x.val| ≤ M := by
    have hLess : m wall < M := by dsimp [M]; linarith
    filter_upwards [hm.eventually (Iio_mem_nhds hLess)] with x hx
    rw [abs_of_pos (scalarScaleDensity_pos a b c hk x.val)]
    exact hx.le
  have hNorm := eventually_actualNormalizedDualDensity_abs_lt_compact_at_regularWall
    (W := W) G R D hNull hc hk hK hKI q₀ T.toNNReal (div_pos hε hM)
  have hB : ∀ᶠ x in 𝓝[I] wall, ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
      |cumulativeStartJet F t x y| < ε := by
    rw [← map_val_scalarEndpointStartFilter_coe]
    change ∀ᶠ x : I in ℓ, ∀ t : ℝ, 0 < t → t ≤ T → ∀ y ∈ K,
      |cumulativeStartJet F t x.val y| < ε
    filter_upwards [hM',hNorm] with x hx hD t ht hT y hy
    have htx := Real.toNNReal_pos.mpr ht
    have hne : x.val ≠ wall := fun he => D.endpoint_outside (he ▸ x.property)
    let kh := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    let ph := actualLifetimeRegularDensity G R.dual hNull hc kh t.toNNReal y x.val
    have hDerivative := F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise
      hc hk q₀.property hEnd htx x ⟨y,hKI hy⟩
    have he : cumulativeStartJet F t x.val y = -ph := by
      rw [cumulativeStartJet,ite_eq_right hne]
      exact hDerivative.deriv
    rw [he,abs_neg, show ph = (ph/m x.val)*m x.val from
      (div_mul_cancel₀ _ (scalarScaleDensity_pos a b c hk x.val).ne').symm,abs_mul]
    calc
      _ ≤ |ph / m x.val| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ < (ε/M)*M := mul_lt_mul_of_pos_right (hD _ htx (Real.toNNReal_mono hT) y hy) hM
      _ = ε := div_mul_cancel₀ _ hM.ne'
  obtain ⟨δ,hδ,hBδ⟩ := Metric.mem_nhdsWithin_iff.mp hB
  exact ⟨δ,hδ,fun t ht hT x hx y hy => hBδ ⟨hx.2,hx.1⟩ t ht hT y hy⟩

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
private theorem cumulativeStartJet_hasDerivWithinAt {t x y : ℝ} (ht : 0 < t)
    (hx : x ∈ insert wall I) (hy : y ∈ I) :
    HasDerivWithinAt (fun z => F.absorbedRealCDF t.toNNReal z y)
      (cumulativeStartJet F t x y) (insert wall I) x := by
  rcases mem_insert_iff.mp hx with rfl | hx
  · rw [cumulativeStartJet,ite_eq_left rfl]
    exact F.absorbedRealCDF_start_hasDerivWithinAt_zero_at_regularWall G R D hNull hc hk L hb hρ hNoise
      q₀ ⟨y,hy⟩ hEnd (Real.toNNReal_pos.mpr ht)
  · have hn : x ≠ wall := fun he => D.endpoint_outside (he ▸ hx)
    rw [cumulativeStartJet,ite_eq_right hn]
    exact (F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩).differentiableAt.hasDerivAt.hasDerivWithinAt

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- The actual one-wall B cumulative extends jointly continuously through
the reflecting start on the positive-time domain. -/
theorem absorbedRealCDF_joint_continuousOn_insertWall :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => F.absorbedRealCDF w.1.toNNReal w.2.1 w.2.2)
      (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) := by
  refine continuousOn_insertWall_of_uniform_bound R.isOpen (physicalWall_mem_closure (W := W))
    (fun t x y => F.absorbedRealCDF t.toNNReal x y)
    (F.absorbedRealCDF_joint_continuousOn G hNull R D L hb hρ hNoise hc hk q₀.property hEnd) ?_
  intro T K hK hKI
  obtain ⟨δ,hδ,hBound⟩ := F.cumulativeStartJet_uniform_small_boundedTime G R D hNull hc hk
    L hb hρ hNoise q₀ hEnd T hK hKI zero_lt_one
  refine ⟨δ,hδ,?_⟩
  intro t ht hT x hx y hy
  have hSeg := wall_segment_subset_state (W := W) R D ⟨x,hx.1⟩
  have hBall : uIcc x wall ⊆ Metric.ball wall δ := by
    rw [← segment_eq_uIcc]
    exact (convex_ball wall δ).segment_subset hx.2 (Metric.mem_ball_self hδ)
  have hDiff (z : ℝ) (hz : z ∈ uIcc x wall) :
      HasDerivWithinAt (fun z => F.absorbedRealCDF t.toNNReal z y)
        (cumulativeStartJet F t z y) (uIcc x wall) z :=
    (F.cumulativeStartJet_hasDerivWithinAt G R D hNull hc hk L hb hρ hNoise q₀ hEnd
      ht (hSeg hz) (hKI hy)).mono hSeg
  have hNorm (z : ℝ) (hz : z ∈ uIcc x wall) : ‖cumulativeStartJet F t z y‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    rcases mem_insert_iff.mp (hSeg hz) with rfl | hzI
    · simp [cumulativeStartJet]
    · exact (hBound t ht hT z ⟨hzI,hBall hz⟩ y hy).le
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_uIcc x wall).norm_image_sub_le_of_norm_hasDerivWithin_le hDiff hNorm
      right_mem_uIcc left_mem_uIcc

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- The actual B derivative, including its zero Neumann value, is jointly
continuous on the half-closed physical starting interval. -/
theorem exists_absorbedRealCDF_joint_firstJet_insertWall :
    ∃ d : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun w : ℝ × ℝ × ℝ => d w.1 w.2.1 w.2.2)
        (Ioi (0 : ℝ) ×ˢ (insert wall I ×ˢ I)) ∧
      (∀ t > 0, ∀ x ∈ insert wall I, ∀ y ∈ I,
        HasDerivWithinAt (fun z => F.absorbedRealCDF t.toNNReal z y) (d t x y) (insert wall I) x) ∧
      ∀ t > 0, ∀ y ∈ I, d t wall y = 0 := by
  refine ⟨cumulativeStartJet F,?_,fun t ht x hx y hy =>
    F.cumulativeStartJet_hasDerivWithinAt G R D hNull hc hk L hb hρ hNoise q₀ hEnd ht hx hy,
    fun t ht y hy => by simp [cumulativeStartJet]⟩
  refine continuousOn_insertWall_of_uniform_zero R.isOpen
    (fun t x y => cumulativeStartJet F t x y) ?_ (fun t ht y hy => by simp [cumulativeStartJet]) ?_
  · let kh := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    let e (w : ℝ × ℝ × ℝ) := ((w.1,w.2.2),w.2.1)
    have he : Continuous e := (continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst
    have hMap : MapsTo e (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) ((Ioi (0 : ℝ) ×ˢ I) ×ˢ I) :=
      fun _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩
    refine ((actualLifetimeRegularDensityReal_joint_terminal_deriv G R.dual hNull hc kh).1.neg.comp
      he.continuousOn hMap).congr ?_
    intro w hw
    have hx : w.2.1 ≠ wall := fun he => D.endpoint_outside (he ▸ hw.2.1)
    change cumulativeStartJet F w.1 w.2.1 w.2.2 =
      -(actualLifetimeRegularDensityReal G R.dual hNull hc kh w.1 w.2.2 w.2.1)
    rw [cumulativeStartJet,ite_eq_right hx]
    exact (F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      (Real.toNNReal_pos.mpr hw.1) ⟨w.2.1,hw.2.1⟩ ⟨w.2.2,hw.2.2⟩).deriv
  · exact fun T K hK hKI ε hε => F.cumulativeStartJet_uniform_small_boundedTime G R D hNull hc hk
      L hb hρ hNoise q₀ hEnd T hK hKI hε

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
