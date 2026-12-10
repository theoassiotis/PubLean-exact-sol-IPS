module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDensityNeumann
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityLaw
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-! The defined compact speed average represents the actual continued
one-wall transition law also at its regular reflecting start. -/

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

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise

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

include W in
private theorem exists_interior_start_sequence :
    ∃ s : ℕ → I, Tendsto (fun n => (s n).val) atTop (𝓝 wall) := by
  let s (n : ℕ) : ℝ := wall + (W.cutoff 0-wall)/((n:ℝ)+1)
  have hs (n : ℕ) : s n ∈ I := by
    apply W.inside 0
    have hn : (1:ℝ) ≤ (n:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hn0 : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hgap := W.wall_gap 0
    cases isLower
    · have hp : 0 < (wall-W.cutoff 0)/((n:ℝ)+1) := div_pos (by exact sub_pos.mpr hgap) hn0
      have hb' := div_le_self (sub_pos.mpr hgap).le hn
      change W.cutoff 0 ≤ s n ∧ s n < wall
      dsimp [s]
      have he : (W.cutoff 0-wall)/((n:ℝ)+1) = -( (wall-W.cutoff 0)/((n:ℝ)+1)) := by ring
      rw [he]
      constructor <;> linarith
    · have hp := div_pos (sub_pos.mpr hgap) hn0
      have hb' := div_le_self (sub_pos.mpr hgap).le hn
      change wall < s n ∧ s n ≤ W.cutoff 0
      dsimp [s]
      constructor <;> linarith
  refine ⟨fun n => ⟨s n,hs n⟩, ?_⟩
  have hd : Tendsto (fun n : ℕ => (W.cutoff 0-wall)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (W.cutoff 0-wall)).comp (tendsto_add_atTop_nat 1)
  simpa only [add_zero] using hd.const_add wall

variable (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The density approaches its defined wall value uniformly on each compact
interior terminal set. -/
theorem exists_averagedDensity_regularWall_uniform_bound
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {t : ℝ≥0} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ I ∩ Metric.ball wall r, ∀ y ∈ K,
      |p t u v x y - p t u v wall y| ≤ |x-wall| := by
  have hTrace := F.eventually_averagedDensity_startDeriv_abs_lt_compact_at_regularWall
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hK hKI t zero_lt_one
  have hB : ∀ᶠ x in 𝓝[I] wall, ∀ y ∈ K,
      |deriv (fun z => p t u v z y) x| ≤ 1 := by
    rw [← map_val_scalarEndpointStartFilter_coe]
    change ∀ᶠ x : I in scalarEndpointStartFilter I (wall : EReal), ∀ y ∈ K,
      |deriv (fun z => p t u v z y) x.val| ≤ 1
    filter_upwards [hTrace] with x hx y hy
    exact (hx t ht le_rfl y hy).le
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhdsWithin_iff.mp hB
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have hSeg := wall_segment_subset_state (W := W) R D ⟨x,hx.1⟩
  have hBall : uIcc x wall ⊆ Metric.ball wall r := by
    rw [← segment_eq_uIcc]
    exact (convex_ball wall r).segment_subset hx.2 (Metric.mem_ball_self hr)
  have hDiff (z : ℝ) (hz : z ∈ uIcc x wall) : DifferentiableAt ℝ (fun w => p t u v w y) z := by
    rcases mem_insert_iff.mp (hSeg hz) with rfl | hzI
    · exact (F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v ⟨y,hKI hy⟩ huv ht).differentiableAt
    · exact (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
        ht u v ⟨z,hzI⟩ ⟨y,hKI hy⟩ huv).differentiableAt
  have hNorm (z : ℝ) (hz : z ∈ uIcc x wall) : ‖deriv (fun w => p t u v w y) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    rcases mem_insert_iff.mp (hSeg hz) with rfl | hzI
    · rw [(F.averagedDensity_start_hasDerivAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v ⟨y,hKI hy⟩ huv ht).deriv]
      norm_num
    · exact hrB ⟨hBall hz,hzI⟩ y hy
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_uIcc x wall).norm_image_sub_le_of_norm_deriv_le hDiff hNorm
      (right_mem_uIcc) (left_mem_uIcc)

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem averagedDensity_tendstoUniformlyOn_regularWall
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) (s : ℕ → I)
    (hs : Tendsto (fun n => (s n).val) atTop (𝓝 wall)) :
    TendstoUniformlyOn (fun n y => p t u v (s n).val y) (p t u v wall) atTop K := by
  obtain ⟨r,hr,hbound⟩ := F.exists_averagedDensity_regularWall_uniform_bound
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hK hKI ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs.eventually (Metric.ball_mem_nhds wall hr),
    hs.eventually (Metric.ball_mem_nhds wall hε)] with n hn hnε y hy
  rw [Real.dist_eq,abs_sub_comm]
  exact (hbound _ ⟨(s n).property,hn⟩ y hy).trans_lt hnε

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem averagedDensity_continuousOn_terminal_regularWall_compact
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (p t u v wall) K := by
  obtain ⟨s,hs⟩ := exists_interior_start_sequence (W := W)
  apply (F.averagedDensity_tendstoUniformlyOn_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd hK hKI ht s hs).continuousOn
  exact (Eventually.of_forall fun n =>
    (F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      ht u v (s n) huv.le).mono hKI).frequently

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem averagedDensity_continuousOn_terminal_regularWall {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (p t u v wall) I := by
  intro y hy
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen hy
  have hC := F.averagedDensity_continuousOn_terminal_regularWall_compact
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd isCompact_Icc hI ht
  exact ((hC y ⟨hl.le,hr.le⟩).continuousAt (Icc_mem_nhds hl hr)).continuousWithinAt

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
theorem averagedDensity_nonneg_regularWall {t : ℝ≥0} (ht : 0 < t) (y : I) :
    0 ≤ p t u v wall y.val := by
  obtain ⟨s,hs⟩ := exists_interior_start_sequence (W := W)
  have hLim := (F.averagedDensity_tendstoUniformlyOn_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd isCompact_singleton (singleton_subset_iff.mpr y.property) ht s hs).tendsto_at
    (mem_singleton y.val)
  exact ge_of_tendsto hLim (Eventually.of_forall fun n =>
    F.averagedDensity_nonneg G hNull R D L hb hρ hNoise hc hk q₀.property hEnd ht u v (s n) y huv)

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- The actual compact-interval transition law at the reflecting start is
represented by the defined speed-averaged density, with no density premise
at the wall. -/
theorem realTimeKernel_Ioc_eq_integral_averagedDensity_regularWall
    {t : ℝ≥0} (ht : 0 < t) (l r : I) (hlr : l.val ≤ r.val) :
    (κ t wall).real (Ioc l.val r.val) = ∫ y in Ioc l.val r.val, p t u v wall y := by
  let K := Icc l.val r.val
  have hKI : K ⊆ I := R.ordConnected.out l.property r.property
  obtain ⟨s,hs⟩ := exists_interior_start_sequence (W := W)
  have hUnif := F.averagedDensity_tendstoUniformlyOn_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd isCompact_Icc hKI ht s hs
  have hCont := F.averagedDensity_continuousOn_terminal_regularWall_compact
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd isCompact_Icc hKI ht
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  obtain ⟨d,hd,hbound⟩ := F.exists_averagedDensity_regularWall_uniform_bound
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd isCompact_Icc hKI ht
  have hMeas (n : ℕ) : AEStronglyMeasurable (p t u v (s n).val) (volume.restrict (Ioc l.val r.val)) := by
    exact (((F.averagedDensity_continuousOn_terminal G hNull R D L hb hρ hNoise hc hk q₀.property hEnd
      ht u v (s n) huv.le).mono (Ioc_subset_Icc_self.trans hKI)).aestronglyMeasurable measurableSet_Ioc)
  have hBd : ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (Ioc l.val r.val),
      ‖p t u v (s n).val y‖ ≤ C+1 := by
    filter_upwards [hs.eventually (Metric.ball_mem_nhds wall hd),
      hs.eventually (Metric.ball_mem_nhds wall zero_lt_one)] with n hn hn1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h := hbound _ ⟨(s n).property,hn⟩ y (Ioc_subset_Icc_self hy)
    have h' := hC y (Ioc_subset_Icc_self hy)
    have htri := abs_add_le (p t u v (s n).val y-p t u v wall y) (p t u v wall y)
    rw [sub_add_cancel] at htri
    rw [Real.norm_eq_abs] at h' ⊢
    have hn' : |(s n).val-wall| < 1 := hn1
    linarith
  have hInt := tendsto_integral_filter_of_norm_le_const
    (μ := volume.restrict (Ioc l.val r.val))
    (Eventually.of_forall hMeas) ⟨C+1,hBd⟩ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hUnif.tendsto_at (Ioc_subset_Icc_self hy))
  have hRow (x : ℝ) (hx : x ∈ insert wall I) :
      F.absorbedRealCDF t x r.val-F.absorbedRealCDF t x l.val =
        (κ t x).real (Ioc l.val r.val) := by
    change F.absorbedRealCDF t x r.val-F.absorbedRealCDF t x l.val =
      (F.realStartKernel hNull R D L hb hρ hNoise (x,t)).real (Ioc l.val r.val)
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (x,t) hx]
    exact F.absorbedRealCDF_sub_eq_law_Ioc t hx l.property r.property hlr
  have hsI : Tendsto (fun n => (s n).val) atTop (𝓝[I] wall) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun n => (s n).property⟩
  have hCDF := ((F.absorbedRealCDF_continuousWithinAt_start_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ r hEnd ht).tendsto.comp hsI).sub
    ((F.absorbedRealCDF_continuousWithinAt_start_regularWall G R D hNull hc hk L hb hρ hNoise
      q₀ l hEnd ht).tendsto.comp hsI)
  have hEq : (fun n => F.absorbedRealCDF t (s n).val r.val-F.absorbedRealCDF t (s n).val l.val) =
      (fun n => (κ t (s n).val).real (Ioc l.val r.val)) :=
    funext fun n => hRow _ (Or.inr (s n).property)
  dsimp only [Function.comp_def] at hCDF
  rw [hEq,hRow wall (mem_insert wall I)] at hCDF
  have hEqInt : (fun n => ∫ y in Ioc l.val r.val, p t u v (s n).val y) =
      (fun n => (κ t (s n).val).real (Ioc l.val r.val)) :=
    funext fun n => (F.realTimeKernel_Ioc_eq_integral_averagedDensity
      G hNull R D L hb hρ hNoise hc hk q₀.property hEnd ht u v (s n) l r huv hlr).symm
  rw [hEqInt] at hInt
  exact tendsto_nhds_unique hCDF hInt

include R D hNull L hb hρ hNoise in
theorem realTimeKernel_regularWall_interior_compl_eq_zero {t : ℝ≥0} (ht : 0 < t) :
    κ t wall Iᶜ = 0 := by
  change F.realStartKernel hNull R D L hb hρ hNoise (wall,t) Iᶜ = 0
  rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (wall,t) (mem_insert wall I)]
  have hsub : Iᶜ ⊆ (insert wall I)ᶜ ∪ {wall} := by
    intro y hy
    by_cases h : y = wall
    · exact Or.inr (mem_singleton_iff.mpr h)
    · exact Or.inl fun hz => (mem_insert_iff.mp hz).elim h hy
  exact measure_mono_null hsub (measure_union_null
    (F.law_compl_eq_zero R ⟨wall,mem_insert wall I⟩ t)
    (F.law_singleton_eq_zero R D ⟨wall,mem_insert wall I⟩ ht wall))

include G R D hNull hc hk L hb hρ hNoise q₀ huv hEnd in
/-- Equality of actual transition measures at the physical reflecting start.
The density is the same defined average already used for interior starts. -/
theorem realTimeKernel_eq_withDensity_averagedDensity_regularWall
    {t : ℝ≥0} (ht : 0 < t) :
    κ t wall = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (p t u v wall y)) := by
  let f := p t u v wall
  let μ := κ t wall
  let δ := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hμ : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
    (F.realTimeKernel_regularWall_interior_compl_eq_zero R D hNull L hb hρ hNoise ht))
  change μ = (volume.restrict I).withDensity (fun y => ENNReal.ofReal (f y))
  rw [← restrict_withDensity R.isOpen.measurableSet, ← hμ]
  change μ.restrict I = δ.restrict I
  let J (n : ℕ) := Ioc (E.lower n) (E.upper n)
  have hJI (n : ℕ) : J n ⊆ I := Ioc_subset_Icc_self.trans (E.inside n)
  have hUnion : (⋃ n, J n) = I := by
    apply Subset.antisymm (iUnion_subset hJI)
    intro y hy
    obtain ⟨n,hn⟩ := E.covers y hy
    exact mem_iUnion.mpr ⟨n,⟨hn.1,hn.2.le⟩⟩
  have hDir : Directed (· ⊆ ·) J := by
    intro i j
    exact ⟨max i j,
      Ioc_subset_Ioc (E.lower_antitone (le_max_left _ _)) (E.upper_monotone (le_max_left _ _)),
      Ioc_subset_Ioc (E.lower_antitone (le_max_right _ _)) (E.upper_monotone (le_max_right _ _))⟩
  have hrow (l r : I) (hlr : l.val ≤ r.val) : μ (Ioc l.val r.val) = δ (Ioc l.val r.val) := by
    have hInt : IntegrableOn f (Ioc l.val r.val) :=
      (((F.averagedDensity_continuousOn_terminal_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht).mono (R.ordConnected.out l.property r.property)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc l.val r.val)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact F.averagedDensity_nonneg_regularWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht ⟨y,R.ordConnected.out l.property r.property (Ioc_subset_Icc_self hy)⟩
    have hD := F.realTimeKernel_Ioc_eq_integral_averagedDensity_regularWall
      G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht l r hlr
    change μ.real _ = ∫ y in Ioc l.val r.val, f y at hD
    change μ (Ioc l.val r.val) = (volume.withDensity (fun y => ENNReal.ofReal (f y))) (Ioc l.val r.val)
    rw [withDensity_apply _ measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
      ← hD,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hJ (n : ℕ) : μ.restrict (J n) = δ.restrict (J n) := by
    apply Measure.ext_of_Ioc
    intro a b _
    rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
    have he : Ioc a b ∩ J n = Ioc (max a (E.lower n)) (min b (E.upper n)) := by
      ext y
      simp only [J,mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
      tauto
    rw [he]
    let l := max a (E.lower n)
    let r := min b (E.upper n)
    by_cases hlr : l ≤ r
    · have hSub : Icc l r ⊆ Icc (E.lower n) (E.upper n) :=
        Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
      exact hrow ⟨l,E.inside n (hSub (left_mem_Icc.mpr hlr))⟩
        ⟨r,E.inside n (hSub (right_mem_Icc.mpr hlr))⟩ hlr
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hlr),measure_empty,measure_empty]
  ext A hA
  rw [← hUnion,Measure.restrict_iUnion_apply_eq_iSup hDir hA,Measure.restrict_iUnion_apply_eq_iSup hDir hA]
  simp_rw [hJ]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
