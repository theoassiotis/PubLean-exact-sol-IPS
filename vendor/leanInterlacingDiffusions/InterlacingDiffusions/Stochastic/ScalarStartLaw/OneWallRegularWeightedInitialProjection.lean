module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockPositivity

/-! Weighted initial-fibre integration for the actual one-wall unequal
determinant, with the physical wall in the starting carrier. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include q₀ huv hEnd in
/-- The actual one-wall lower rows satisfy the finite-interval FTC.
The closed intervals may meet the reflecting wall at an endpoint. -/
theorem actualOneWallProjectionLocalData {nx ny : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (xp : Fin nx → ℝ) (yp l r : Fin ny → ℝ)
    (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (horder : ∀ i, l i ≤ r i)
    (hClosed : ∀ i, Icc (l i) (r i) ⊆ insert wall I)
    (hOpen : ∀ i, Ioo (l i) (r i) ⊆ I) :
    DiffusionProjectionLocalData (p t u v) (F.absorbedRealCDF t) (phat t) mhat xp yp l r where
  ordered := horder
  speed_ne_zero _ z _ := (scalarScaleDensity_pos a b c hk z).ne'
  p_cont i j := by
    have h := F.averagedDensity_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd
    let g (z : ℝ) : ℝ × ℝ × ℝ := (t,z,xp j)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using
      h.comp hg.continuousOn (fun _ hz => ⟨NNReal.coe_pos.mpr ht,hClosed i hz,hxp j⟩)
  p_diff i j z hz := (F.averagedDensity_start_deriv G hNull R D L hb hρ hNoise hc hk q₀.property
    hEnd ht u v ⟨z,hOpen i hz⟩ ⟨xp j,hxp j⟩ huv).differentiableAt
  p_deriv_integrable i j := by
    have h := F.averagedDensity_start_deriv_joint_continuousOn_insertWall G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd
    let g (z : ℝ) : ℝ × ℝ × ℝ := (t,z,xp j)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hC := h.comp (s := Icc (l i) (r i)) hg.continuousOn
      (fun _ hz => ⟨NNReal.coe_pos.mpr ht,hClosed i hz,hxp j⟩)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using hC.integrableOn_compact isCompact_Icc
  F_cont i j := by
    have h := F.absorbedRealCDF_joint_continuousOn_insertWall G R D hNull hc hk L hb hρ hNoise q₀ hEnd
    let g (z : ℝ) : ℝ × ℝ × ℝ := (t,z,yp j)
    have hg : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [g,Function.comp_def,Real.toNNReal_coe] using
      h.comp hg.continuousOn (fun _ hz => ⟨NNReal.coe_pos.mpr ht,hClosed i hz,hyp j⟩)
  F_deriv i j z hz := F.absorbedRealCDF_start_deriv G hNull R D L hb hρ hNoise hc hk
    q₀.property hEnd ht ⟨z,hOpen i hz⟩ ⟨yp j,hyp j⟩
  reverse_integrable _ j :=
    (((actualLifetimeRegularDensity_properties G R.dual hNull hc hkhat ht).1 ⟨yp j,hyp j⟩).1).integrableOn
  speed_symm i j z hz := by
    by_cases h : z = wall
    · subst z
      simp [actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight,
        halfTimeRieszDensity, actualLifetimeRieszRow, D.endpoint_outside]
    · have hzI := (mem_insert_iff.mp (hClosed i hz)).resolve_left h
      simpa only [mul_comm] using
        actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z,hzI⟩ ⟨yp j,hyp j⟩

private theorem oneWall_initialIntervals {J : Set ℝ} {lowerWall : Bool} {w : ℝ}
    (V : ScalarOneWallExhaustion J lowerWall w) (hJ : OrdConnected J) (hw : w ∉ J)
    {l r : ℝ} (hl : l ∈ insert w J) (hr : r ∈ insert w J) :
    Icc l r ⊆ insert w J ∧ Ioo l r ⊆ J := by
  have hEventually (z : ℝ) (hz : z ∈ insert w J) :
      ∀ᶠ m in atTop, z ∈ Icc (V.lower m) (V.upper m) := by
    rcases mem_insert_iff.mp hz with rfl | h
    · apply Eventually.of_forall
      intro m
      have hGap := (V.lower_lt_upper m).le
      cases lowerWall
      · exact ⟨hGap,le_rfl⟩
      · exact ⟨le_rfl,hGap⟩
    · exact (V.cutoff_mem_Ioo_of_mem hJ hw h).mono (fun _ hz => Ioo_subset_Icc_self hz)
  obtain ⟨m,hlm,hrm⟩ := ((hEventually l hl).and (hEventually r hr)).exists
  exact ⟨(Icc_subset_Icc hlm.1 hrm.2).trans (V.chart_subset_state m),
    (Ioo_subset_Ioo hlm.1 hrm.2).trans (V.chart_interior_subset m)⟩

include q₀ huv hEnd in
/-- Equation (25) as a signed density identity for the actual one-wall
unequal block, including starts at the physical wall. -/
theorem integral_actualOneWall_weighted_unequalDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) :
    let d := fun y : Fin n → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (fibre x) volume ∧
      (∫ y in fibre x, d y) = (∏ j, mhat (yp j)) * determinantKernel (p t u v) x xp := by
  have hIntervals (i : Fin n) :=
    oneWall_initialIntervals W R.ordConnected D.endpoint_outside (hx i.castSucc) (hx i.succ)
  let h := F.actualOneWallProjectionLocalData G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht xp yp (lower x) (upper x) hxp hyp
    (fun i => hOrder i.castSucc_lt_succ.le) (fun i => (hIntervals i).1) (fun i => (hIntervals i).2)
  refine ⟨?_, BlockFormula.integral_weighted_unequalDensity (p t u v) (F.absorbedRealCDF t)
    (phat t) mhat x xp yp h⟩
  simpa only [fibre, BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    integrableOn_weighted_diffusionBlockDensity_rectangle
      (fun i j => if i.val ≤ j.val then 1 else 0) (p t u v) (F.absorbedRealCDF t)
      (phat t) mhat x xp yp (lower x) (upper x) h.integrable_lowerRows

include W R D in
/-- Lebesgue-almost every point of a one-wall fibre is strictly ordered and
has all dual coordinates in the physical interior. -/
theorem ae_strictInterior_oneWall_fibre {n : ℕ} (x : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hOrder : Monotone x) :
    ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (fibre x)), y ∈ interiorStrictChamber I n := by
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm]
  filter_upwards [ae_restrict_mem (measurableSet_strictFibre x)] with y hy
  exact ⟨strictMono_of_mem_strictFibre hOrder hy,fun i =>
    (oneWall_initialIntervals W R.ordConnected D.endpoint_outside (hx i.castSucc) (hx i.succ)).2
      (hy i)⟩

include q₀ huv hEnd in
/-- Normalized positive-time density identity, preserving the genuine
positive finite speed-weighted normalizers at both upper configurations. -/
theorem integral_actualOneWall_normalized_unequalDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (lambda : ℝ) (hhat : (Fin n → ℝ) → ℝ)
    (x xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (hx : ∀ i, x i ∈ insert wall I) (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x) (hPos : ∀ y ∈ interiorStrictChamber I n, 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre x) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin n → ℝ => (∏ i, mhat (y i)) * hhat y) (fibre xp) volume ∧
      0 < diffusionProjectionNormalizer mhat hhat xp) :
    let rate := Real.exp (-lambda * (t : ℝ))
    let H := diffusionProjectionNormalizer mhat hhat
    let q := fun y => BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    let d := fun y => (((∏ i, mhat (y i)) * hhat y) / H x) *
      ((rate * hhat yp / hhat y) * q y)
    IntegrableOn d (fibre x) volume ∧ (∫ y in fibre x, d y) =
      ((rate * H xp / H x) * determinantKernel (p t u v) x xp) *
        (((∏ j, mhat (yp j)) * hhat yp) / H xp) := by
  have hIntervals (i : Fin n) :=
    oneWall_initialIntervals W R.ordConnected D.endpoint_outside (hx i.castSucc) (hx i.succ)
  let h := F.actualOneWallProjectionLocalData G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht xp yp (lower x) (upper x) hxp hyp
    (fun i => hOrder i.castSucc_lt_succ.le) (fun i => (hIntervals i).1) (fun i => (hIntervals i).2)
  have hh := (ae_strictInterior_oneWall_fibre (W := W) R D x hx hOrder).mono (fun y hy => (hPos y hy).ne')
  exact BlockFormula.integral_normalized_weighted_unequalDensity (p t u v) (F.absorbedRealCDF t)
    (phat t) mhat hhat (Real.exp (-lambda * (t : ℝ))) x xp yp h hh hHx hHxp

include q₀ huv hEnd in
/-- Fixed-time joint continuity in the actual initial Y and both terminal
levels, wherever all variable coordinates are physical interior points. -/
theorem actualOneWallWeightedBlockDensity_continuousOn_initialY_terminal {nx ny : ℕ}
    (s : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ≥0} (ht : 0 < t) (x : Fin nx → ℝ)
    (hx : ∀ i, x i ∈ insert wall I)
    (S : Set ((Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ))))
    (hCoord : ∀ z ∈ S, (∀ i, z.1 i ∈ I) ∧ (∀ i, z.2.1 i ∈ I) ∧ ∀ j, z.2.2 j ∈ I) :
    ContinuousOn (fun z => (∏ i, mhat (z.1 i)) *
      diffusionBlockDensity s (p t u v) (F.absorbedRealCDF t) (phat t) mhat x z.2.1 z.1 z.2.2) S := by
  let M (z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ))) :=
    diffusionBlockMatrix s (p t u v) (F.absorbedRealCDF t) (phat t) mhat x z.2.1 z.1 z.2.2
  let Y := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.1
  let Xp := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.2.1
  let Yp := fun z : (Fin ny → ℝ) × ((Fin nx → ℝ) × (Fin ny → ℝ)) => z.2.2
  have hY (i : Fin ny) : Continuous (fun z => Y z i) := (continuous_apply i).comp continuous_fst
  have hXp (i : Fin nx) : Continuous (fun z => Xp z i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hYp (i : Fin ny) : Continuous (fun z => Yp z i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hMs (i : Fin ny) : ContinuousOn (fun z => mhat (Y z i)) S :=
    (R.scaleDensity_continuousOn hc k).comp (hY i).continuousOn (fun z hz => (hCoord z hz).1 i)
  have hMp (i : Fin ny) : ContinuousOn (fun z => mhat (Yp z i)) S :=
    (R.scaleDensity_continuousOn hc k).comp (hYp i).continuousOn (fun z hz => (hCoord z hz).2.2 i)
  have hMatrix : ContinuousOn M S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    refine (continuousOn_iff_continuous_domRestrict (f := fun z => M z i j)).mp ?_
    rcases i with i | i <;> rcases j with j | j
    · change ContinuousOn (fun z => p t u v (x i) (Xp z j)) S
      exact (F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht (hx i)).comp
        (hXp j).continuousOn (fun z hz => (hCoord z hz).2.1 j)
    · change ContinuousOn (fun z => mhat (Yp z j) * (F.absorbedRealCDF t (x i) (Yp z j) - s i j)) S
      have hB : ContinuousOn (F.absorbedRealCDF t (x i)) I := fun z hz =>
        (F.absorbedRealCDF_terminal_deriv_insertWall G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd ht (hx i) ⟨z,hz⟩).continuousAt.continuousWithinAt
      exact (hMp j).mul ((hB.comp (hYp j).continuousOn
        (fun z hz => (hCoord z hz).2.2 j)).sub continuousOn_const)
    · change ContinuousOn (fun z => -(mhat (Y z i))⁻¹ *
        deriv (fun s => p t u v s (Xp z j)) (Y z i)) S
      exact ((hMs i).inv₀ (fun z _ => (scalarScaleDensity_pos a b c hk (Y z i)).ne')).neg.mul
        ((F.averagedDensity_start_deriv_continuousOn_pair G hNull R D L hb hρ hNoise hc hk
          q₀.property hEnd ht u v huv).comp
          ((hY i).prodMk (hXp j)).continuousOn (fun z hz => ⟨(hCoord z hz).1 i,(hCoord z hz).2.1 j⟩))
    · change ContinuousOn (fun z => phat t (Y z i) (Yp z j)) S
      exact (actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc hkhat ht).comp
        ((hY i).prodMk (hYp j)).continuousOn (fun z hz => ⟨(hCoord z hz).1 i,(hCoord z hz).2.2 j⟩)
  exact (continuousOn_finsetProd _ fun i _ => hMs i).mul
    (continuous_id.matrix_det.comp_continuousOn hMatrix)

include q₀ huv hEnd in
/-- The initial weighted unequal kernel has the ordinary upper determinant
times the terminal link density as its terminal marginal on the strict
physical interlacing chamber. -/
private theorem map_snd_actualOneWall_weightedUnequalDensity_of_strictTerminal {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ insert wall I) (hOrder : Monotone x) :
    let T : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z |
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n ∈ interiorStrictChamber I (2*n+1)}
    let ν : Measure ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := volume.restrict T
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t u v) x z.1)) := by
  intro T ν μ q
  let S := (strictFibre x) ×ˢ T
  have hY := measurableSet_strictFibre x
  have hRestrict : (volume : Measure (Fin n → ℝ)).restrict (fibre x) =
      volume.restrict (strictFibre x) :=
    Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm
  have hμ : μ = volume.restrict (strictFibre x) := hRestrict
  have hRank : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → ℝ) =>
      Sum.elim z.1 z.2 ∘ unequalFlowRankEquiv n) := by
    apply continuous_pi
    intro i
    cases h : unequalFlowRankEquiv n i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ((Fin (n+1) → ℝ) × (Fin n → ℝ)) → _))
  have hW : MeasurableSet T := (isOpen_interiorStrictChamber R.isOpen (2*n+1)).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hInside (y : Fin n → ℝ) (hy : y ∈ strictFibre x) (i : Fin n) : y i ∈ I :=
    (oneWall_initialIntervals W R.ordConnected D.endpoint_outside (hx i.castSucc) (hx i.succ)).2 (hy i)
  have hTerm (z : (Fin (n+1) → ℝ) × (Fin n → ℝ)) (hz : z ∈ T) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inl i)),
      fun i => by simpa using h ((unequalFlowRankEquiv n).symm (.inr i))⟩
  have hCont : ContinuousOn q S := by
    simpa only [q,BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
      F.actualOneWallWeightedBlockDensity_continuousOn_initialY_terminal G R D hNull hc hk
        L hb hρ hNoise q₀ u v huv hEnd (fun i j => if i.val ≤ j.val then 1 else 0) ht x hx S
        (fun yz hyz => ⟨hInside _ hyz.1,hTerm _ hyz.2⟩)
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z) (hz : z ∈ T) :
      ∀ᵐ y ∂volume.restrict (strictFibre x), 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have hWeak : unequalInterlaces x y := fun i => ⟨(hy i).1.le,(hy i).2.le⟩
    have h := F.actualOneWallBlockDensity_nonneg_weak G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (unequalFlowRankEquiv n) ht x z.1 y z.2 hx
      (hTerm z hz).1 (hInside y hy) (hTerm z hz).2 (monotone_unequalFlowRankEquiv hWeak) hz.1
    have hBlock : 0 ≤ BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2 := by
      simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,unequalFlowRankEquiv_symm_val,
        unequalFlowRankShift_upperRight] using h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le)) hBlock
  change Measure.map Prod.snd ((μ.prod (volume.restrict T)).withDensity _) = _
  rw [hμ, Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S T (fun _ => strictFibre x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  change Integrable (fun y => q (y,z)) (volume.restrict (strictFibre x)) ∧
    (∫ y, q (y,z) ∂volume.restrict (strictFibre x)) = _
  rw [← hRestrict]
  exact F.integral_actualOneWall_weighted_unequalDensity G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht x z.1 z.2 hx (hTerm z hz).1 (hTerm z hz).2 hOrder

include q₀ huv hEnd in
/-- Positive-measure form of (25) with precisely the literal terminal
reference measure on the weak live carrier. -/
theorem map_snd_actualOneWall_weightedUnequalDensity_terminalInterlacing {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ insert wall I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z | unequalInterlaces z.1 z.2} I
    let μ : Measure (Fin n → ℝ) := volume.restrict (fibre x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.unequalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t u v) x z.1)) := by
  have hW := volume_restrict_strictRanked_eq_terminalInterlacing (unequalFlowRankEquiv n) I
    {z | unequalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalUnequal
    (fun _ hz => monotone_unequalInterlaces_Y hz)
  simpa only [hW] using F.map_snd_actualOneWall_weightedUnequalDensity_of_strictTerminal G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hEnd ht x hx hOrder

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
