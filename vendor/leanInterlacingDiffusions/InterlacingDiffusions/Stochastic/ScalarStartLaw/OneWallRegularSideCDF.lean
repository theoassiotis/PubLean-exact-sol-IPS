module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularCDFNeumann
import Mathlib.Tactic

/-! For a real threshold inside the interval, the continued full CDF
is a side integral over a compact interval adjoining the regular wall,
or its complement. This gives continuity of the full CDF at the
reflecting start whenever the continued density is jointly continuous
through the wall on that compact rectangle. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (X : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)

/-- The compact-side integration domain for the actual regular-wall CDF.
The upper reflecting case uses the strict upper tail. -/
def regularWallCDFSide (isLower : Bool) (wall y : ℝ) : Set ℝ :=
  if isLower then Icc wall y else Ioc y wall

theorem measurableSet_regularWallCDFSide (isLower : Bool) (wall y : ℝ) :
    MeasurableSet (regularWallCDFSide isLower wall y) := by
  cases isLower
  · exact measurableSet_Ioc
  · exact measurableSet_Icc

theorem regularWallCDFSide_subset_uIcc (isLower : Bool) (wall y : ℝ) :
    regularWallCDFSide isLower wall y ⊆ uIcc wall y := by
  intro z hz
  cases isLower
  · exact mem_uIcc.mpr (Or.inr (Ioc_subset_Icc_self hz))
  · exact mem_uIcc.mpr (Or.inl hz)

include R D in
/-- A reflecting lower end uses the actual killed row over [wall,y].
A reflecting upper end subtracts its actual row over (y,wall]; the
opposite physical absorption is included in the full CDF automatically. -/
theorem absorbedRealCDF_eq_regularWall_side_law
    (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) (y : I) :
    X.absorbedRealCDF t x.val y.val =
      if isLower then (X.law x t).real (regularWallCDFSide isLower wall y.val)
      else 1-(X.law x t).real (regularWallCDFSide isLower wall y.val) := by
  let F := X.actual x
  let μ := F.absorbedLaw t
  have hm : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hBelow : scalarAbsorbingLower I < (y.val : EReal) := scalarAbsorbingLower_lt_coe R.isOpen y.property
  have hAbove : (y.val : EReal) < scalarAbsorbingUpper I := coe_lt_scalarAbsorbingUpper R.isOpen y.property
  rw [X.absorbedRealCDF_apply x.property]
  change μ.real (Iic (y.val : EReal)) = _
  cases isLower
  · have hEvt : (F.absorbedPath t) ⁻¹' Ioi (y.val : EReal) =ᵐ[P]
        {ω | F.path t ω ∈ Ioc y.val wall ∧ (t : WithTop ℝ≥0) < F.lifetime ω} := by
      filter_upwards [F.path_mem_before_lifetime] with ω hState
      apply propext
      change (y.val : EReal) < F.absorbedPath t ω ↔
        F.path t ω ∈ Ioc y.val wall ∧ (t : WithTop ℝ≥0) < F.lifetime ω
      by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
      · rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht,EReal.coe_lt_coe_iff,and_iff_left ht]
        have hle : F.path t ω ≤ wall := by
          rcases mem_insert_iff.mp (hState t ht) with h | h
          · exact h.le
          · exact (W.strict_side_of_mem R.ordConnected D.endpoint_outside h).le
        exact ⟨fun h => ⟨h,hle⟩,fun h => h.1⟩
      · rw [ScalarOneWallFamily.absorbedPath,ite_eq_right ht]
        exact ⟨fun h => ((not_lt_of_ge hBelow.le) h).elim,fun h => (ht h.2).elim⟩
    have hTail : μ.real (Ioi (y.val : EReal)) = (X.law x t).real (Ioc y.val wall) := by
      rw [measureReal_def,measureReal_def]
      congr 1
      change Measure.map (F.absorbedPath t) P (Ioi (y.val : EReal)) =
        X.law x t (Ioc y.val wall)
      rw [Measure.map_apply hm measurableSet_Ioi,measure_congr hEvt,X.law_apply x t measurableSet_Ioc]
    change μ.real (Iic (y.val : EReal)) = 1-(X.law x t).real (Ioc y.val wall)
    rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ,hTail]
  · have hEvt : (F.absorbedPath t) ⁻¹' Iic (y.val : EReal) =ᵐ[P]
        {ω | F.path t ω ∈ Icc wall y.val ∧ (t : WithTop ℝ≥0) < F.lifetime ω} := by
      filter_upwards [F.path_mem_before_lifetime] with ω hState
      apply propext
      change F.absorbedPath t ω ≤ (y.val : EReal) ↔
        F.path t ω ∈ Icc wall y.val ∧ (t : WithTop ℝ≥0) < F.lifetime ω
      by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
      · rw [ScalarOneWallFamily.absorbedPath,ite_eq_left ht,EReal.coe_le_coe_iff,and_iff_left ht]
        have hle : wall ≤ F.path t ω := by
          rcases mem_insert_iff.mp (hState t ht) with h | h
          · exact h.ge
          · exact (W.strict_side_of_mem R.ordConnected D.endpoint_outside h).le
        exact ⟨fun h => ⟨hle,h⟩,fun h => h.2⟩
      · rw [ScalarOneWallFamily.absorbedPath,ite_eq_right ht]
        exact ⟨fun h => ((not_le_of_gt hAbove) h).elim,fun h => (ht h.2).elim⟩
    change μ.real (Iic (y.val : EReal)) = (X.law x t).real (Icc wall y.val)
    rw [measureReal_def,measureReal_def]
    congr 1
    change Measure.map (F.absorbedPath t) P (Iic (y.val : EReal)) =
      X.law x t (Icc wall y.val)
    rw [Measure.map_apply hm measurableSet_Iic,measure_congr hEvt,X.law_apply x t measurableSet_Icc]

include R D in
/-- Joint continuity of the actual continued density through a regular
wall implies continuity of the inclusive full CDF at the wall start.
Only its compact side interval is integrated, even if the opposite end
is infinite or carries a physical absorbing atom. -/
theorem absorbedRealCDF_continuousWithinAt_start_of_continued_density
    (t : ℝ≥0) (y : I) (p : ℝ → ℝ → ℝ)
    (hDen : ∀ x : ↑(insert wall I : Set ℝ),
      X.law x t = volume.withDensity (fun z => ENNReal.ofReal (p x.val z)))
    (hP : ContinuousOn (uncurry p) ((insert wall I) ×ˢ uIcc wall y.val))
    (hn : ∀ x ∈ insert wall I, ∀ z ∈ uIcc wall y.val, 0 ≤ p x z) :
    ContinuousWithinAt (fun x => X.absorbedRealCDF t x y.val) I wall := by
  let S := regularWallCDFSide isLower wall y.val
  let K := uIcc wall y.val
  let J := Icc (W.lower 0) (W.upper 0)
  have hS : MeasurableSet S := measurableSet_regularWallCDFSide isLower wall y.val
  have hSK : S ⊆ K := regularWallCDFSide_subset_uIcc isLower wall y.val
  have hJ : J ⊆ insert wall I := W.chart_subset_state 0
  have hJm : ∀ᶠ x in 𝓝[I] wall, x ∈ J := by
    have hSide (x : ℝ) (hx : x ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
    have hGap := W.wall_gap 0
    cases isLower
    · filter_upwards [self_mem_nhdsWithin (s := I) (a := wall),
        (lt_mem_nhds hGap).filter_mono nhdsWithin_le_nhds] with x hx hc
      exact ⟨hc.le,(hSide x hx).le⟩
    · filter_upwards [self_mem_nhdsWithin (s := I) (a := wall),
        (gt_mem_nhds hGap).filter_mono nhdsWithin_le_nhds] with x hx hc
      exact ⟨(hSide x hx).le,hc.le⟩
  let μ := volume.restrict S
  have hFin : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume S from Measure.restrict_apply_univ S]
    exact (measure_mono hSK).trans_lt isCompact_uIcc.measure_lt_top⟩
  have hCont (x : ℝ) (hx : x ∈ insert wall I) : ContinuousOn (p x) K :=
    hP.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hx,hz⟩)
  have hInt (x : ℝ) (hx : x ∈ insert wall I) : Integrable (p x) μ :=
    ((hCont x hx).integrableOn_compact isCompact_uIcc).mono_set hSK
  have hFull (x : ℝ) (hx : x ∈ insert wall I) :
      (X.law ⟨x,hx⟩ t).real S = ∫ z in S, p x z := by
    have hPos : 0 ≤ᵐ[μ] p x := by
      filter_upwards [ae_restrict_mem hS] with z hz using hn x hx z (hSK hz)
    rw [measureReal_def,hDen,withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal (hInt x hx) hPos,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)]
  have hPK : ContinuousOn (uncurry p) (J ×ˢ K) := hP.mono (fun _ hz => ⟨hJ hz.1,hz.2⟩)
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hPK
  have hIntegral : ContinuousWithinAt (fun x => ∫ z in S, p x z) I wall := by
    apply continuousWithinAt_of_dominated (μ := μ) (bound := fun _ => A)
    · filter_upwards [hJm] with x hx using (hInt x (hJ hx)).aestronglyMeasurable
    · filter_upwards [hJm] with x hx
      filter_upwards [ae_restrict_mem hS] with z hz using hA (x,z) ⟨hx,hSK hz⟩
    · let := hFin
      exact integrable_const A
    · filter_upwards [ae_restrict_mem hS] with z hz
      have hZ : ContinuousOn (fun x => p x z) (insert wall I) :=
        hP.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hSK hz⟩)
      exact (hZ wall (mem_insert wall I)).mono (subset_insert wall I)
  have hEq (x : ℝ) (hx : x ∈ insert wall I) :
      X.absorbedRealCDF t x y.val =
        if isLower then (∫ z in S, p x z) else 1-(∫ z in S, p x z) := by
    rw [X.absorbedRealCDF_eq_regularWall_side_law R D ⟨x,hx⟩ t y,hFull x hx]
  have hJ' : ContinuousWithinAt (fun x =>
      if isLower then (∫ z in S, p x z) else 1-(∫ z in S, p x z)) I wall := by
    cases isLower
    · exact continuous_const.continuousWithinAt.sub hIntegral
    · exact hIntegral
  exact hJ'.congr (fun x hx => hEq x (mem_insert_of_mem wall hx)) (hEq wall (mem_insert wall I))

variable {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include G R D hNull hc hk L hb hρ hNoise in
/-- The actual continued primal CDF has zero physical starting-point
Neumann derivative from the continued compact-side density data. -/
theorem absorbedRealCDF_start_hasDerivWithinAt_zero_of_continued_density
    (q₀ y : I)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
        else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤ else scalarFellerLowerN a b I c k q₀.val = ⊤))
    {t : ℝ≥0} (ht : 0 < t) (p : ℝ → ℝ → ℝ)
    (hDen : ∀ x : ↑(insert wall I : Set ℝ),
      X.law x t = volume.withDensity (fun z => ENNReal.ofReal (p x.val z)))
    (hP : ContinuousOn (uncurry p) ((insert wall I) ×ˢ uIcc wall y.val))
    (hn : ∀ x ∈ insert wall I, ∀ z ∈ uIcc wall y.val, 0 ≤ p x z) :
    HasDerivWithinAt (fun x => X.absorbedRealCDF t x y.val) 0 (insert wall I) wall :=
  X.absorbedRealCDF_start_hasDerivWithinAt_zero_regularWall G R D hNull hc hk L hb hρ hNoise
    q₀ y hEnd ht
    (X.absorbedRealCDF_continuousWithinAt_start_of_continued_density R D t y p hDen hP hn)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
