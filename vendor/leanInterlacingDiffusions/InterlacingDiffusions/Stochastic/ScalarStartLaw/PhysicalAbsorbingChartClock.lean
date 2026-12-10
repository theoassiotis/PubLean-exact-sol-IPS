module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalAbsorbingComparison
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedPath
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! A finite chart's actual compact exit is the first touch of its walls
by the continuous physical EReal absorbed trajectory. The chart's
original-coordinate coefficients are needed only on its open overlap. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Truncate the extended-real coordinate to a finite chart and read it
as a real coordinate. This is continuous even at either infinite end. -/
def scalarERealChart (l u : ℝ) (z : EReal) : ℝ :=
  (max (l : EReal) (min (u : EReal) z)).toReal

theorem scalarERealChart_coe {l u : ℝ} (hlu : l ≤ u) (z : EReal) :
    (scalarERealChart l u z : EReal) = max (l : EReal) (min (u : EReal) z) := by
  have hl : (l : EReal) ≤ max (l : EReal) (min (u : EReal) z) := le_max_left _ _
  have hu : max (l : EReal) (min (u : EReal) z) ≤ (u : EReal) :=
    max_le (EReal.coe_le_coe hlu) (min_le_left _ _)
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top u) hu)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot l) hl)

theorem scalarERealChart_continuous {l u : ℝ} (hlu : l ≤ u) :
    Continuous (scalarERealChart l u) := by
  unfold scalarERealChart
  apply EReal.continuousOn_toReal.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
  intro z
  have hl : (l : EReal) ≤ max (l : EReal) (min (u : EReal) z) := le_max_left _ _
  have hu : max (l : EReal) (min (u : EReal) z) ≤ (u : EReal) :=
    max_le (EReal.coe_le_coe hlu) (min_le_left _ _)
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
  exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot l) hl, ne_top_of_le_ne_top (EReal.coe_ne_top u) hu⟩

theorem scalarERealChart_mem_Icc {l u : ℝ} (hlu : l ≤ u) (z : EReal) :
    scalarERealChart l u z ∈ Icc l u := by
  constructor
  · apply EReal.coe_le_coe_iff.mp
    rw [scalarERealChart_coe hlu]
    exact le_max_left _ _
  · apply EReal.coe_le_coe_iff.mp
    rw [scalarERealChart_coe hlu]
    exact max_le (EReal.coe_le_coe hlu) (min_le_left _ _)

theorem scalarERealChart_coe_eq_of_mem_Icc {l u : ℝ} {z : EReal}
    (hz : z ∈ Icc (l : EReal) (u : EReal)) :
    (scalarERealChart l u z : EReal) = z := by
  rw [scalarERealChart_coe (EReal.coe_le_coe_iff.mp (hz.1.trans hz.2)),
    min_eq_right hz.2,max_eq_right hz.1]

theorem scalarERealChart_coe_eq_of_image_Ioo {l u : ℝ} {z : EReal}
    (hz : scalarERealChart l u z ∈ Ioo l u) :
    (scalarERealChart l u z : EReal) = z := by
  apply scalarERealChart_coe_eq_of_mem_Icc
  have hlu : l ≤ u := (hz.1.trans hz.2).le
  constructor
  · by_contra! h
    have he : (scalarERealChart l u z : EReal) = (l : EReal) := by
      rw [scalarERealChart_coe hlu,min_eq_right (h.le.trans (EReal.coe_le_coe hlu)),max_eq_left h.le]
    exact ((EReal.coe_lt_coe hz.1).ne' he)
  · by_contra! h
    have he : (scalarERealChart l u z : EReal) = (u : EReal) := by
      rw [scalarERealChart_coe hlu,min_eq_left h.le,max_eq_right (EReal.coe_le_coe hlu)]
    exact ((EReal.coe_lt_coe hz.2).ne he)

namespace ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The actual global absorbed path read in a finite chart. -/
def absorbedChartPath (l u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  scalarERealChart l u (F.absorbedPath t ω)

theorem matches_absorbedChartPath_through_first_exit
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a' b' : ℝ → ℝ} {l u : ℝ} (hl : l < x) (hu : x < u) (hI : Ioo l u ⊆ I)
    (ha : EqOn a' a (Icc l u ∩ I)) (hb : EqOn b' b (Icc l u ∩ I))
    {T : ℝ≥0} (hT : 0 < T) {τ : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a' z)) b' τ)
    (hClock : τ =ᵐ[P] scalarInteriorExit S.path l u T)
    (hStart : S.path 0 =ᵐ[P] fun _ => x) :
    let Y := F.absorbedChartPath l u
    ∀ᵐ ω ∂P, τ ω = scalarInteriorExit Y l u T ω ∧
      ∀ t ≤ τ ω, S.path t ω = Y t ω := by
  let Y := F.absorbedChartPath l u
  let κ := scalarInteriorExit Y l u T
  have hlu := hl.trans hu
  have hComp := F.matches_compact_prefix_while_in_chart R hl hu ha hb hT S hClock hStart
  filter_upwards [hComp,hClock,S.continuous_path,F.absorbedPath_continuous_ae hnull R,
    F.finite_lifetime_endpoint_boundary hnull R] with ω hMatch hτ hS hC hBoundary
  have hYC : Continuous (Y · ω) := (scalarERealChart_continuous hlu.le).comp hC
  have hBefore (t : ℝ≥0) (ht : t < κ ω) : Y t ω ∈ Ioo l u := by
    have he := boundedClosedExitTime_before (scalarInteriorSensor Y l u) T ω t ht
    exact ⟨sub_pos.mp (lt_min_iff.mp he).1,sub_pos.mp (lt_min_iff.mp he).2⟩
  have hPath (t : ℝ≥0) (ht : t < κ ω) :
      (t : WithTop ℝ≥0) < F.lifetime ω ∧ F.path t ω = Y t ω := by
    have hYt := hBefore t ht
    have hEq : (Y t ω : EReal) = F.absorbedPath t ω :=
      scalarERealChart_coe_eq_of_image_Ioo hYt
    by_cases hLife : (t : WithTop ℝ≥0) < F.lifetime ω
    · rw [ScalarInteriorFamily.absorbedPath,ite_eq_left hLife,EReal.coe_eq_coe_iff] at hEq
      exact ⟨hLife,hEq.symm⟩
    · rw [ScalarInteriorFamily.absorbedPath,ite_eq_right hLife] at hEq
      have h := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt hLife)
      obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp h
      exact False.elim ((hBoundary L hL.symm).2 ⟨Y t ω,hI hYt,hEq⟩)
  have hSame (t : ℝ≥0) (ht : t < κ ω) : S.path t ω = Y t ω := by
    have hCap : κ ω ≤ T := boundedClosedExitTime_le _ _ _
    have h := hMatch t (ht.le.trans hCap) (hPath t ht).1 (fun s hs => by
      rw [(hPath s (hs.trans_lt ht)).2]
      exact hBefore s (hs.trans_lt ht))
    exact h.2.trans (hPath t ht).2
  have hInit : Y 0 ω = x := by
    have hLife : ((0 : ℝ≥0) : WithTop ℝ≥0) < F.lifetime ω := by
      simpa only [WithTop.coe_zero] using F.lifetime_pos ω
    have hEq : F.absorbedPath 0 ω = (x : EReal) := by
      rw [ScalarInteriorFamily.absorbedPath,ite_eq_left hLife,F.path_initial]
    apply EReal.coe_eq_coe_iff.mp
    change (scalarERealChart l u (F.absorbedPath 0 ω) : EReal) = (x : EReal)
    rw [hEq]
    exact scalarERealChart_coe_eq_of_mem_Icc ⟨EReal.coe_le_coe hl.le,EReal.coe_le_coe hu.le⟩
  have hPos : 0 < κ ω := by
    apply boundedClosedExitTime_pos_of_positive_initial _ _ ω
      (scalarInteriorSensor_continuous Y l u ω hYC) _ hT
    change 0 < min (Y 0 ω - l) (u - Y 0 ω)
    rw [hInit]
    exact lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hClosed : IsClosed {t | S.path t ω = Y t ω} := isClosed_eq hS hYC
  have hFull (t : ℝ≥0) (ht : t ≤ κ ω) : S.path t ω = Y t ω := by
    have hIco : Ico (0 : ℝ≥0) (κ ω) ⊆ {s | S.path s ω = Y s ω} :=
      fun s hs => hSame s hs.2
    apply hClosed.closure_subset_iff.mpr hIco
    rw [closure_Ico hPos.ne]
    exact ⟨bot_le,ht⟩
  have hEq : τ ω = κ ω := by
    rw [hτ]
    apply scalar_closedExit_eq_of_shared_prefix _ _ T ω
      (scalarInteriorSensor_continuous S.path l u ω hS)
      (scalarInteriorSensor_continuous Y l u ω hYC)
    intro t ht
    change min (S.path t ω-l) (u-S.path t ω) = min (Y t ω-l) (u-Y t ω)
    rw [hFull t (ht.trans (min_le_right _ _))]
  exact ⟨hEq, fun t ht => hFull t (ht.trans_eq hEq)⟩

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
