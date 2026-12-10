module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalAbsorbingChartClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
public import LaguerreEvolution.Internal.ClosedExitClockControl

/-! Keep the real physical absorbing wall fixed and let the artificial
wall exhaust the opposite end. Actual continuously absorbed observations
converge on the original Brownian basis, including their physical atoms. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

namespace ScalarOneWallExhaustion

open Stochastic

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  (E : ScalarOneWallExhaustion I isLower wall)

theorem oppositeEndpoint_notMem_interiorImage :
    E.oppositeEndpoint ∉ Real.toEReal '' I := by
  rintro ⟨z,hz,he⟩
  exact E.coe_ne_oppositeEndpoint_of_mem (mem_insert_of_mem _ hz) he

theorem scalarERealChart_eq_physicalWall {n : ℕ} {z : EReal}
    (hI : OrdConnected I) (hWall : wall ∉ I)
    (hz : z ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I))
    (he : scalarERealChart (E.lower n) (E.upper n) z = wall) : z = (wall : EReal) := by
  have hEnd := E.physicalWall_eq_scalarAbsorbingEndpoint hI hWall
  have h := scalarERealChart_coe (E.lower_lt_upper n).le z
  rw [he] at h
  cases isLower
  · change (wall : EReal) = max (E.cutoff n : EReal) (min (wall : EReal) z) at h
    have hzw : z ≤ (wall : EReal) := hz.2.trans_eq hEnd.symm
    rw [min_eq_right hzw] at h
    have hwz := le_max_iff.mp h.le
    exact le_antisymm hzw (hwz.resolve_left (not_le_of_gt (EReal.coe_lt_coe (E.wall_gap n))))
  · change (wall : EReal) = max (wall : EReal) (min (E.cutoff n : EReal) z) at h
    have hwz : (wall : EReal) ≤ z := hEnd.le.trans hz.1
    have hzw := min_le_iff.mp ((le_max_right (wall : EReal) (min (E.cutoff n : EReal) z)).trans_eq h.symm)
    exact le_antisymm (hzw.resolve_left (not_le_of_gt (EReal.coe_lt_coe (E.wall_gap n)))) hwz

theorem scalarERealChart_oppositeEndpoint (n : ℕ) :
    scalarERealChart (E.lower n) (E.upper n) E.oppositeEndpoint = E.cutoff n := by
  apply EReal.coe_eq_coe_iff.mp
  rw [scalarERealChart_coe (E.lower_lt_upper n).le]
  have hq := coe_mem_scalarAbsorbingBounds (E.cutoff_mem n)
  have hw := E.wall_gap n
  cases isLower
  · change max (E.cutoff n : EReal) (min (wall : EReal) (scalarAbsorbingLower I)) = _
    rw [min_eq_right (hq.1.trans (EReal.coe_le_coe hw.le)),max_eq_left hq.1]
  · change max (wall : EReal) (min (E.cutoff n : EReal) (scalarAbsorbingUpper I)) = _
    rw [min_eq_left hq.2,max_eq_right (EReal.coe_le_coe hw.le)]

theorem mem_chart_of_strict_artificial {n : ℕ} {z : EReal}
    (hI : OrdConnected I) (hWall : wall ∉ I)
    (hz : z ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I))
    (hq : if isLower then z < (E.cutoff n : EReal) else (E.cutoff n : EReal) < z) :
    z ∈ Icc (E.lower n : EReal) (E.upper n : EReal) := by
  have hEnd := E.physicalWall_eq_scalarAbsorbingEndpoint hI hWall
  cases isLower
  · exact ⟨hq.le,hz.2.trans_eq hEnd.symm⟩
  · exact ⟨hEnd.le.trans hz.1,hq.le⟩

end ScalarOneWallExhaustion

namespace Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
  {isLower : Bool} {wall : ℝ} (G : ScalarOneWallExhaustion I isLower wall)

/-- Compact observation of the actual conservatively absorbed process,
capping the first contact with the physical or artificial end at time t. -/
def physicalChartObservation (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let Y := F.absorbedChartPath (G.lower n) (G.upper n)
  Y (scalarInteriorExit Y (G.lower n) (G.upper n) t ω) ω

theorem absorbedChartPath_at_exit_eq_wall_or_cutoff (n : ℕ) (t : ℝ≥0) (ω : Ω)
    (hC : Continuous (fun s => F.absorbedPath s ω))
    {τ : ℝ≥0} (hτ : τ = scalarInteriorExit (F.absorbedChartPath (G.lower n) (G.upper n))
      (G.lower n) (G.upper n) t ω) (hlt : τ < t) :
    F.absorbedChartPath (G.lower n) (G.upper n) τ ω = wall ∨
      F.absorbedChartPath (G.lower n) (G.upper n) τ ω = G.cutoff n := by
  let Y := F.absorbedChartPath (G.lower n) (G.upper n)
  have hY : Continuous (Y · ω) := (scalarERealChart_continuous (G.lower_lt_upper n).le).comp hC
  have hRange := scalarERealChart_mem_Icc (G.lower_lt_upper n).le (F.absorbedPath τ ω)
  have ht : min (Y τ ω - G.lower n) (G.upper n - Y τ ω) ≤ 0 := by
    have hExit : scalarInteriorExit Y (G.lower n) (G.upper n) t ω < t := hτ ▸ hlt
    rw [hτ]
    exact boundedClosedExitTime_touch _ t ω
      (scalarInteriorSensor_continuous Y _ _ ω hY) hExit
  have hR : Y τ ω = G.lower n ∨ Y τ ω = G.upper n := by
    rcases min_le_iff.mp ht with h | h
    · exact Or.inl (le_antisymm (sub_nonpos.mp h) hRange.1)
    · exact Or.inr (le_antisymm hRange.2 (sub_nonpos.mp h))
  cases isLower
  · exact hR.symm
  · exact hR

theorem eventually_strict_artificial_of_absorbedPath_ne_opposite (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ G.oppositeEndpoint →
      ∀ᶠ n in atTop, ∀ r ≤ t, if isLower then F.absorbedPath r ω < (G.cutoff n : EReal)
        else (G.cutoff n : EReal) < F.absorbedPath r ω := by
  filter_upwards [F.absorbedPath_continuous_ae hnull R, F.absorbedPath_mem_scalarAbsorbingBounds_ae R hnull,
    F.absorbedPath_eq_of_outside_interior_ae] with ω hC hBounds hStay hNo
  have hNe (r : ℝ≥0) (hr : r ≤ t) : F.absorbedPath r ω ≠ G.oppositeEndpoint := by
    intro he
    exact hNo ((hStay r t hr (he.symm ▸ G.oppositeEndpoint_notMem_interiorImage)).trans he)
  let K := (fun r => F.absorbedPath r ω) '' Icc (0 : ℝ≥0) t
  have hK : IsCompact K := isCompact_Icc.image hC
  have hKne : K.Nonempty := ⟨F.absorbedPath t ω,t,⟨bot_le,le_rfl⟩,rfl⟩
  cases isLower
  · have hk := hK.sInf_mem hKne
    obtain ⟨s,hs,hsEq⟩ := hk
    have hLt : G.oppositeEndpoint < sInf K := by
      rw [← hsEq]
      exact lt_of_le_of_ne (hBounds s).1 (Ne.symm (hNe s hs.2))
    have h := G.cutoff_tendsto_oppositeEndpoint.eventually (Iio_mem_nhds hLt)
    filter_upwards [h] with n hn r hr
    exact (show (G.cutoff n : EReal) < sInf K from hn).trans_le
      (sInf_le (show F.absorbedPath r ω ∈ K from ⟨r,⟨bot_le,hr⟩,rfl⟩))
  · have hk := hK.sSup_mem hKne
    obtain ⟨s,hs,hsEq⟩ := hk
    have hLt : sSup K < G.oppositeEndpoint := by
      rw [← hsEq]
      exact lt_of_le_of_ne (hBounds s).2 (hNe s hs.2)
    have h := G.cutoff_tendsto_oppositeEndpoint.eventually (Ioi_mem_nhds hLt)
    filter_upwards [h] with n hn r hr
    exact (le_sSup (show F.absorbedPath r ω ∈ K from ⟨r,⟨bot_le,hr⟩,rfl⟩)).trans_lt
      (show sSup K < (G.cutoff n : EReal) from hn)

private theorem physicalChartObservation_eq_of_strict_artificial
    (hI : OrdConnected I) (hWall : wall ∉ I) (n : ℕ) (t : ℝ≥0) (ω : Ω)
    (hC : Continuous (fun r => F.absorbedPath r ω))
    (hBounds : ∀ r, F.absorbedPath r ω ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I))
    (hStay : ∀ r s, r ≤ s → F.absorbedPath r ω ∉ Real.toEReal '' I →
      F.absorbedPath s ω = F.absorbedPath r ω)
    (hStrict : ∀ r ≤ t, if isLower then F.absorbedPath r ω < (G.cutoff n : EReal)
      else (G.cutoff n : EReal) < F.absorbedPath r ω) :
    (F.physicalChartObservation G n t ω : EReal) = F.absorbedPath t ω := by
  let Y := F.absorbedChartPath (G.lower n) (G.upper n)
  let τ := scalarInteriorExit Y (G.lower n) (G.upper n) t ω
  have hτt : τ ≤ t := boundedClosedExitTime_le _ _ _
  have hRead (r : ℝ≥0) (hr : r ≤ t) : (Y r ω : EReal) = F.absorbedPath r ω :=
    scalarERealChart_coe_eq_of_mem_Icc (G.mem_chart_of_strict_artificial hI hWall (hBounds r) (hStrict r hr))
  change (Y τ ω : EReal) = F.absorbedPath t ω
  rcases lt_or_eq_of_le hτt with hlt | he
  · rcases F.absorbedChartPath_at_exit_eq_wall_or_cutoff G n t ω hC rfl hlt with hW | hA
    · have hY : F.absorbedPath τ ω = (wall : EReal) :=
        (hRead τ hτt).symm.trans (congrArg Real.toEReal hW)
      have hNot : F.absorbedPath τ ω ∉ Real.toEReal '' I := by
        rw [hY]
        rintro ⟨z,hz,he⟩
        exact hWall ((EReal.coe_eq_coe_iff.mp he) ▸ hz)
      exact (hRead τ hτt).trans (hStay τ t hτt hNot).symm
    · have hY : F.absorbedPath τ ω = (G.cutoff n : EReal) :=
        (hRead τ hτt).symm.trans (congrArg Real.toEReal hA)
      have hs := hStrict τ hτt
      cases isLower
      · exact False.elim (hs.ne hY.symm)
      · exact False.elim (hs.ne hY)
  · exact he ▸ hRead t le_rfl

private theorem physicalChartObservation_eq_cutoff_of_opposite
    (hI : OrdConnected I) (hWall : wall ∉ I) (n : ℕ) (t : ℝ≥0) (ω : Ω)
    (hC : Continuous (fun r => F.absorbedPath r ω))
    (hBounds : ∀ r, F.absorbedPath r ω ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I))
    (hStay : ∀ r s, r ≤ s → F.absorbedPath r ω ∉ Real.toEReal '' I →
      F.absorbedPath s ω = F.absorbedPath r ω)
    (hOpp : F.absorbedPath t ω = G.oppositeEndpoint) :
    F.physicalChartObservation G n t ω = G.cutoff n := by
  let Y := F.absorbedChartPath (G.lower n) (G.upper n)
  let τ := scalarInteriorExit Y (G.lower n) (G.upper n) t ω
  have hτt : τ ≤ t := boundedClosedExitTime_le _ _ _
  change Y τ ω = G.cutoff n
  rcases lt_or_eq_of_le hτt with hlt | he
  · rcases F.absorbedChartPath_at_exit_eq_wall_or_cutoff G n t ω hC rfl hlt with hW | hA
    · have hY : F.absorbedPath τ ω = (wall : EReal) :=
        G.scalarERealChart_eq_physicalWall hI hWall (hBounds τ) hW
      have hNot : F.absorbedPath τ ω ∉ Real.toEReal '' I := by
        rw [hY]
        rintro ⟨z,hz,he⟩
        exact hWall ((EReal.coe_eq_coe_iff.mp he) ▸ hz)
      have h := hStay τ t hτt hNot
      rw [hOpp,hY] at h
      exact False.elim (G.coe_ne_oppositeEndpoint_of_mem (mem_insert _ _) h.symm)
    · exact hA
  · rw [he]
    change scalarERealChart (G.lower n) (G.upper n) (F.absorbedPath t ω) = G.cutoff n
    rw [hOpp]
    exact G.scalarERealChart_oppositeEndpoint n

/-- The physical wall fixed in the compact charts retains its absorption
atom in the actual law. The artificial compact wall approaches the true
opposite endpoint even when the latter is an infinite endpoint. -/
theorem physicalChartObservation_tendsto (R : ScalarDiffusionRegularOn a b I)
    (hWall : wall ∉ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (F.physicalChartObservation G n t ω : EReal))
      atTop (𝓝 (F.absorbedPath t ω)) := by
  filter_upwards [F.absorbedPath_continuous_ae hnull R, F.absorbedPath_mem_scalarAbsorbingBounds_ae R hnull,
    F.absorbedPath_eq_of_outside_interior_ae,
    F.eventually_strict_artificial_of_absorbedPath_ne_opposite G R hnull t]
    with ω hC hBounds hStay hStrict
  by_cases hOpp : F.absorbedPath t ω = G.oppositeEndpoint
  · rw [hOpp]
    exact G.cutoff_tendsto_oppositeEndpoint.congr fun n =>
      congrArg Real.toEReal (F.physicalChartObservation_eq_cutoff_of_opposite G R.ordConnected
        hWall n t ω hC hBounds hStay hOpp).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hStrict hOpp] with n hn
    exact (F.physicalChartObservation_eq_of_strict_artificial G R.ordConnected
      hWall n t ω hC hBounds hStay hn).symm

end Stochastic.ScalarInteriorFamily
end InterlacingDiffusions
