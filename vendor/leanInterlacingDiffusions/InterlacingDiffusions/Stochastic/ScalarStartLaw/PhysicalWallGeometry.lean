module

public import InterlacingDiffusions.Stochastic.OneWallEndpointTrace

/-! The real reflecting wall of a one-sided exhaustion is exactly the
corresponding physical EReal endpoint. On the actual open-interval process,
a physical endpoint state persists after absorption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

namespace ScalarOneWallExhaustion

open Stochastic

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  (E : ScalarOneWallExhaustion I isLower wall)
include E

theorem chart_interior_subset (n : ℕ) : Ioo (E.lower n) (E.upper n) ⊆ I := by
  intro z hz
  apply E.chart_subset n
  refine ⟨Ioo_subset_Icc_self hz,?_⟩
  cases isLower
  · exact fun h => hz.2.ne (mem_singleton_iff.mp h)
  · exact fun h => hz.1.ne' (mem_singleton_iff.mp h)

theorem strict_side_of_mem (hI : OrdConnected I) (hWall : wall ∉ I) {z : ℝ} (hz : z ∈ I) :
    if isLower then wall < z else z < wall := by
  have hC := E.cutoff_mem 0
  have hGap := E.wall_gap 0
  cases isLower
  · change z < wall
    by_contra! h
    exact hWall (hI.out hC hz ⟨hGap.le,h⟩)
  · change wall < z
    by_contra! h
    exact hWall (hI.out hz hC ⟨h,hGap.le⟩)

theorem physicalWall_eq_scalarAbsorbingEndpoint (hI : OrdConnected I) (hWall : wall ∉ I) :
    if isLower then (wall : EReal) = scalarAbsorbingLower I
    else (wall : EReal) = scalarAbsorbingUpper I := by
  cases isLower
  · change (wall : EReal) = scalarAbsorbingUpper I
    apply le_antisymm _ ?_
    · by_contra! h
      obtain ⟨z,hz,hw⟩ := EReal.exists_between_coe_real h
      have hZ : z ∈ I := by
        apply E.inside 0
        exact ⟨EReal.coe_le_coe_iff.mp ((coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).2.trans hz.le),
          EReal.coe_lt_coe_iff.mp hw⟩
      exact not_lt_of_ge (coe_mem_scalarAbsorbingBounds hZ).2 hz
    · apply sSup_le
      rintro _ ⟨z,hz,rfl⟩
      exact EReal.coe_le_coe (E.strict_side_of_mem hI hWall hz).le
  · change (wall : EReal) = scalarAbsorbingLower I
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨z,hz,rfl⟩
      exact EReal.coe_le_coe (E.strict_side_of_mem hI hWall hz).le
    · by_contra! h
      obtain ⟨z,hw,hz⟩ := EReal.exists_between_coe_real h
      have hZ : z ∈ I := by
        apply E.inside 0
        exact ⟨EReal.coe_lt_coe_iff.mp hw,
          EReal.coe_le_coe_iff.mp (hz.le.trans (coe_mem_scalarAbsorbingBounds (E.cutoff_mem 0)).1)⟩
      exact not_lt_of_ge (coe_mem_scalarAbsorbingBounds hZ).1 hz

theorem cutoff_mem_Ioo_of_mem (hI : OrdConnected I) (hWall : wall ∉ I)
    {x : ℝ} (hx : x ∈ I) :
    ∀ᶠ n in atTop, x ∈ Ioo (E.lower n) (E.upper n) := by
  obtain ⟨k,hk⟩ := E.covers x hx
  have hw := E.strict_side_of_mem hI hWall hx
  filter_upwards [eventually_ge_atTop k] with n hn
  have hOrd := E.ordered k n hn
  cases isLower
  · exact ⟨hOrd.trans_lt hk,hw⟩
  · exact ⟨hw,hk.trans_le hOrd⟩

end ScalarOneWallExhaustion

namespace Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem absorbedPath_mem_scalarAbsorbingBounds_ae (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ t, F.absorbedPath t ω ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
  have hClosure : closure (Real.toEReal '' I) ⊆
      Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨z,hz,rfl⟩
    exact coe_mem_scalarAbsorbingBounds hz
  filter_upwards [F.path_mem_before_lifetime,F.finite_lifetime_endpoint_boundary hnull R] with ω hm hb t
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · rw [absorbedPath,ite_eq_left ht]
    exact coe_mem_scalarAbsorbingBounds (hm t ht)
  · rw [absorbedPath,ite_eq_right ht]
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
    exact hClosure (hb L hL.symm).1

theorem absorbedPath_eq_of_outside_interior_ae :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → F.absorbedPath s ω ∉ Real.toEReal '' I →
      F.absorbedPath t ω = F.absorbedPath s ω := by
  filter_upwards [F.path_mem_before_lifetime] with ω hm s t hst hOut
  have hs : ¬ (s : WithTop ℝ≥0) < F.lifetime ω := by
    intro hs
    apply hOut
    rw [absorbedPath,ite_eq_left hs]
    exact mem_image_of_mem Real.toEReal (hm s hs)
  have ht : ¬ (t : WithTop ℝ≥0) < F.lifetime ω :=
    not_lt.mpr ((not_lt.mp hs).trans (WithTop.coe_le_coe.mpr hst))
  simp only [absorbedPath,ite_eq_right hs,ite_eq_right ht]

end Stochastic.ScalarInteriorFamily
end InterlacingDiffusions
