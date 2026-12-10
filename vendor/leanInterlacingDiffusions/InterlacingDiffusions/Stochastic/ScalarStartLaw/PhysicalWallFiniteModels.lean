module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallChartLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedCutoff
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension

/-! Exact compact-model identifications for a fixed physical absorbing
endpoint. Only a temporary artificial reflection is removed by an
opposite-end nonarrival result. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

namespace ScalarTwoRegularExtension

theorem dualDrift_eq_on_overlap {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
    (A : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b I)
    (hlu : l < u) :
    EqOn A.dualDrift (fun z => deriv a z - b z) (Icc l u ∩ I) := by
  intro z hz
  rcases lt_or_eq_of_le hz.1.1 with hL | hL
  · rcases lt_or_eq_of_le hz.1.2 with hU | hU
    · exact A.dual_drift_eq ⟨hL,hU⟩
    · subst z
      have hMem : u ∈ closure (Ioo l u) := by
        rw [closure_Ioo hlu.ne]
        exact ⟨hlu.le,le_rfl⟩
      let _ : NeBot (𝓝[Ioo l u] u) := mem_closure_iff_nhdsWithin_neBot.mp hMem
      exact tendsto_nhds_unique A.dual_drift_upper_trace
        ((R.dual.drift.continuousAt (R.isOpen.mem_nhds hz.2)).continuousWithinAt)
  · subst z
    have hMem : l ∈ closure (Ioo l u) := by
      rw [closure_Ioo hlu.ne]
      exact ⟨le_rfl,hlu.le⟩
    let _ : NeBot (𝓝[Ioo l u] l) := mem_closure_iff_nhdsWithin_neBot.mp hMem
    exact tendsto_nhds_unique A.dual_drift_lower_trace
      ((R.dual.drift.continuousAt (R.isOpen.mem_nhds hz.2)).continuousWithinAt)

end ScalarTwoRegularExtension

namespace Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
  {isLower : Bool} {wall : ℝ} (G : ScalarOneWallExhaustion I isLower wall)

theorem compactAbsorbed_matches_physicalChartObservation
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a' b' : ℝ → ℝ} {I' : Set ℝ} (R' : ScalarDiffusionRegularOn a' b' I')
    (n m : ℕ) (hx : x ∈ Ioo (G.lower n) (G.upper n))
    (hIn : Icc (G.lower n) (G.upper n) ⊆ I')
    (ha : EqOn a' a (Icc (G.lower n) (G.upper n) ∩ I))
    (hb : EqOn b' b (Icc (G.lower n) (G.upper n) ∩ I))
    (V : ScalarCompactHorizonFamily P B hB ℱ hBa hind a' b' (G.lower n) (G.upper n) x) :
    let T := scalarInteriorHorizon m
    let Y := F.absorbedChartPath (G.lower n) (G.upper n)
    ∀ᵐ ω ∂P, V.clock m ω = scalarInteriorExit Y (G.lower n) (G.upper n) T ω ∧
      (∀ s ≤ V.clock m ω, (V.prefix_data m).path s ω = Y s ω) ∧
      ∀ t ≤ T, V.path t ω = F.physicalChartObservation G n t ω := by
  let l := G.lower n
  let u := G.upper n
  let T := scalarInteriorHorizon m
  let Y := F.absorbedChartPath l u
  let U := V.prefix_data m
  let S := U.toUnreflected (V.noise_cap m) (V.noise_bound m)
  have h := F.matches_absorbedChartPath_through_first_exit R hnull hx.1 hx.2
    (G.chart_interior_subset n) ha hb (scalarInteriorHorizon_pos m) S (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall U.initial)
  filter_upwards [h,V.path_prefix R' hx.1 hx.2 hIn] with ω h hV
  refine ⟨h.1,h.2,?_⟩
  intro t ht
  have hm : min t (V.clock m ω) ≤ V.clock m ω := min_le_right _ _
  have hEq : scalarInteriorExit Y l u t ω = min t (V.clock m ω) := by
    have hClockEq : V.clock m ω = scalarInteriorExit Y l u T ω := h.1
    rw [hClockEq]
    exact boundedClosedExitTime_prefix (scalarInteriorSensor Y l u) t T ht ω
  change V.path t ω = Y (scalarInteriorExit Y l u t ω) ω
  rw [← hV m t ht,hEq]
  exact h.2 _ hm

theorem compactMixed_matches_physicalChartObservation_of_strict_artificial
    (R : ScalarDiffusionRegularOn a b I) (hWall : wall ∉ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a' b' : ℝ → ℝ} {I' : Set ℝ} (R' : ScalarDiffusionRegularOn a' b' I')
    (n m : ℕ) (hx : x ∈ Ioo (G.lower n) (G.upper n))
    {A C c : ℝ} (hc : c ∈ I') (hAl : A < G.lower n) (huC : G.upper n < C)
    (hSeg : Icc A C ⊆ I')
    (ha : EqOn a' a (Icc (G.lower n) (G.upper n) ∩ I))
    (hb : EqOn b' b (Icc (G.lower n) (G.upper n) ∩ I))
    (V : ScalarCompactHorizonFamily P B hB ℱ hBa hind a' b' (G.lower n) (G.upper n) x)
    (M : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a' b' I' A (G.lower n) x (G.upper n) C c)
    (t : ℝ≥0) (ht : t ≤ scalarInteriorHorizon m) :
    ∀ᵐ ω ∂P, (∀ s ≤ t, if isLower then F.absorbedPath s ω < (G.cutoff n : EReal)
      else (G.cutoff n : EReal) < F.absorbedPath s ω) →
      M.mixedPath (!isLower) t ω = F.physicalChartObservation G n t ω := by
  let l := G.lower n
  let u := G.upper n
  let T := scalarInteriorHorizon m
  let Y := F.absorbedChartPath l u
  let U := V.prefix_data m
  have hIn := (Icc_subset_Icc hAl.le huC.le).trans hSeg
  have hC := F.compactAbsorbed_matches_physicalChartObservation G R hnull R' n m hx hIn ha hb V
  have hMixed := M.mixedPath_eq_compactStopped_of_first_absorbing R' hc hAl hx.1 hx.2 huC hSeg
    hnull (scalarInteriorHorizon_pos m) U (V.noise_cap m) (V.noise_bound m) (!isLower)
  filter_upwards [hC,hMixed,V.path_prefix R' hx.1 hx.2 hIn,F.absorbedPath_continuous_ae hnull R,
    F.absorbedPath_mem_scalarAbsorbingBounds_ae R hnull] with ω hC hMixed hV hCont hBounds hStrict
  have hApply : t ≤ V.clock m ω ∨ U.path (V.clock m ω) ω = if !isLower then u else l := by
    rcases le_or_gt t (V.clock m ω) with h | h
    · exact Or.inl h
    · right
      have hκ : V.clock m ω = scalarInteriorExit Y l u t ω := by
        rw [hC.1,show scalarInteriorExit Y l u t ω = min t (scalarInteriorExit Y l u T ω) from
          boundedClosedExitTime_prefix (scalarInteriorSensor Y l u) t T ht ω,← hC.1,min_eq_right h.le]
      have hFace := F.absorbedChartPath_at_exit_eq_wall_or_cutoff G n t ω hCont hκ h
      have hAt : Y (V.clock m ω) ω = wall := by
        rcases hFace with hp | hp
        · exact hp
        · have hs := hStrict (V.clock m ω) h.le
          have hEq := scalarERealChart_coe_eq_of_mem_Icc
            (G.mem_chart_of_strict_artificial R.ordConnected hWall (hBounds (V.clock m ω)) hs)
          have hEq' : (Y (V.clock m ω) ω : EReal) = F.absorbedPath (V.clock m ω) ω := hEq
          change Y (V.clock m ω) ω = G.cutoff n at hp
          rw [hp] at hEq'
          cases isLower
          · exact False.elim (hs.ne hEq')
          · exact False.elim (hs.ne hEq'.symm)
      have hw : (if !isLower then u else l) = wall := by cases isLower <;> rfl
      rw [hw]
      exact (hC.2.1 _ le_rfl).trans hAt
  have hEq := hMixed t ht hApply
  have hStop := hV m t ht
  change U.path (min t (V.clock m ω)) ω = V.path t ω at hStop
  rw [min_comm] at hStop
  exact hEq.trans (hStop.trans (hC.2.2 t ht))

end Stochastic.ScalarInteriorFamily
end InterlacingDiffusions
