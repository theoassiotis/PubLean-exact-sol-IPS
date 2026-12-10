module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualTraces

/-! Compact one-wall charts for the actual equations of a supplied
system with an initially random lower row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

/-- The lower coordinates use one common interior exhaustion. The
regular charts need only the intervals from that exhaustion. -/
abbrev CommonLowerCharts {ι : Type*} {I : Set ℝ} {c : ℝ} (n : ℕ)
    (isLower : Bool) (wall : ℝ) (E : ScalarInteriorExhaustion I c) (x : ι → ℝ) :=
  Charts (y := fun _ : Fin (n+1) => c) isLower wall (fun _ => E) x

namespace CommonLowerCharts

variable {ι : Type*} {I : Set ℝ} {c : ℝ} {n : ℕ}
  {isLower : Bool} {wall : ℝ} {E : ScalarInteriorExhaustion I c} {x : ι → ℝ}
  (C : CommonLowerCharts n isLower wall E x)

/-- Closed-chart interior membership of each actual lower prefix row. -/
theorem dual_mem_inner (j : ℕ) : Icc (E.lower j) (E.upper j) ⊆ Ioo (C.inner.lower j) (C.inner.upper j) :=
  C.y_mem_inner j 0

/-- The physical lower bound is the wall whenever its flag is enabled. -/
theorem bounds_of_physicalLower (j : ℕ) {w : InterlacingWallIndices ι (Fin (n+1))}
    {i : ι} (h : physicalLower w isLower i = true) :
    C.inner.lower j = wall ∧ C.outer.lower j = wall := by
  have hs := (Bool.and_eq_true_iff.mp h).1
  simp [ScalarOneWallExhaustion.lower,hs]

/-- The physical upper bound is the wall whenever its flag is enabled. -/
theorem bounds_of_physicalUpper (j : ℕ) {w : InterlacingWallIndices ι (Fin (n+1))}
    {i : ι} (h : physicalUpper w isLower i = true) :
    C.inner.upper j = wall ∧ C.outer.upper j = wall := by
  have hs := Bool.eq_false_of_ne_true (Bool.not_eq.mp (Bool.and_eq_true_iff.mp h).1)
  simp [ScalarOneWallExhaustion.upper,hs]

variable [Fintype ι]

/-- Compact continuous live paths fit strictly inside every artificial
margin of all sufficiently large charts. At the physical endpoint a
coordinate need only be strictly inside when it has a moving wall there. -/
theorem eventually_artificialMargins
    {pL pU : ι → Bool} {v : ℝ≥0 → ι → ℝ} {T : ℝ≥0}
    (hC : ContinuousOn v (Icc 0 T))
    (hBody : ∀ t ≤ T, ∀ i, v t i ∈ insert wall I)
    (hLow : ∀ t ≤ T, ∀ i, isLower = true → pL i = false → wall < v t i)
    (hUp : ∀ t ≤ T, ∀ i, isLower = false → pU i = false → v t i < wall) :
    ∀ᶠ j : ℕ in atTop, ∀ t ≤ T, ∀ i,
      (pL i = false → C.inner.lower j < v t i) ∧ (pU i = false → v t i < C.inner.upper j) := by
  have hExtremes (i : ι) :
      ∃ tmin ∈ Icc (0 : ℝ≥0) T, ∃ tmax ∈ Icc (0 : ℝ≥0) T, ∀ t ≤ T,
        v tmin i ≤ v t i ∧ v t i ≤ v tmax i := by
    have hCont := (continuous_apply i).comp_continuousOn hC
    obtain ⟨tmin,hmin,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le : 0 ≤ T)) hCont
    obtain ⟨tmax,hmax,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le : 0 ≤ T)) hCont
    exact ⟨tmin,hmin,tmax,hmax,fun t ht => ⟨hm ⟨zero_le,ht⟩,hM ⟨zero_le,ht⟩⟩⟩
  have hPer (i : ι) : ∀ᶠ j : ℕ in atTop, ∀ t ≤ T,
      (pL i = false → C.inner.lower j < v t i) ∧ (pU i = false → v t i < C.inner.upper j) := by
    by_cases hs : isLower = true
    · have hRight : ∀ᶠ j : ℕ in atTop, ∀ t ≤ T, v t i < C.inner.upper j := by
        obtain ⟨tmin,hmin,tmax,hmax,hBounds⟩ := hExtremes i
        rcases mem_insert_iff.mp (hBody tmax hmax.2 i) with hw | hI
        · apply Eventually.of_forall
          intro j t ht
          have hW : wall < C.inner.upper j := by
            simpa only [ScalarOneWallExhaustion.upper,hs,ite_true] using C.inner.wall_gap j
          exact ((hBounds t ht).2.trans_eq hw).trans_lt hW
        · obtain ⟨j,hj⟩ := C.innerInterior.covers _ hI
          filter_upwards [eventually_ge_atTop j] with k hk t ht
          have hMem := C.inner_of_openInterior
            (show v tmax i ∈ Ioo (C.innerInterior.lower k) (C.innerInterior.upper k) from
              ⟨(C.innerInterior.lower_antitone hk).trans_lt hj.1,
                hj.2.trans_le (C.innerInterior.upper_monotone hk)⟩)
          exact (hBounds t ht).2.trans_lt hMem.2
      filter_upwards [hRight] with j hR t ht
      refine ⟨fun h => ?_,fun _ => hR t ht⟩
      rw [show C.inner.lower j = wall by simp [ScalarOneWallExhaustion.lower,hs]]
      exact hLow t ht i hs h
    · have hs' := Bool.eq_false_of_ne_true hs
      have hLeft : ∀ᶠ j : ℕ in atTop, ∀ t ≤ T, C.inner.lower j < v t i := by
        obtain ⟨tmin,hmin,tmax,hmax,hBounds⟩ := hExtremes i
        rcases mem_insert_iff.mp (hBody tmin hmin.2 i) with hw | hI
        · apply Eventually.of_forall
          intro j t ht
          have hW : C.inner.lower j < wall := by
            simpa only [ScalarOneWallExhaustion.lower,hs',Bool.false_eq_true,ite_false] using C.inner.wall_gap j
          exact (hW.trans_eq hw.symm).trans_le (hBounds t ht).1
        · obtain ⟨j,hj⟩ := C.innerInterior.covers _ hI
          filter_upwards [eventually_ge_atTop j] with k hk t ht
          have hMem := C.inner_of_openInterior
            (show v tmin i ∈ Ioo (C.innerInterior.lower k) (C.innerInterior.upper k) from
              ⟨(C.innerInterior.lower_antitone hk).trans_lt hj.1,
                hj.2.trans_le (C.innerInterior.upper_monotone hk)⟩)
          exact hMem.1.trans_le (hBounds t ht).1
      filter_upwards [hLeft] with j hL t ht
      refine ⟨fun _ => hL t ht,fun h => ?_⟩
      rw [show C.inner.upper j = wall by simp [ScalarOneWallExhaustion.upper,hs']]
      exact hUp t ht i hs' h
  filter_upwards [eventually_all.mpr hPer] with j h t ht i
  exact h i t ht

end CommonLowerCharts

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
