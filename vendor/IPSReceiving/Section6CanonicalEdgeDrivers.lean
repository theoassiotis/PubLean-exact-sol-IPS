import Section6DonorBasis
import Section6ArrayProjection

/-! The corner Brownian drivers of each projected edge are a subfamily
of the finite vector independent of the initial Gibbs array. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {I : Set ℝ} {n : ℕ}

/-- Inject the drivers selected by the projection into the full array
index, keeping the rank as the first component. -/
def section6CornerDriverIndex (d : Direction) (i : Fin (n+1)) :
    BrownianGTDriverIndex n :=
  ⟨i, section6CornerSlot d i.val⟩

theorem section6CornerDriverIndex_injective (d : Direction) :
    Injective (section6CornerDriverIndex (n := n) d) :=
  fun _ _ h => congrArg Sigma.fst h

/-- The canonical Gibbs basis supplies the path and pair-increment
independences needed for both actual reflected equations. -/
theorem section6CanonicalEdgeDriver_indep
    (m : Measure (Section6InitialArray I n)) [IsProbabilityMeasure m]
    (z : ∀ k, GTInteriorRow I k) (d : Direction) :
    let μ := section6CanonicalMeasure m
    let F := section6CanonicalFiltration m
    let B (i : Fin (n+1)) := section6CanonicalDriver m i.val (section6CornerSlot d i.val)
    (∀ i j, i ≠ j → IndepFun (fun ω r => B i r ω) (fun ω r => B j r ω) μ) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t → IndepFun
      (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) μ) ∧
    (∀ i j, ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance)
      (F s) μ) := by
  intro μ F B
  have hInd := (section6CanonicalInitial_contract m z).2.2.1
  have hPaths (i j : Fin (n+1)) (hij : i ≠ j) :
      IndepFun (fun ω r => B i r ω) (fun ω r => B j r ω) μ :=
    hInd.indepFun
      (i := section6CornerDriverIndex d i) (j := section6CornerDriverIndex d j)
      ((section6CornerDriverIndex_injective d).ne hij)
  refine ⟨hPaths, ?_, ?_⟩
  · intro i j hij s t _
    let read (w : ℝ≥0 → ℝ) := w t - w s
    have hm : Measurable read := (measurable_pi_apply t).sub (measurable_pi_apply s)
    exact (hPaths i j hij).comp hm hm
  · intro i j s t hst
    let read (v : BrownianGTDriverIndex n → ℝ) :=
      (v (section6CornerDriverIndex d i), v (section6CornerDriverIndex d j))
    have hm : Measurable read :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact section6CanonicalIncrement_observation m read hm s t hst

end ExactSolIPS.Reuse
