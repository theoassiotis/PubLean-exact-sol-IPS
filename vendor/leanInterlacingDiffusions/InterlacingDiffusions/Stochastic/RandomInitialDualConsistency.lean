module

public import InterlacingDiffusions.Stochastic.RandomInitialDualPrefix
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactConsistency

/-! Nested compact exits for an actual common random initial value.
The overlapping equations use the same original Brownian motion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Canonical scalar equations from the same random initial value agree on
the smaller chart up to its actual exit. Only interior regularity is
required for this uniqueness step. -/
theorem scalar_nested_exit_consistent_of_random_initial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u L U : ℝ} (hLl : L ≤ l) (hlu : l < u) (huU : u ≤ U)
    {ξ : Ω → ℝ} (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    (hI : Icc L U ⊆ I) {T V : ℝ≥0} (hT : 0 < T) (hV : 0 < V) (hTV : T ≤ V)
    {α β : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b α)
    (Q : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b β)
    (hSc : ∀ ω, Continuous (fun t => S.path t ω))
    (hQc : ∀ ω, Continuous (fun t => Q.path t ω))
    (hα : ∀ ω, α ω = scalarInteriorExit S.path l u T ω)
    (hβ : ∀ ω, β ω = scalarInteriorExit Q.path L U V ω)
    (hS0 : S.path 0 =ᵐ[P] ξ) (hQ0 : Q.path 0 =ᵐ[P] ξ) :
    ∀ᵐ ω ∂P, α ω ≤ β ω ∧ ∀ t, t ≤ α ω → S.path t ω = Q.path t ω := by
  let q := fun t ω => min (scalarInteriorSensor S.path l u t ω) (scalarInteriorSensor Q.path L U t ω)
  let κ := boundedClosedExitTime q (min T V)
  have hκ (ω : Ω) : κ ω = min (α ω) (β ω) := by
    dsimp only [κ, q]
    rw [hα ω, hβ ω]
    exact boundedClosedExitTime_min_sensor_horizon
      (scalarInteriorSensor S.path l u) (scalarInteriorSensor Q.path L U) T V ω
  have hκS : ∀ ω, κ ω ≤ α ω := fun ω => (hκ ω).trans_le (min_le_left _ _)
  have hκQ : ∀ ω, κ ω ≤ β ω := fun ω => (hκ ω).trans_le (min_le_right _ _)
  let S' := S.scalarRestrict κ (Eventually.of_forall hκS)
  let Q' := Q.scalarRestrict κ (Eventually.of_forall hκQ)
  have hqa : StronglyAdapted ℱ q := by
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((scalarInteriorSensor_adapted ℱ S.path l u S.adapted) t).prodMk
        ((scalarInteriorSensor_adapted ℱ Q.path L U Q.adapted) t))
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := Eventually.of_forall fun ω =>
    (scalarInteriorSensor_continuous S.path l u ω (hSc ω)).min
      (scalarInteriorSensor_continuous Q.path L U ω (hQc ω))
  have hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S'.path t ω ∈ Icc L U := by
    filter_upwards [hS0] with ω h0 t ht
    apply Icc_subset_Icc hLl huU
    exact scalarInteriorExit_bounds S.path l u T ω (hSc ω) hT
      (by rw [h0]; exact (hξ ω).1) (by rw [h0]; exact (hξ ω).2) (by rw [← hα ω]; exact ht.trans (hκS ω))
  have hQD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → Q'.path t ω ∈ Icc L U := by
    filter_upwards [hQ0] with ω h0 t ht
    exact scalarInteriorExit_bounds Q.path L U V ω (hQc ω) hV
      (by rw [h0]; exact hLl.trans_lt (hξ ω).1) (by rw [h0]; exact (hξ ω).2.trans_le huU)
      (by rw [← hβ ω]; exact ht.trans (hκQ ω))
  have hpath := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
    (hLl.trans (hlu.le.trans huU)) hI hqa hqc S' Q' hSD hQD (hS0.trans hQ0.symm)
  filter_upwards [hpath] with ω he
  have hαT : α ω ≤ T := by rw [hα ω]; exact boundedClosedExitTime_le _ _ _
  have horder : α ω ≤ β ω := by
    by_contra hn
    have hlt : β ω < α ω := lt_of_not_ge hn
    have hβV : scalarInteriorExit Q.path L U V ω < V := by rw [← hβ ω]; exact hlt.trans_le (hαT.trans hTV)
    have hz := boundedClosedExitTime_touch (scalarInteriorSensor Q.path L U) V ω
      (scalarInteriorSensor_continuous Q.path L U ω (hQc ω)) hβV
    have hspos := boundedClosedExitTime_before (scalarInteriorSensor S.path l u) T ω
      (β ω) (by change β ω < scalarInteriorExit S.path l u T ω; rw [← hα ω]; exact hlt)
    change 0 < min (S.path (β ω) ω-l) (u-S.path (β ω) ω) at hspos
    have hp : S.path (β ω) ω = Q.path (β ω) ω := he _ (by change β ω ≤ κ ω; rw [hκ ω]; exact le_min hlt.le le_rfl)
    change scalarInteriorSensor Q.path L U (scalarInteriorExit Q.path L U V ω) ω ≤ 0 at hz
    rw [← hβ ω] at hz
    change min (Q.path (β ω) ω-L) (U-Q.path (β ω) ω) ≤ 0 at hz
    rw [← hp] at hz
    have hsmall := lt_min_iff.mp hspos
    have hlarge : 0 < min (S.path (β ω) ω-L) (U-S.path (β ω) ω) :=
      lt_min (by linarith [hsmall.1]) (by linarith [hsmall.2])
    exact (not_le_of_gt hlarge) hz
  refine ⟨horder, ?_⟩
  intro t ht
  apply he t
  change t ≤ κ ω
  rw [hκ ω, min_eq_left horder]
  exact ht

/-- Nested consistency for the concrete random-start prefix carriers. -/
theorem RandomInitialInteriorPrefix.nested_consistent_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u L U : ℝ} (hLl : L ≤ l) (hlu : l < u) (huU : u ≤ U)
    {ξ : Ω → ℝ} (hξ : ∀ ω, ξ ω ∈ Ioo l u)
    (hI : Icc L U ⊆ I) {T V : ℝ≥0} (hT : 0 < T) (hV : 0 < V) (hTV : T ≤ V)
    (S : RandomInitialInteriorPrefix P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u ξ T)
    (Q : RandomInitialInteriorPrefix P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b L U ξ V) :
    ∀ᵐ ω ∂P, scalarInteriorExit S.path l u T ω ≤ scalarInteriorExit Q.path L U V ω ∧
      ∀ t, t ≤ scalarInteriorExit S.path l u T ω → S.path t ω = Q.path t ω := by
  have he := scalar_nested_exit_consistent_of_random_initial hB ℱ hBa hind R hLl hlu huU hξ hI
    hT hV hTV S.equation Q.equation
    (fun ω => S.equation_path.symm ▸ S.continuous_path ω)
    (fun ω => Q.equation_path.symm ▸ Q.continuous_path ω)
    (fun ω => by rw [S.equation_path]) (fun ω => by rw [Q.equation_path])
    (Eventually.of_forall fun ω => by rw [S.equation_path, S.initial])
    (Eventually.of_forall fun ω => by rw [Q.equation_path, Q.initial])
  simpa only [S.equation_path, Q.equation_path] using he

end InterlacingDiffusions.Stochastic
