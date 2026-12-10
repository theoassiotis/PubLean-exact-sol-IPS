module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntranceRestartSurvival

/-! The literal Dyson entrance marginal of each actual coincident row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "GRow" => GTInteriorRow (univ : Set ℝ)

private theorem coincidentRow_top_entranceLaw (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    HasLaw (coincidentRow N c N t.val)
      ((coincidentTopEntrance N c t).map Subtype.val) (P N) := by
  let ν := coincidentTopEntrance N c t
  have hProj : HasLaw (Prod.fst : BrownianGTInitialArray N → GRow N) ν
      (ν ⊗ₘ lowerRowsLink brownianGTLink N) :=
    ⟨measurable_fst.aemeasurable,Measure.fst_compProd _ _⟩
  have hTyped : HasLaw (coincidentGibbsObservation N c t.val N) ν (P N) :=
    hProj.comp (readArray_entranceLaw_driver N c t)
  have hPhys : HasLaw (Subtype.val : GRow N → GTPhysicalRow N) (ν.map Subtype.val) ν :=
    ⟨measurable_subtype_coe.aemeasurable,rfl⟩
  refine ⟨(measurable_coincidentRow N c N t.val).aemeasurable,?_⟩
  rw [← (hPhys.comp hTyped).map_eq]
  exact Measure.map_congr ((observePositions_val_driver_ae N c t).mono fun _ h => (h N le_rfl).symm)

/-- Each row on the actual finite Brownian basis has its own rank's literal
Dyson entrance marginal. -/
theorem coincidentRow_entranceLaw (N : ℕ) (c : ℝ) (t : PositiveBrownianTime) :
    ∀ n ≤ N, HasLaw (coincidentRow N c n t.val)
      ((coincidentTopEntrance n c t).map Subtype.val) (P N) := by
  induction N with
  | zero =>
    intro n hn
    have hn₀ : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact coincidentRow_top_entranceLaw 0 c t
  | succ N ih =>
    intro n hn
    by_cases he : n = N+1
    · subst n
      exact coincidentRow_top_entranceLaw (N+1) c t
    · have hn' : n ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne hn he)
      let hP := lowerDrivers_measurePreserving N
      refine ⟨(measurable_coincidentRow (N+1) c n t.val).aemeasurable,?_⟩
      calc
        _ = (P (N+1)).map (coincidentRow N c n t.val ∘ lowerDrivers N) :=
          Measure.map_congr ((lowerDrivers_coincidentRow_ae N c).mono fun _ h => (h n hn' t.val).symm)
        _ = (P N).map (coincidentRow N c n t.val) := by
          rw [← Measure.map_map (measurable_coincidentRow N c n t.val) hP.measurable,hP.map_eq]
        _ = _ := (ih n hn').map_eq

/-- From the literal coincident state, conditioning on the original
initial natural past gives the actual rank-dependent entrance law. -/
theorem coincidentRow_initial_natural_condExp (N : ℕ) (c : ℝ) (n : ℕ) (hn : n ≤ N)
    (t : PositiveBrownianTime) (f : GTPhysicalRow n → ℝ) (hf : Measurable f) :
    (P N)[(fun p => f (coincidentRow N c n t.val p)) |
      Filtration.natural (coincidentRow N c n) (fun u => (measurable_coincidentRow N c n u).stronglyMeasurable) 0]
      =ᵐ[P N] fun _ => ∫ a, f a.val ∂(coincidentTopEntrance n c t) := by
  have h := entranceHistory_initial_condExp_of_fixed (P N) (coincidentRow N c n)
    (fun u => (measurable_coincidentRow N c n u).stronglyMeasurable) (fun _ => c)
    (coincidentRow_zero N c n) t.val _ (coincidentRow_entranceLaw N c t n hn).map_eq f hf
  exact h.trans (EventuallyEq.of_eq (funext fun _ =>
    integral_map_of_stronglyMeasurable measurable_subtype_coe hf.stronglyMeasurable))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
