module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayRestartLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceArrayLaw

/-! The actual coincident-start Brownian array on its original driver basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "F" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)
local notation "GRow" => GTInteriorRow (univ : Set ℝ)

/-- The actual top-row entrance law on the chamber carrier of the array. -/
def coincidentTopEntrance (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) : Measure (GRow N) :=
  (translatedBrownianEntranceMeasure (N+1) c s).map (fullLineBrownianChamberEquiv (N+1)).symm

instance coincidentTopEntrance_probability (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    IsProbabilityMeasure (coincidentTopEntrance N c s) :=
  (Measure.isProbabilityMeasure_map_iff
    (fullLineBrownianChamberEquiv (N+1)).symm.measurable.aemeasurable).mpr inferInstance

/-- The physical coincident-start positions are adapted to the original
completed common Brownian filtration. -/
theorem coincidentRow_stronglyAdapted (N : ℕ) (c : ℝ) (n : ℕ) :
    StronglyAdapted (F N) (coincidentRow N c n) := by
  let C := constructedBrownianDrivers_contract (BrownianGTDriverIndex N)
  have hv (n : ℕ) (i : Fin (n+1)) : Adapted (F N)
      (fun t p => c + constructedBrownianGTDriver N n i t p) :=
    fun t => measurable_const.add ((C.2.1 (brownianGTDriverIndex N n i)) t).measurable
  have hd := adapted_closedGTMap_of_ae_inputs (ℱ := F N) (μ := P N) (coincidentInputs N c)
    (fun n i t p => c + constructedBrownianGTDriver N n i t p) hv (coincidentInputs_ae N c) C.2.2.2.2.2
  intro t
  let : MeasurableSpace (Driver N) := (F N) t
  exact (measurable_pi_iff.mpr fun i => hd n i t).stronglyMeasurable

/-- The actual typed readout at the time of restart. -/
def coincidentGibbsObservation (N : ℕ) (c : ℝ) (s : ℝ≥0) (n : ℕ) (p : Driver N) : GRow n :=
  observePositions N (driverPositions N c s p) n

theorem measurable_coincidentGibbsObservation (N : ℕ) (c : ℝ) (s : ℝ≥0) (n : ℕ) :
    Measurable[(F N) s] (coincidentGibbsObservation N c s n) := by
  let : MeasurableSpace (Driver N) := (F N) s
  have hm : Measurable[(F N) s] (driverPositions N c s) :=
    measurable_pi_iff.mpr fun j => (coincidentRow_stronglyAdapted N c j.val s).measurable
  exact (measurable_observePositions N n).comp hm

theorem coincidentGibbsObservation_law (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    (P N).map (fun p => (coincidentGibbsObservation N c s.val N p,
      lowerRowsAt (fun n _ => coincidentGibbsObservation N c s.val n) 0 N p)) =
        (coincidentTopEntrance N c s) ⊗ₘ lowerRowsLink brownianGTLink N := by
  have he : (fun p => (coincidentGibbsObservation N c s.val N p,
      lowerRowsAt (fun n _ => coincidentGibbsObservation N c s.val n) 0 N p)) =
      readArray N ∘ driverPositions N c s.val := by
    funext p
    have h (n : ℕ) : lowerRowsAt (fun j _ => coincidentGibbsObservation N c s.val j) 0 n p =
        lowerRowsAt (fun j _ x => observePositions N x j) 0 n (driverPositions N c s.val p) := by
      induction n with
      | zero => rfl
      | succ n ih => exact Prod.ext rfl ih
    exact Prod.ext rfl (h N)
  rw [he]
  exact (readArray_entranceLaw_driver N c s).map_eq

theorem coincidentGibbsObservation_val_ae (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    ∀ᵐ p ∂P N, ∀ n ≤ N, ∀ i,
      (coincidentGibbsObservation N c s.val n p).val i = closedGTMap (coincidentInputs N c p) n i s.val :=
  (observePositions_val_driver_ae N c s).mono fun _ h n hn i => congrFun (h n hn) i

theorem coincidentInputs_shift_ae (N : ℕ) (c : ℝ) (s : ℝ≥0) :
    ∀ᵐ p ∂P N, ∀ n ≤ N, ∀ i t,
      (coincidentInputs N c p).path n i (s+t) - (coincidentInputs N c p).path n i s =
        brownianGTShiftDriver (constructedBrownianGTDriver N) s n i t p := by
  filter_upwards [coincidentInputs_ae N c] with p hp n _ i t
  rw [hp n i (s+t),hp n i s,brownianGTShiftDriver,constructedBrownianGTDriver]
  ring

/-- The actual reflected system on the same recentered drivers, starting at
any positive time of the closed coincident-start paths. -/
theorem exists_coincidentArray_restart (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    let H := constructedBrownianGTDriver_shiftedBasis N s.val
    ∃ G : BrownianGTArrayOnBasis (B := brownianGTShiftDriver (constructedBrownianGTDriver N) s.val)
      H.brownian H.adapted H.increment_indep (coincidentGibbsObservation N c s.val) N
      (coincidentTopEntrance N c s),
      ∀ᵐ p ∂P N, ∀ n ≤ N, ∀ t, (G.ref n).path t p = coincidentRow N c n (s.val+t) p :=
  exists_brownianGTArray_restart_closedGTMap (constructedBrownianGTDriver_shiftedBasis N s.val)
    (coincidentInputs N c) (coincidentGibbsObservation N c s.val) (coincidentTopEntrance N c s)
    (measurable_coincidentGibbsObservation N c s.val) (coincidentGibbsObservation_law N c s)
    (coincidentGibbsObservation_val_ae N c s) (coincidentInputs_shift_ae N c s.val)

/-- Each actual row is Dyson Brownian motion at positive times, conditional
on its entire original natural past including the coincident time-zero state. -/
theorem coincidentRow_positive_natural_markov (N : ℕ) (c : ℝ) :
    ∀ n ≤ N, ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ f : GTPhysicalRow n → ℝ, Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
        (P N)[(fun p => f (coincidentRow N c n t p)) |
          Filtration.natural (coincidentRow N c n) (fun u => (measurable_coincidentRow N c n u).stronglyMeasurable) s] =ᵐ[P N]
          fun p => ∫ a, f a.val ∂(brownianGTTransitions n).kernel s t
            (gtObserve brownianGTPoint (coincidentRow N c) n s p) := by
  let ν (s : ℝ≥0) : Measure (GRow N) := if h : 0 < s then coincidentTopEntrance N c ⟨s,h⟩
    else Measure.dirac (brownianGTPoint N)
  refine brownianGTClosedRow_positive_markov (coincidentInputs N c)
    (fun n t => (measurable_coincidentRow N c n t).stronglyMeasurable)
    (coincidentGibbsObservation N c) ν ?_ (fun s _ => constructedBrownianGTDriver_shiftedBasis N s)
    (fun s _ => measurable_coincidentGibbsObservation N c s) ?_ ?_
    (fun s _ => coincidentInputs_shift_ae N c s)
  · intro s hs
    rw [show ν s = coincidentTopEntrance N c ⟨s,hs⟩ by simp [ν,hs]]
    infer_instance
  · intro s hs
    simpa only [ν,dite_eq_left hs] using coincidentGibbsObservation_law N c ⟨s,hs⟩
  · exact fun s hs => coincidentGibbsObservation_val_ae N c ⟨s,hs⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
