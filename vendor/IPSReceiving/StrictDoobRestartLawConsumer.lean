import StrictDoobKernelDynamicsConsumer
import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartMarkov

/-! Earlier events in the full canonical position history give the
literal strict-start Doob mixtures on each positive continuous tail. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace ExactSolIPS

variable {N : ℕ}
local notation "Path" => C(ℝ≥0,Fin N → ℝ)
local notation "G" => continuousPositionFiltration (Fin N → ℝ)

/-- A restart records the whole shifted ambient path after every event in
the earlier natural filtration. -/
def HasVandermondePositionRestarts {J : Type*} [MeasurableSpace J]
    (ν : Measure Path) (κ : Kernel J Path) (Z : ℝ≥0 → Path → J) : Prop :=
  ∀ s > 0, ∀ A : Set Path, MeasurableSet[G s] A →
    (ν.restrict A).map (shift s) = κ ∘ₘ ((ν.restrict A).map (Z s))

                                                                       
                                                                      
                                                                          
theorem vandermondePositionRestarts_of_entranceFDD
    {I : Interval} (z₀ : interiorStrictChamber I.carrier N) (x : Fin N → ℝ)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, p t ∈ interiorStrictChamber I.carrier N)
    (κ : Kernel (interiorStrictChamber I.carrier N) Path) [IsMarkovKernel κ]
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier N))
    (hShift : ∀ s, entranceShiftTransitions M s = M)
    (hRows : ∀ z : interiorStrictChamber I.carrier N,
      (∀ᵐ p ∂κ z, ∀ t, p t ∈ interiorStrictChamber I.carrier N) ∧
      HasMarkovFiniteDimensionalLaws (κ z) (fun t p => observationIn z₀ id (p t)) (Measure.dirac z) M)
    (η : ℝ≥0 → Measure (interiorStrictChamber I.carrier N))
    (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (hFDD : HasEntranceFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t)) η M) :
    HasVandermondePositionRestarts ν κ (fun t p => observationIn z₀ id (p t)) := by
  let J := interiorStrictChamber I.carrier N
  let Z (t : ℝ≥0) (p : Path) : J := observationIn z₀ id (p t)
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (measurable_observationIn hJ z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  intro s hs A hA
  have hA' := hA
  change MeasurableSet[continuousPositionFiltration (Fin N → ℝ) s] A at hA'
  rw [continuousPositionFiltration,Filtration.natural_eq_comap] at hA'
  obtain ⟨V,hV,hAV⟩ := hA'
  let readPast (p : Path) (r : Iic s) := if 0 < r.val then (Z r.val p).val else x
  have hmPast : Measurable[entranceHistorySpace Z s] readPast := by
    apply @Measurable.of_eval Path (Iic s) (fun _ => Fin N → ℝ)
      (entranceHistorySpace Z s) (fun _ => inferInstance)
    intro r
    by_cases hr : 0 < r.val
    · simp only [readPast,ite_eq_left hr]
      exact measurable_subtype_coe.comp
        (measurable_observationSpace (fun r : Ioc (0:ℝ≥0) s => Z r.val) ⟨r.val,hr,r.property⟩)
    · simp only [readPast,ite_eq_right hr]
      exact measurable_const
  let C := readPast ⁻¹' V
  have hC : MeasurableSet[entranceHistorySpace Z s] C := hmPast hV
  have hCA : C =ᵐ[ν] A := by
    filter_upwards [hLive] with p hp
    have hEq (r : Iic s) : readPast p r = p r.val := by
      by_cases hr : 0 < r.val
      · simp only [readPast,ite_eq_left hr]
        exact observationIn_coe_of_mem z₀ id _ (hp.2 r.val hr)
      · have hz : r.val = 0 := le_antisymm (not_lt.mp hr) bot_le
        simpa only [readPast,ite_eq_right hr,hz] using hp.1.symm
    rw [← hAV]
    change (readPast p ∈ V) = ((fun r : Iic s => p r.val) ∈ V)
    rw [funext hEq]
  have hEq : (ν.restrict C).map (shift s) = κ ∘ₘ ((ν.restrict C).map (Z s)) := by
    apply map_continuousRestart_restrict_of_entranceFDD ν Z (fun t => (hZ t).stronglyMeasurable)
      η hη M hFDD s hs C hC (shift s) (measurable_shift s) κ Z hZ Subtype.val measurable_subtype_coe
    · exact fun t => ae_of_all _ fun _ => rfl
    · intro t
      filter_upwards [hLive] with p hp
      exact observationIn_coe_of_mem z₀ id _ (hp.2 (s+t) (hs.trans_le le_self_add))
    · apply ae_of_all
      intro z
      rw [hShift s]
      exact (hRows z).2
    · exact ae_of_all _ fun z t => (hRows z).1.mono fun p hp =>
        observationIn_coe_of_mem z₀ id _ (hp t)
  rwa [Measure.restrict_congr_set hCA] at hEq

#print axioms vandermondePositionRestarts_of_entranceFDD

end ExactSolIPS
