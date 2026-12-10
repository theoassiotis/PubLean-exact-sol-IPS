import VandermondeZeroDynamicsProcessConsumer
import VandermondeZeroDynamicsRawMarkovConsumer
import StrictDoobActualEntranceDynamicsConsumer
import StrictDoobOccupationMeanConsumer

/-! Equations (24) and (25) on the same continuous entrance law. The
sample restriction only discards a measurable null set. -/

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open scoped ENNReal NNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace ExactSolIPS

/-- The intrinsic SDE (25) on the mixed weak-start entrance measure,
using the scalar density identification `hp` and the same finite-dimensional entrance laws. -/
theorem actualVandermonde_isNoncolliding_on_fullMeasure
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted F B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
    {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}
    (hStanding : Standing I C L) (j : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (j.val+1)).a
      (C.atLevel L (j.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k) {N : ℕ}
    (p : ScalarTransitions I (C.atLevel L (j.val+1)))
    (Q : NoncollidingSemigroup I (C.atLevel L (j.val+1)) (N+1) p)
    (hp : ∀ (s : ℝ), 0 < s → ∀ u ∈ I.carrier,
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel L (j.val+1)) hStanding.1) hNull hc hk s.toNNReal u)
    (x : Fin (N+1) → ℝ) (hx : Direction.up.chamber I x)
    (ν : Measure C(ℝ≥0,Fin (N+1) → ℝ)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ p ∂ν, p 0 = x ∧ ∀ t > 0, strictChamber I (p t))
    (hMarg : ∀ t, ν.map (fun ω => ω t) = Q.transition t x)
    (z₀ : interiorStrictChamber I.carrier (N+1))
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier (N+1)))
    (hMapped : ∀ s t (y : interiorStrictChamber I.carrier (N+1)),
      (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val)
    (hFDD : HasEntranceFiniteDimensionalLaws (ν.map puncture) (observe (observationIn z₀ id) z₀)
      (fun t => (Q.transition t x).map (observationIn z₀ id)) M) :
    ∃ S : Set C(ℝ≥0,Fin (N+1) → ℝ), ∃ hS : MeasurableSet S, ∃ hFull : ∀ᵐ ω ∂ν, ω ∈ S,
      IsNoncolliding Q x ((vandermonde_actualEntranceCanonicalProcess ν).vandermondeFullMeasureSubtype S hS hFull) ∧
      (ν.comap (Subtype.val : S → _)).map (Subtype.val : S → _) = ν := by
  let D := C.atLevel L (j.val+1)
  let P := vandermonde_actualEntranceCanonicalProcess ν
  have hConn : OrdConnected I.carrier := by
    constructor
    intro a ha b hb z hz
    exact ⟨ha.1.trans_le (by exact_mod_cast hz.1),lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2⟩
  have hShifted {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I.carrier)
      (T : ℝ≥0) : HasVandermondeShiftedChartDynkin ν P.filtration D P.path l u T := by
    intro f hf s hs m
    exact actualVandermonde_entrance_stoppedDynkin hStanding j H hNull hc hk p Q hp x hx
      ν hLive z₀ M hMapped hFDD hlu.le hseg T s hs m hf
  have hMean {l u : ℝ} (hlu : l < u) (hseg : Icc l u ⊆ I.carrier)
      (T : ℝ≥0) : HasVandermondeChartDynkin ν D P.path l u T :=
    hasVandermondeChartDynkin_of_shifted_martingales ν D hlu.le T (hShifted hlu hseg T)
  have hTransitions := vandermondeRawCanonical_hasTransitions_of_entranceFDD Q x hx
    ν hLive hMarg z₀ M hMapped hFDD
  obtain ⟨S,hS,hFull,hSDE⟩ := exists_isNoncolliding_on_fullMeasure_of_chart_dynkin Q x P
    I.isOpen_carrier hConn hStanding.1 hc hx (fun ω => ω.continuous) hLive hTransitions
    (fun hlu hseg _ T => hShifted hlu hseg T) (fun hlu hseg _ T => hMean hlu hseg T)
  exact ⟨S,hS,hFull,hSDE,(measurePreserving_vandermondeFullMeasureSubtype hS hFull).map_eq⟩

#print axioms actualVandermonde_isNoncolliding_on_fullMeasure

end ExactSolIPS
