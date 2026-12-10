import StrictDoobDynkinConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! The stopped martingale problem depends only on the calibrated Markov
finite-dimensional laws and the continuous physical readout. Hence it
holds in every fibre of the actual strict restart position kernel. -/

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ExactSolIPS

theorem actualVandermonde_stoppedDynkin_of_continuousMarkovFDD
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
    (z₀ x : interiorStrictChamber I.carrier (N+1))
    (ν : Measure C(ℝ≥0,Fin (N+1) → ℝ)) [IsProbabilityMeasure ν]
    (hLive : ∀ᵐ p ∂ν, ∀ t, p t ∈ interiorStrictChamber I.carrier (N+1))
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier (N+1)))
    (hK : ∀ s t, M.kernel s t =
      actualFellerKMDoobKernel H (scalarRegularOfPositive I (C.atLevel L (j.val+1)) hStanding.1)
        hNull hc hk (t-s) (fellerDoobEigenvalue (vandermondeEigenvalue (C.atLevel L (j.val+1)) (N+1)) (t-s))
        (fun y => ENNReal.ofReal (vandermonde y.val)))
    (hFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t))
      (Measure.dirac x) M)
    (u : C((Fin (N+1) → ℝ),ℝ)) (T : ℝ≥0)
    (hCompact : IsCompact {z : Fin (N+1) → ℝ | 0 ≤ u z})
    (hDistinct : ∀ z, 0 ≤ u z → Function.Injective z)
    (hPhysical : ∀ z, 0 ≤ u z → ∀ i, z i ∈ I.carrier)
    {f : (Fin (N+1) → ℝ) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Martingale (vandermondeStoppedDynkinTest (C.atLevel L (j.val+1)) f u T)
      (continuousPositionFiltration (Fin (N+1) → ℝ)) ν := by
  obtain ⟨A,P,hP,hPstrict,hRead,M',hK',hFDD'⟩ :=
    exists_actualVandermonde_row_readouts hStanding j H hNull hc hk x
  let : IsProbabilityMeasure P := hP
  have hM : M = M' := by
    have hEq : M.kernel = M'.kernel := funext fun s => funext fun t => (hK s t).trans (hK' s t).symm
    cases M
    cases M'
    cases hEq
    rfl
  let J := interiorStrictChamber I.carrier (N+1)
  have hJ : MeasurableSet J := (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).measurableSet
  let read (q : J) := q.val
  let Z (t : ℝ≥0) (p : C(ℝ≥0,Fin (N+1) → ℝ)) := observationIn z₀ id (p t)
  let Z' (t : ℝ≥0) (p : C(ℝ≥0,Fin (N+1) → ℝ)) := observationIn x id (p t)
  have hZ (t : ℝ≥0) : Measurable (Z t) :=
    (measurable_observationIn hJ z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hZ' (t : ℝ≥0) : Measurable (Z' t) :=
    (measurable_observationIn hJ x measurable_id).comp (ContinuousMap.measurable_eval t)
  have hZread (t : ℝ≥0) : (fun p => read (Z t p)) =ᵐ[ν] fun p => p t :=
    hLive.mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t)
  have hZ'read (t : ℝ≥0) : (fun p => read (Z' t p)) =ᵐ[P] fun p => p t :=
    hPstrict.mono fun p hp => observationIn_coe_of_mem x id _ (hp t)
  have hLaw : ν = P := measure_eq_of_common_markovFDD_readout ν P Z Z' hZ hZ' read
    measurable_subtype_coe hZread hZ'read (Measure.dirac x) M hFDD (hM.symm ▸ hFDD')
  rw [hLaw]
  exact A.stoppedDynkin_martingale P hRead (fun z hz => (hStanding.1 z hz).le)
    u T hCompact hDistinct hPhysical hf

#print axioms actualVandermonde_stoppedDynkin_of_continuousMarkovFDD

end ExactSolIPS
