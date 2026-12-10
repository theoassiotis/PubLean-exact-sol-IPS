import IntrinsicReflectedClocksConsumer
import IntrinsicReflectedDriverAssemblyConsumer
import IntrinsicReflectedInputConsumer
import IntrinsicBesselEndpointConsumer

/-! Apply the checked one-sided edge laws to every realization of the
intrinsic reflected equations. -/

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

universe u

/-- The literal normalized driver follows from the dynamics,
including both signs and every weak initial ordering. -/
theorem intrinsicReflectedLampertiDriver_of_standing :
    IntrinsicReflectedLampertiDriverGoal.{u} := by
  intro Ω mΩ n J C h d x hx P hP
  let Q := P.onCompletedNullAugmentation
  let : IsProbabilityMeasure Q.law := Q.probabilityLaw
  obtain ⟨c,hc,_⟩ := h.2
  obtain ⟨S⟩ := exists_completedReflectedInput d x hx P hP
  let b (i : Fin (n+1)) := (C.atLevel (n+1) (i.val+1)).b
  let R (i : Fin (n+1)) : ScalarDiffusionRegularOn C.a (b i) J.carrier :=
    scalarRegularOfPositive J (C.atLevel (n+1) (i.val+1)) h.1
  have hA : Continuous C.a :=
    ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id)).add continuous_const
  have hB (i : Fin (n+1)) : Continuous (b i) := (continuous_const.mul continuous_id).add continuous_const
  have hNull (U : Set (NullMeasurableSpace Ω P.law)) (hU : Q.law U = 0) :
      MeasurableSet[Q.filtration 0] U := P.completedNullAugmentation_null_initial U hU
  obtain ⟨l,u,τ,hChart,hτ,hMono,hCof,hCap,hRange,hPush⟩ :=
    exists_intrinsicReflected_commonClocks (R 0).isOpen (R 0).ordConnected hc S.X x S.kL S.kU
      S.path_adapted S.path_continuous S.path_initial S.path_mem hx.1 S.lower_adapted S.upper_adapted
      S.push_continuous S.push_initial
  have hKa (i : Fin (n+1)) : StronglyAdapted Q.filtration (fun t ω => S.kL i ω t-S.kU i ω t) :=
    (S.lower_adapted i).sub (S.upper_adapted i)
  refine HasCompletedReflectedLampertiDriver.of_stopped_martingales h d x P hc S.X S.kL S.kU S.localTime
    S.path_adapted S.path_continuous S.path_mem S.push_continuous hKa S.original_localTime
    S.path_eq_original ?_ τ hτ (Eventually.of_forall fun ω => ⟨hMono ω,hCof ω⟩) ?_
  · cases d <;> exact S.push_eq_original
  · intro m
    exact intrinsicReflected_lamperti_stopped_martingales S.X S.M S.kL S.kU b hA hB R 0
      hc (hChart m).1 (hChart m).2 hNull S.path_adapted S.path_continuous
      S.martingale_adapted S.martingale_continuous S.martingale_local S.compensatedProduct_local
      S.push_continuous S.push_initial hKa S.equation (τ m) (hτ m)
      (scalarInteriorHorizon m) (scalarInteriorHorizon m) (hCap m) (hRange m) (hPush m)

/-- The exact increasing-reflection theorem, for every realization. -/
theorem theorem1_3_intrinsic : Theorem1_3.{u} :=
  theorem1_3_of_completedLampertiDrivers intrinsicReflectedLampertiDriver_of_standing

/-- The exact decreasing-reflection theorem, for every realization. -/
theorem theorem1_5_intrinsic : Theorem1_5.{u} :=
  theorem1_5_of_completedLampertiDrivers intrinsicReflectedLampertiDriver_of_standing

/-- Both BESQ identities for every reflected realization, conditional
only on identification of the supplied killed scalar transitions. -/
theorem theorem1_6_of_killedCoordinateLaw
    (hKilled : IntrinsicKilledBesselCoordinateLawGoal) : Theorem1_6.{u} :=
  theorem1_6_of_intrinsicLawComparisons intrinsicReflectedLampertiDriver_of_standing hKilled

#print axioms intrinsicReflectedLampertiDriver_of_standing
#print axioms theorem1_3_intrinsic
#print axioms theorem1_5_intrinsic
#print axioms theorem1_6_of_killedCoordinateLaw

end ExactSolIPS
