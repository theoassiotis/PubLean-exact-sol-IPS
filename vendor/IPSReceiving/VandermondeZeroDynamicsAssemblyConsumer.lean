import VandermondeZeroDynamicsShiftedConsumer
import VandermondeZeroDynamicsLocalAlgebraConsumer

open Filter MeasureTheory ProbabilityTheory Set
open MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions
open scoped ENNReal NNReal Topology

noncomputable section

namespace ExactSolIPS

private theorem vandermondeElapsedPrimitive_eq_sub
    {Ω : Type*} (g : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω)
    (hI : ∀ v : ℝ≥0, IntervalIntegrable (fun r : ℝ => g r.toNNReal ω) volume 0 (v : ℝ)) :
    vandermondeElapsedPrimitive g s t ω =
      vandermondeTimePrimitive g (s+t) ω - vandermondeTimePrimitive g s ω :=
  (intervalIntegral.integral_interval_sub_left (hI (s+t)) (hI s)).symm

/-- Recover the intrinsic form of the weak SDE from positive
shifted stopped tests and drift integrability on the initial interval. -/
theorem vandermonde_hasDynamics_of_chart_dynkin_of_all_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (P : Process Ω N) (C : Coefficients) {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c)
    (hXc : ∀ ω, Continuous (fun t => P.path t ω))
    (hI : ∀ ω t i, P.path t ω i ∈ I)
    (hStrict : ∀ ω t, 0 < t → StrictMono (P.path t ω))
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ I) (hInit : ∀ ω, P.path 0 ω = x)
    (hDriftI : ∀ ω (i : Fin N) (t : ℝ≥0),
      IntervalIntegrable (fun r : ℝ => repulsiveDrift C i (P.path r.toNNReal ω)) volume 0 (t : ℝ))
    (hDynkin : ∀ {l u : ℝ}, l < u → Icc l u ⊆ I → (∀ i, x i ∈ Ioo l u) →
      ∀ T : ℝ≥0, HasVandermondeShiftedChartDynkin P.law P.filtration C P.path l u T) :
    HasDynamics P C.a (repulsiveDrift C) (fun _ _ _ => 0) := by
  let := P.probabilityLaw
  let X := P.path
  let β (i : Fin N) (r : ℝ≥0) (ω : Ω) := repulsiveDrift C i (X r ω)
  let A (i j : Fin N) (r : ℝ≥0) (ω : Ω) := vandermondeVarianceRate C i j (X r ω)
  let M := vandermondeCoordinateResidual X β
  let Z (i j : Fin N) (t : ℝ≥0) (ω : Ω) := M i t ω * M j t ω -
    vandermondeTimePrimitive (A i j) t ω
  have hβa (i : Fin N) : StronglyAdapted P.filtration (vandermondeTimePrimitive (β i)) :=
    vandermondeTimePrimitive_adapted
      (vandermondeState_isStronglyProgressive P.adapted hXc (measurable_repulsiveDrift C i))
  have hAa (i j : Fin N) : StronglyAdapted P.filtration (vandermondeTimePrimitive (A i j)) :=
    vandermondeTimePrimitive_adapted
      (vandermondeState_isStronglyProgressive P.adapted hXc (vandermondeVarianceRate_continuous C i j).measurable)
  have hAI (i j : Fin N) (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun r : ℝ => A i j r.toNNReal ω) volume 0 (t : ℝ) := by
    have hc : Continuous (fun r : ℝ => A i j r.toNNReal ω) :=
      (vandermondeVarianceRate_continuous C i j).comp ((hXc ω).comp continuous_real_toNNReal)
    exact hc.intervalIntegrable _ _
  have hMa (i : Fin N) : StronglyAdapted P.filtration (M i) := fun t =>
    (((continuous_apply i).comp_stronglyMeasurable (P.adapted t)).sub
      (((continuous_apply i).comp_stronglyMeasurable (P.adapted 0)).mono (P.filtration.mono bot_le))).sub
    (hβa i t)
  have hMc (i : Fin N) (ω : Ω) : Continuous (fun t => M i t ω) :=
    (((continuous_apply i).comp (hXc ω)).sub continuous_const).sub
      (vandermondeTimePrimitive_continuous (hDriftI ω i))
  have hM0 (i : Fin N) (ω : Ω) : M i 0 ω = 0 := by
    simp only [M,vandermondeCoordinateResidual,sub_self,vandermondeTimePrimitive_zero]
  have hZa (i j : Fin N) : StronglyAdapted P.filtration (Z i j) := fun t =>
    (((hMa i) t).mul ((hMa j) t)).sub (hAa i j t)
  have hZc (i j : Fin N) (ω : Ω) : Continuous (fun t => Z i j t ω) :=
    ((hMc i ω).mul (hMc j ω)).sub (vandermondeTimePrimitive_continuous (hAI i j ω))
  have hZ0 (i j : Fin N) (ω : Ω) : Z i j 0 ω = 0 := by
    simp only [Z,hM0,mul_zero,vandermondeTimePrimitive_zero,sub_self]
  have hShift (s : ℝ≥0) (hs : 0 < s) :=
    vandermonde_shifted_local_dynamics_of_chart_dynkin P.law C E X P.adapted hXc hI hStrict
      x hx hInit hDynkin s hs
  have hMe (s t : ℝ≥0) (i : Fin N) (ω : Ω) :
      vandermondeElapsedCoordinateResidual C X s i t ω = M i (s+t) ω - M i s ω := by
    change X (s+t) ω i - X s ω i - vandermondeElapsedPrimitive (β i) s t ω =
      (X (s+t) ω i - X 0 ω i - vandermondeTimePrimitive (β i) (s+t) ω) -
        (X s ω i - X 0 ω i - vandermondeTimePrimitive (β i) s ω)
    rw [vandermondeElapsedPrimitive_eq_sub (β i) s t ω (hDriftI ω i)]
    ring
  have hMShift (s : ℝ≥0) (hs : 0 < s) (i : Fin N) : IsLocalMartingale P.law
      (shiftedFiltration P.filtration s) (fun t ω => M i (s+t) ω - M i s ω) := by
    rw [← funext fun t => funext fun ω => hMe s t i ω]
    exact (hShift s hs).1 i
  have hMloc (i : Fin N) : IsLocalMartingale P.law P.filtration (M i) :=
    isLocalMartingale_of_continuous_positive_shifts (hMa i) (hMc i) (hM0 i)
      (fun s hs => hMShift s hs i)
  have hZloc (i j : Fin N) : IsLocalMartingale P.law P.filtration (Z i j) := by
    apply isLocalMartingale_of_continuous_positive_shifts (hZa i j) (hZc i j) (hZ0 i j)
    intro s hs
    let L (k : Fin N) (t : ℝ≥0) (ω : Ω) := M k (s+t) ω - M k s ω
    let Q (t : ℝ≥0) (ω : Ω) := L i t ω * L j t ω - vandermondeElapsedPrimitive (A i j) s t ω
    have hQ : IsLocalMartingale P.law (shiftedFiltration P.filtration s) Q := by
      have he : Q = fun t ω => vandermondeElapsedCoordinateResidual C X s i t ω *
          vandermondeElapsedCoordinateResidual C X s j t ω -
            vandermondeElapsedPrimitive (A i j) s t ω := by
        funext t ω
        simp only [Q,L,hMe]
      rw [he]
      exact (hShift s hs).2 i j
    have hLc (k : Fin N) (ω : Ω) : Continuous (fun t => L k t ω) :=
      ((hMc k ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hAe (ω : Ω) (t : ℝ≥0) : vandermondeElapsedPrimitive (A i j) s t ω =
        vandermondeTimePrimitive (A i j) (s+t) ω - vandermondeTimePrimitive (A i j) s ω :=
      vandermondeElapsedPrimitive_eq_sub (A i j) s t ω (hAI i j ω)
    have hQc (ω : Ω) : Continuous (fun t => Q t ω) := by
      simp only [Q,hAe]
      exact ((hLc i ω).mul (hLc j ω)).sub
        (((vandermondeTimePrimitive_continuous (hAI i j ω)).comp (continuous_const.add continuous_id)).sub continuous_const)
    have hAt0 (k : Fin N) : StronglyMeasurable[(shiftedFiltration P.filtration s) 0] (M k s) := by
      change StronglyMeasurable[P.filtration (s+0)] (M k s)
      rw [add_zero]
      exact hMa k s
    have hL0 (k : Fin N) (ω : Ω) : L k 0 ω = 0 := by simp only [L,add_zero,sub_self]
    have hU := isLocalMartingale_mul_initial_of_zero (hMShift s hs j) (hL0 j) (hAt0 i)
    have hV := isLocalMartingale_mul_initial_of_zero (hMShift s hs i) (hL0 i) (hAt0 j)
    have hUc (ω : Ω) : Continuous (fun t => M i s ω * L j t ω) :=
      continuous_const.mul (hLc j ω)
    have hVc (ω : Ω) : Continuous (fun t => M j s ω * L i t ω) :=
      continuous_const.mul (hLc i ω)
    have hSum := isLocalMartingale_add_of_continuous
      (isLocalMartingale_add_of_continuous hQ hU hQc hUc) hV
        (fun ω => (hQc ω).add (hUc ω)) hVc
    convert hSum using 1
    funext t ω
    simp only [Z,Q,L,hAe]
    ring
  refine ⟨M,fun i => ⟨hMa i,hMloc i⟩,Eventually.of_forall fun ω i =>
    ⟨hM0 i ω,hMc i ω,fun t => ⟨hDriftI ω i t,?_⟩⟩,?_⟩
  · change X t ω i = X 0 ω i + M i t ω + vandermondeTimePrimitive (β i) t ω + 0
    dsimp only [M,vandermondeCoordinateResidual]
    ring
  · intro i j
    have he : (fun t ω => M i t ω * M j t ω -
        if i = j then (∫ r in (0 : ℝ)..(t : ℝ), 2 * C.a (P.path r.toNNReal ω i)) else 0) = Z i j := by
      funext t ω
      by_cases hij : i = j <;> simp [Z,A,X,vandermondeTimePrimitive,vandermondeVarianceRate,hij]
    rw [he]
    exact hZloc i j

#print axioms vandermonde_hasDynamics_of_chart_dynkin_of_all_paths

end ExactSolIPS
