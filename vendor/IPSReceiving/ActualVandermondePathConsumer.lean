import CanonicalCommonEntranceConsumer
import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobPositionKernel
import InterlacingDiffusions.Kernel.ProcessDoobFuture

/-! An actual continuous strict-start Vandermonde path law, with the IPS transition semigroup on its original natural filtration. This establishes
its path law and Markov property; no repulsive-SDE assertion is made here. -/


open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace ExactSolIPS

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The exact strictly ordered, all-time continuous Doob law exists for the
IPS Vandermonde eigenfunction. Its transition rows are the Q whenever
the scalar density versions agree on the physical interval. -/
theorem actualVandermonde_continuousProcess {N : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val+1)).a
      (C.atLevel L (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val+1)))
    (Q : NoncollidingSemigroup I (C.atLevel L (i.val+1)) (N+1) p)
    (hp : ∀ (s : ℝ), 0 < s → ∀ u ∈ I.carrier,
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel L (i.val+1)) hStanding.1) hNull hc hk s.toNNReal u)
    (x : Fin (N+1) → ℝ) (hx : strictChamber I x) :
    ∃ P : Process C(ℝ≥0,Fin (N+1) → ℝ) (N+1),
      (∀ᵐ ω ∂P.law, (∀ t, P.path t ω = ω t) ∧ P.path 0 ω = x ∧
        ∀ t, strictChamber I (P.path t ω)) ∧ HasTransitions P Q.transition := by
  let D := C.atLevel L (i.val+1)
  let R := scalarRegularOfPositive I D hStanding.1
  let J := interiorStrictChamber I.carrier (N+1)
  let xJ : J := ⟨x,hx.2,hx.1⟩
  let W (y : J) := ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
  let η := fellerDoobEigenvalue (vandermondeEigenvalue D (N+1))
  have hW : Measurable W := (CanonicalCommonEntrance.measurable_vandermonde_typed I (N+1)).ennreal_ofReal
  have hWpos (y : J) : 0 < W y ∧ W y < ⊤ :=
    ⟨ENNReal.ofReal_pos.mpr (ExactSolIPS.vandermonde_pos_of_strictMono y.property.1), ENNReal.ofReal_lt_top⟩
  obtain ⟨ν,hν,hGood,M,hM,hFDD⟩ := exists_actualLifetimeDoob_positionLaw H R hNull hc hk xJ W hW hWpos
    η (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
    (CanonicalCommonEntrance.actualVandermonde_eigenfunction hStanding i H hNull hc hk)
  let : IsProbabilityMeasure ν := hν
  let Y (t : ℝ≥0) (ω : C(ℝ≥0,Fin (N+1) → ℝ)) : J := observationIn xJ id (ω t)
  have hY (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    ((measurable_observationIn (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).measurableSet
      xJ measurable_id).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  let G := Filtration.natural Y hY
  have hYa := Filtration.stronglyAdapted_natural hY
  let P : Process C(ℝ≥0,Fin (N+1) → ℝ) (N+1) :=
    { law := ν
      probabilityLaw := hν
      filtration := G
      path := fun t ω => (Y t ω).val
      adapted := fun t => continuous_subtype_val.comp_stronglyMeasurable (hYa t)
      continuous := by
        filter_upwards [hGood] with ω hω
        have hEq : (fun t => (Y t ω).val) = ω := by
          funext t
          exact observationIn_coe_of_mem xJ id _ (hω t)
        rw [hEq]
        exact ω.continuous }
  have hInitial : ∀ᵐ ω ∂ν, Y 0 ω = xJ := by
    have hInit : ν.map (Y 0) = Measure.dirac xJ := hFDD.initial
    apply (ae_map_iff (hY 0).aemeasurable (measurableSet_singleton xJ)).mp
    rw [hInit]
    exact ae_eq_dirac id
  have hNat := hasNaturalMarkovProperty_of_markovFDD ν (Measure.dirac xJ) M Y hY hFDD
  have hMapped (s t : ℝ≥0) (y : J) :
      Measure.map Subtype.val (M.kernel s (s+t) y) = Q.transition t y.val := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
    · subst t
      rw [add_zero,M.identity,Kernel.id_apply,Measure.map_dirac,
        Q.zero _ ⟨y.property.2,y.property.1.monotone⟩]
    · rw [hM s (s+t),add_tsub_cancel_left]
      exact CanonicalCommonEntrance.actualVandermondeDoob_map_eq_transition hStanding i H hNull hc hk p Q hp ht y
  refine ⟨P,?_,?_⟩
  · filter_upwards [hGood,hInitial] with ω hω h₀
    refine ⟨fun t => observationIn_coe_of_mem xJ id _ (hω t),congrArg Subtype.val h₀,fun t => ?_⟩
    exact ⟨(Y t ω).property.2,(Y t ω).property.1⟩
  · intro s t A hA
    let f (y : J) := A.indicator (fun _ => (1 : ℝ)) y.val
    have hf : Measurable f := (measurable_const.indicator hA).comp measurable_subtype_coe
    have hfBound (y : J) : ‖f y‖ ≤ (1 : ℝ≥0) := by
      by_cases hy : y.val ∈ A <;> simp [f,hy]
    have hCond := hNat s (s+t) (le_add_of_nonneg_right t.coe_nonneg) f hf 1 hfBound
    refine hCond.trans (Eventually.of_forall fun ω => ?_)
    change (∫ y, (A.indicator (fun _ => (1 : ℝ))) y.val ∂M.kernel s (s+t) (Y s ω)) = _
    have hSet : MeasurableSet (Subtype.val ⁻¹' A : Set J) := hA.preimage measurable_subtype_coe
    change (∫ y, (Subtype.val ⁻¹' A).indicator (fun _ => (1 : ℝ)) y ∂M.kernel s (s+t) (Y s ω)) = _
    rw [integral_indicator_const (1 : ℝ) hSet,smul_eq_mul,mul_one]
    have hEval := congrArg (fun m : Measure (Fin (N+1) → ℝ) => (m A).toReal) (hMapped s t (Y s ω))
    rw [Measure.map_apply measurable_subtype_coe hA] at hEval
    exact hEval

#print axioms actualVandermonde_continuousProcess

end ExactSolIPS
