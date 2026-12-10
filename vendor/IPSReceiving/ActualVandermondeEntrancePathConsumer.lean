import ActualVandermondePathConsumer
import CanonicalMixedEntranceConsumer
import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel

/-! Continuous positive-time paths for every weak interior start. The result
makes no claim of a continuous extension at zero: convergence of entrance
marginals alone does not establish that pathwise boundary condition. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace ExactSolIPS

/-- Exact continuous positive-time entrance laws. The typed fallback at zero
only indexes positive-time finite laws; continuity at zero is not asserted. -/
def HasContinuousStrictEntrancePaths {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) : Prop :=
  ∃ (z₀ : interiorStrictChamber I.carrier N)
    (κ : Kernel (interiorStrictChamber I.carrier N) C(ℝ≥0,Fin N → ℝ))
    (M : MarkovTransitionFamily (interiorStrictChamber I.carrier N))
    (ν : Measure C(PositiveTime,Fin N → ℝ)),
    IsMarkovKernel κ ∧ IsProbabilityMeasure ν ∧
    (∀ᵐ ω ∂ν, ∀ t : PositiveTime, strictChamber I (ω t)) ∧
    (∀ t : PositiveTime, ν.map (restrict t) =
      κ ∘ₘ ((Q.transition t.val x).map (observationIn z₀ id))) ∧
    (∀ s t (y : interiorStrictChamber I.carrier N),
      (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val) ∧
    HasEntranceFiniteDimensionalLaws ν (observe (observationIn z₀ id) z₀)
      (fun t => (Q.transition t x).map (observationIn z₀ id)) M ∧
    ∀ t : PositiveTime, ν.map (fun ω => ω t) = Q.transition t.val x

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (F s) μ}
  {I : Interval} {C : Coefficients} {L : ℕ} {c : ℝ} {E : ScalarInteriorExhaustion I.carrier c}

/-- The actual lifetime-source Vandermonde path kernel realizes every
weak-start entrance on continuous positive paths, including partial collisions. -/
theorem actualVandermonde_positiveTimeEntrancePaths {N : ℕ}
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
    (x : Fin (N+1) → ℝ) (hx : Direction.up.chamber I x) :
    HasContinuousStrictEntrancePaths Q x := by
  let D := C.atLevel L (i.val+1)
  let R := scalarRegularOfPositive I D hStanding.1
  let J := interiorStrictChamber I.carrier (N+1)
  let : IsProbabilityMeasure (Q.transition 1 x) := Q.probability 1 x hx
  obtain ⟨z,hz⟩ := (Q.positiveTimeSupport 1 one_pos x hx).exists
  let z₀ : J := ⟨z,hz.2,hz.1⟩
  let W (y : J) := ENNReal.ofReal (ExactSolIPS.vandermonde y.val)
  let eta := fellerDoobEigenvalue (vandermondeEigenvalue D (N+1))
  have hW : Measurable W := (CanonicalCommonEntrance.measurable_vandermonde_typed I (N+1)).ennreal_ofReal
  have hWpos (y : J) : 0 < W y ∧ W y < ⊤ :=
    ⟨ENNReal.ofReal_pos.mpr (ExactSolIPS.vandermonde_pos_of_strictMono y.property.1), ENNReal.ofReal_lt_top⟩
  obtain ⟨κ,hκ,M,hM,hPaths⟩ := exists_actualLifetimeDoob_positionKernel H R hNull hc hk z₀ W hW hWpos
    eta (fellerDoobEigenvalue_zero _) (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_add _)
    (CanonicalCommonEntrance.actualVandermonde_eigenfunction hStanding i H hNull hc hk)
  let : IsMarkovKernel κ := hκ
  let η (t : ℝ≥0) := (Q.transition t x).map (observationIn z₀ id)
  have hObs : Measurable (observationIn z₀ id) :=
    measurable_observationIn (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).measurableSet z₀ measurable_id
  have hη (t : ℝ≥0) (_ht : 0 < t) : IsProbabilityMeasure (η t) := by
    let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
    exact (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  have hηMap (t : ℝ≥0) (ht : 0 < t) : (η t).map Subtype.val = Q.transition t x := by
    rw [Measure.map_map measurable_subtype_coe hObs]
    calc
      (Q.transition t x).map (Subtype.val ∘ observationIn z₀ id) = (Q.transition t x).map id := by
        apply Measure.map_congr
        filter_upwards [Q.positiveTimeSupport t ht x hx] with y hy
        exact observationIn_coe_of_mem z₀ id y ⟨hy.2,hy.1⟩
      _ = _ := Measure.map_id
  have hMapped (s t : ℝ≥0) (y : J) :
      (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
    · subst t
      rw [add_zero,M.identity,Kernel.id_apply,Measure.map_dirac,
        Q.zero _ ⟨y.property.2,y.property.1.monotone⟩]
    · rw [hM,add_tsub_cancel_left]
      exact CanonicalCommonEntrance.actualVandermondeDoob_map_eq_transition hStanding i H hNull hc hk p Q hp ht y
  have hQmeas (t : ℝ≥0) : Measurable (Q.transition t) :=
    Measure.measurable_of_measurable_coe _ (Q.measurable t)
  have hCons (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) : M.kernel s t ∘ₘ η s = η t := by
    apply (MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).measurableSet).map_injective
    rw [hηMap t (hs.trans_le hst)]
    rw [Measure.map_bind (Kernel.aemeasurable _) measurable_subtype_coe.aemeasurable]
    have hElapsed (y : J) : (M.kernel s t y).map Subtype.val = Q.transition (t-s) y.val := by
      simpa only [add_tsub_cancel_of_le hst] using hMapped s (t-s) y
    change (η s).bind (fun a : J => (M.kernel s t a).map Subtype.val) = _
    rw [show (fun a : J => (M.kernel s t a).map Subtype.val) =
      (fun a : J => Q.transition (t-s) a.val) from funext hElapsed]
    rw [← Measure.bind_map measurable_subtype_coe.aemeasurable (hQmeas _).aemeasurable,hηMap s hs]
    ext A hA
    rw [Measure.bind_apply hA (hQmeas _).aemeasurable]
    exact (Q.compose s (t-s) x hx A hA).symm.trans (by rw [add_tsub_cancel_of_le hst])
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M
      (fun t => actualFellerKMDoobKernel H R hNull hc hk t (eta t) W) hM t
  let a (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have haPos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haAnti : Antitone a := by
    intro m n hmn
    dsimp [a]
    gcongr
  have haLim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ν,hν,hStrict,hRestart,hFDD⟩ := exists_entrance_of_continuous_positionKernel
    (isOpen_interiorStrictChamber I.isOpen_carrier (N+1)).isLocallyClosed z₀ κ M hShift hPaths η hη hCons
    a haAnti haPos haLim
  refine ⟨z₀,κ,M,ν,hκ,hν,?_,hRestart,hMapped,hFDD,?_⟩
  · exact hStrict.mono fun ω hω t => ⟨(hω t).2,(hω t).1⟩
  · intro t
    have hInit := (hFDD t.val t.property).initial
    simp only [add_zero] at hInit
    have hMap := congrArg (Measure.map Subtype.val) hInit
    rw [Measure.map_map measurable_subtype_coe (measurable_observe (observationIn z₀ id) hObs z₀ t.val),hηMap _ t.property] at hMap
    apply Eq.trans ?_ hMap
    apply Measure.map_congr
    filter_upwards [hStrict] with ω hω
    simpa only [Function.comp_apply,observe_pos,id_eq] using
      (observationIn_coe_of_mem z₀ id (ω t) (hω t)).symm

/-- The scalar coordinate-kernel comparison constructs one full weak-start
semigroup and actual continuous positive-time paths for every one of its
weak interior starts. No collision pattern is excluded. -/
theorem canonical_actualVandermonde_positiveTimeEntrancePaths {N : ℕ}
    (hStanding : Standing I C L) (i : Fin L)
    (H : LifetimeScalarKernelFamily (C.atLevel L (i.val+1)).a
      (C.atLevel L (i.val+1)).b E hB F hBa hind)
    (hNull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[F 0] U)
    (hc : c ∈ I.carrier) {k : ℝ} (hk : 0 < k)
    (p : ScalarTransitions I (C.atLevel L (i.val+1)))
    (hLaw : ∀ (t : ℝ≥0), 0 < t → ∀ x : I.carrier, p.coordinateKernel t x.val =
      H.kernel (scalarRegularOfPositive I (C.atLevel L (i.val+1)) hStanding.1) (x,t)) :
    ∃ Q : NoncollidingSemigroup I (C.atLevel L (i.val+1)) (N+1) p,
      ∀ x, Direction.up.chamber I x → HasContinuousStrictEntrancePaths Q x := by
  obtain ⟨Q,hQ⟩ := CanonicalMixedEntrance.canonical_noncollidingSemigroup (N := N+1)
    hStanding i H hNull hc hk p hLaw (Nat.succ_pos N)
  have hp (s : ℝ) (hs : 0 < s) (u : ℝ) (hu : u ∈ I.carrier) :
      p.density s u =ᵐ[volume.restrict I.carrier] actualLifetimeRegularDensity H
        (scalarRegularOfPositive I (C.atLevel L (i.val+1)) hStanding.1) hNull hc hk s.toNNReal u := by
    filter_upwards [ae_restrict_mem (μ := volume) I.measurableSet_carrier] with y hy
    have h := scalarDensity_eq_canonical_of_coordinateLaw p H _ hNull hc hk hLaw
      s.toNNReal (Real.toNNReal_pos.mpr hs) u y hu hy
    simpa only [Real.coe_toNNReal s hs.le] using h
  exact ⟨Q,fun x hx => actualVandermonde_positiveTimeEntrancePaths hStanding i H hNull hc hk p Q hp x hx⟩

#print axioms actualVandermonde_positiveTimeEntrancePaths
#print axioms canonical_actualVandermonde_positiveTimeEntrancePaths

end ExactSolIPS
