import ActualVandermondeEntrancePathConsumer
import PositiveTimeDoobMartingaleConsumer
import PositiveTimeMaximalConsumer
import ExactSolIPS.CharacteristicMomentSpan
import ExactSolIPS.DoobEntranceReadout
import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero

open Set Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open LaguerreGeneral.Internal
open scoped NNReal BigOperators Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace ExactSolIPS

/-- A continuous realization of the whole weak-start path law. The
positive-time Markov FDD are retained together with the pathwise entrance. -/
def HasContinuousVandermondeEntranceAtZero {I : Interval} {C : Coefficients} {N : ℕ}
    {p : ScalarTransitions I C} (Q : NoncollidingSemigroup I C N p) (x : Fin N → ℝ) : Prop :=
  ∃ (ν : Measure C(ℝ≥0,Fin N → ℝ)), IsProbabilityMeasure ν ∧
    (∀ᵐ ω ∂ν, ω 0 = x ∧ ∀ t > 0, strictChamber I (ω t)) ∧
    (∀ t, ν.map (fun ω => ω t) = Q.transition t x) ∧
    ∃ (z₀ : interiorStrictChamber I.carrier N)
      (M : MarkovTransitionFamily (interiorStrictChamber I.carrier N)),
      (∀ s t (y : interiorStrictChamber I.carrier N),
        (M.kernel s (s+t) y).map Subtype.val = Q.transition t y.val) ∧
      HasEntranceFiniteDimensionalLaws (ν.map puncture) (observe (observationIn z₀ id) z₀)
        (fun t => (Q.transition t x).map (observationIn z₀ id)) M

/-- Continuous positive-time Doob paths have the required almost-sure
initial limit, including mixed collisions. Use bounded-horizon backward
characteristic-polynomial martingales and a continuous invertible family
of coefficient readouts near a small terminal time. -/
theorem HasContinuousStrictEntrancePaths.attachZero
    {I : Interval} {C : Coefficients} {N : ℕ} {p : ScalarTransitions I C}
    {Q : NoncollidingSemigroup I C N p} {x : Fin N → ℝ}
    (hPaths : HasContinuousStrictEntrancePaths Q x) (hx : Direction.up.chamber I x)
    (hL1 : ScalarStartDerivativeLocalL1 p) (hMoment : PolynomialDensityAgreement I C p)
    (hN : 0 < N)
    (hKM : ∀ (t : ℝ), 0 < t → ∀ z : Fin N → ℝ, strictChamber I z →
      0 ≤ᵐ[chamberLebesgue I N] scalarTransitionDeterminant p.density t z) :
    HasContinuousVandermondeEntranceAtZero Q x := by
  classical
  let J := interiorStrictChamber I.carrier N
  let PosPath := C(PositiveTime,Fin N → ℝ)
  let FullPath := C(ℝ≥0,Fin N → ℝ)
  obtain ⟨z₀,κ,M,ν,hκ,hν,hStrict,hTail,hKernel,hFDD,hMarg⟩ := hPaths
  let : IsProbabilityMeasure ν := hν
  let X := observe (observationIn z₀ id) z₀
  have hObs : Measurable (observationIn z₀ id) :=
    measurable_observationIn (isOpen_interiorStrictChamber I.isOpen_carrier N).measurableSet z₀ measurable_id
  have hXm (s : ℝ≥0) : StronglyMeasurable (X s) :=
    (measurable_observe _ hObs z₀ s).stronglyMeasurable
  have hEta (t : ℝ≥0) (ht : 0 < t) :
      IsProbabilityMeasure ((Q.transition t x).map (observationIn z₀ id)) := by
    let : IsProbabilityMeasure (Q.transition t x) := Q.probability t x hx
    exact (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  have hRead : ∀ᵐ ω ∂ν, ∀ s : PositiveTime, (X s.val ω).val = ω s :=
    hStrict.mono fun ω hω s => by
      rw [show X s.val ω = observationIn z₀ id (ω s) from observe_pos _ _ _ _]
      exact observationIn_coe_of_mem z₀ id (ω s) ⟨(hω s).2,(hω s).1⟩
  let r (k : Fin (N+1)) := (k.val : ℝ)
  have hR : Function.Injective r := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨A,hA,_,hInv,hSpan⟩ := Q.exists_eventually_invertible_characteristicMoment_family hMoment hKM r hR
  obtain ⟨δ,hδ,hδInv⟩ := Metric.mem_nhds_iff.mp hInv
  let T : ℝ≥0 := (δ/2).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (by positivity)
  have hAT : (A (T:ℝ)).det ≠ 0 := hδInv (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,Real.coe_toNNReal _ (by positivity),abs_of_pos (by positivity)]
    linarith)
  let B (s : ℝ≥0) := A (((T-min s T : ℝ≥0) : ℝ))
  have hB : Continuous B := by
    unfold B
    apply hA.comp
    fun_prop
  have hB0 : B 0 = A (T:ℝ) := by simp [B]
  let clip (s : PositiveTime) : PositiveTime := ⟨min s.val T,lt_min s.property hT⟩
  have hClip : Continuous clip := (continuous_subtype_val.min continuous_const).subtype_mk _
  let f (k : Fin (N+1)) (z : J) := ∏ j : Fin N, (r k-z.val j)
  have hfC (k : Fin (N+1)) : Continuous (f k) := by
    have hC : Continuous (fun y : Fin N → ℝ => ∏ j, (r k-y j)) := by fun_prop
    exact hC.comp continuous_subtype_val
  have hfM (k : Fin (N+1)) := (hfC k).stronglyMeasurable
  have hInt (k : Fin (N+1)) : Integrable (fun ω => f k (X T ω)) ν := by
    let q : Polynomial ℝ := Polynomial.C (r k) - Polynomial.X
    have hi := ((Q.timeContinuous_productPolynomialMoment hL1 hMoment hN hKM x hx q).choose_spec.2.2 T).1
    have hm (y : Fin N → ℝ) : (∏ j : Fin N, q.eval (y j)) = ∏ j : Fin N, (r k-y j) := by simp [q]
    simp_rw [hm] at hi
    rw [← hMarg ⟨T,hT⟩, integrable_map_measure] at hi
    · apply hi.congr
      filter_upwards [hRead] with ω hω
      simp only [f,hω ⟨T,hT⟩,Function.comp_def]
    · exact (show Continuous (fun y : Fin N → ℝ => ∏ j, (r k-y j)) by fun_prop).aestronglyMeasurable
    · exact (ContinuousMap.measurable_eval (⟨T,hT⟩ : PositiveTime)).aemeasurable
  let U (k : Fin (N+1)) (s : PositiveTime) (ω : PosPath) :=
    ∫ y, f k y ∂M.kernel (clip s).val T (X (clip s).val ω)
  have hMart (k : Fin (N+1)) :
      Martingale (U k) (positiveEntranceFiltration X (fun t => (hXm t).measurable)) ν :=
    entranceFiniteDimensionalLaws_backwardKernelMartingale ν X hXm M _ hEta hFDD hT (hfM k) (hInt k)
  have hUEq : ∀ᵐ ω ∂ν, ∀ k s, U k s ω =
      (B s.val *ᵥ particleRootCoordinates (ω (clip s))) k := by
    filter_upwards [hRead] with ω hω k s
    let v := clip s
    have hle : v.val ≤ T := min_le_right _ _
    have hKe := hKernel v.val (T-v.val) (X v.val ω)
    rw [add_tsub_cancel_of_le hle] at hKe
    have he := (hSpan (T-v.val) (ω v) (by
      have hz := (X v.val ω).property
      rw [hω v] at hz
      exact ⟨hz.2,hz.1⟩) k).2
    change (∫ y, f k y ∂M.kernel v.val T (X v.val ω)) =
      ∑ j : Fin (N+1), B s.val k j * particleRootCoordinates (ω v) j
    rw [← he, ← hω v, ← hKe, integral_map measurable_subtype_coe.aemeasurable]
    exact (show Continuous (fun y : Fin N → ℝ => ∏ j, (r k-y j)) by fun_prop).aestronglyMeasurable
  have hContU (k : Fin (N+1)) : ∀ᵐ ω ∂ν, Continuous (fun s => U k s ω) := by
    filter_upwards [hUEq] with ω hω
    have heq : (fun s => U k s ω) = fun s =>
        (B s.val *ᵥ particleRootCoordinates (ω (clip s))) k := funext (hω k)
    rw [heq]
    have hB' : Continuous (fun s : PositiveTime => B s.val) :=
      hB.comp continuous_subtype_val
    have hc := (continuous_particleRootCoordinates N).comp (ω.continuous.comp hClip)
    simp only [mulVec, dotProduct]
    fun_prop
  have hTime : Tendsto (Subtype.val : PositiveTime → ℝ≥0) zeroGerm (𝓝 0) :=
    Filter.map_comap_le
  have hEarly : ∀ᶠ s : PositiveTime in zeroGerm, s.val < T :=
    hTime.eventually (Iio_mem_nhds hT)
  let c (k : Fin (N+1)) := (B 0 *ᵥ particleRootCoordinates x) k
  have hMean (k : Fin (N+1)) :
      Tendsto (fun s : PositiveTime => ∫ ω, |U k s ω-c k| ∂ν) zeroGerm (𝓝 0) := by
    have ht := Q.linearRootReadout_absMoment_zero hL1 hMoment hN hKM x hx
      (fun t => B t k) ((continuous_apply k).comp hB).continuousAt
    apply (ht.comp hTime).congr'
    filter_upwards [hEarly] with s hs
    have heq : clip s = s := Subtype.ext (min_eq_left hs.le)
    change (∫ y, |(B s.val *ᵥ particleRootCoordinates y) k-c k| ∂Q.transition s.val x) = _
    rw [← hMarg s, integral_map (ContinuousMap.measurable_eval s).aemeasurable]
    · apply integral_congr_ae
      filter_upwards [hUEq] with ω hω
      rw [hω k s,heq]
    · have hh : Continuous (fun y : Fin N → ℝ => |(B s.val *ᵥ particleRootCoordinates y) k-c k|) := by
        have hc := continuous_particleRootCoordinates N
        simp only [mulVec,dotProduct]
        fun_prop
      exact hh.aestronglyMeasurable
  have hMLim (k : Fin (N+1)) : ∀ᵐ ω ∂ν,
      Tendsto (fun s => U k s ω) zeroGerm (𝓝 (c k)) :=
    ExactSolIPS.Martingale.ae_tendsto_zeroGerm_of_integral_abs_sub
      (hMart k) (c k) (hContU k) (hMean k)
  have hLim : ∀ᵐ (ω : PosPath) ∂ν, Tendsto (fun s : PositiveTime => ω s) zeroGerm (𝓝 x) := by
    filter_upwards [ae_all_iff.mpr hMLim,hUEq,hStrict] with ω hω hUω hSω
    have hReadout : Tendsto (fun s : PositiveTime => B s.val *ᵥ particleRootCoordinates (ω s))
        zeroGerm (𝓝 (B 0 *ᵥ particleRootCoordinates x)) := by
      apply tendsto_pi_nhds.mpr
      intro k
      apply (hω k).congr'
      filter_upwards [hEarly] with s hs
      rw [hUω k s,show clip s = s from Subtype.ext (min_eq_left hs.le)]
    exact tendsto_ordered_row_of_rootReadout x hx.2 ω
      (Eventually.of_forall fun s => (hSω s).2.monotone) (fun s => B s.val)
      (B 0) (hB0 ▸ hAT) (hB.continuousAt.tendsto.comp hTime) hReadout
  obtain ⟨attach,hAttach,hStart,hPunct⟩ := exists_measurable_attach_zero ν (fun _ => x)
    measurable_const hLim
  let μ := ν.map attach
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hAttach.aemeasurable).mpr hν
  have hPunctLaw : μ.map puncture = ν := by
    rw [Measure.map_map measurable_puncture hAttach]
    exact (Measure.map_congr hPunct).trans Measure.map_id
  have hOpen : IsOpen {z : Fin N → ℝ | strictChamber I z} := isOpen_strictChamber I N
  have hPathMeas : MeasurableSet {ω : FullPath | ∀ t > 0, strictChamber I (ω t)} := by
    have he : {ω : FullPath | ∀ t > 0, strictChamber I (ω t)} =
        ⋂ m : ℕ, ⋂ n : ℕ, {ω : FullPath | MapsTo ω (Icc (((m : ℝ≥0)+1)⁻¹) n)
          {z | strictChamber I z}} := by
      ext ω
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · intro hh m n t ht
        exact hh t (lt_of_lt_of_le (by positivity) ht.1)
      · intro hh t ht
        obtain ⟨m,hm⟩ := exists_nat_ge t⁻¹
        obtain ⟨n,hn⟩ := exists_nat_ge t
        have hp : (0:ℝ≥0) < m+1 := by positivity
        have hl : (((m : ℝ≥0)+1)⁻¹) ≤ t :=
          (inv_le_comm₀ hp ht).mpr (hm.trans (le_add_of_nonneg_right zero_le_one))
        exact hh m n ⟨hl,hn⟩
    rw [he]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hOpen).measurableSet
  refine ⟨μ,hμ,?_,?_,z₀,M,hKernel,?_⟩
  · have hMeasBy : MeasurableSet {ω : FullPath | ω 0 = x ∧
        ∀ t > 0, strictChamber I (ω t)} :=
      ((ContinuousMap.measurable_eval (0:ℝ≥0)) (measurableSet_singleton x)).inter hPathMeas
    apply (ae_map_iff hAttach.aemeasurable hMeasBy).mpr
    filter_upwards [hPunct,hStrict] with ω hω hSω
    refine ⟨hStart ω,fun t ht => ?_⟩
    exact (congrArg (fun p : PosPath => p ⟨t,ht⟩) hω).symm ▸ hSω ⟨t,ht⟩
  · intro t
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hAttach]
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with he | ht
    · subst t
      simp only [Function.comp_def,hStart]
      rw [Measure.map_const, measure_univ, one_smul,Q.zero x hx]
    · refine (Measure.map_congr ?_).trans (hMarg ⟨t,ht⟩)
      filter_upwards [hPunct] with ω hω
      exact congrArg (fun p : PosPath => p ⟨t,ht⟩) hω
  · rwa [hPunctLaw]

#print axioms HasContinuousStrictEntrancePaths.attachZero

end ExactSolIPS
