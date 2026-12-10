import AbsorbedBesselDynamicsConsumer
import CanonicalScalarDynamicsConsumer
import ExactSolIPS.BesselBoundary

/-! Real absorbed BESQ trajectories on the exact receiving sample space. -/

open Set Filter MeasureTheory ProbabilityTheory
open ExactSolIPS InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ENNReal Topology Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

private def absorbedBesselDrift (δ y : ℝ) : ℝ := if 0 < y then δ else 0

private theorem absorbedBesselDrift_measurable (δ : ℝ) : Measurable (absorbedBesselDrift δ) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private def canonicalBesselDriftPrimitive (δ : ℝ) (t : ℝ≥0) (z : ScalarSample) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), absorbedBesselDrift δ (z r.toNNReal 0)

private theorem canonicalBesselDriftPrimitive_adapted {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1) (δ : ℝ) :
    StronglyAdapted P.canonicalScalarProcess.filtration (canonicalBesselDriftPrimitive δ) := by
  intro t
  let Q := P.canonicalScalarProcess
  let T : ℝ → Iic t := fun r => ⟨min r.toNNReal t, mem_Iic.mpr (min_le_right _ _)⟩
  have hT : Measurable T := (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk
  have hProg := Q.adapted.isStronglyProgressive_of_continuous (fun z => z.continuous) t
  have hM : @Measurable (ℝ × ScalarSample) ℝ
      ((inferInstance : MeasurableSpace ℝ).prod (Q.filtration t)) _
      (fun p => absorbedBesselDrift δ (Q.path (T p.1) p.2 0)) := by
    have hEval := (measurable_pi_apply (0 : Fin 1)).comp hProg.measurable
    exact ((absorbedBesselDrift_measurable δ).comp hEval).comp (hT.comp measurable_fst |>.prodMk measurable_snd)
  have hI : StronglyMeasurable[Q.filtration t] (fun z =>
      ∫ r in Ioc (0 : ℝ) (t : ℝ), absorbedBesselDrift δ (Q.path (T r) z 0)) := by
    let : MeasurableSpace ScalarSample := Q.filtration t
    exact hM.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t))
  change StronglyMeasurable[Q.filtration t] (canonicalBesselDriftPrimitive δ t)
  convert hI using 1
  funext z
  rw [canonicalBesselDriftPrimitive, intervalIntegral.integral_of_le t.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  change _ = absorbedBesselDrift δ (z (min r.toNNReal t) 0)
  rw [min_eq_left hrt]

private theorem canonicalBesselDrift_intervalIntegrable (δ : ℝ) (z : ScalarSample) (u v : ℝ) :
    IntervalIntegrable (fun r => absorbedBesselDrift δ (z r.toNNReal 0)) volume u v := by
  have hMeas := (absorbedBesselDrift_measurable δ).comp
    (((continuous_apply 0).comp z.continuous).comp continuous_real_toNNReal).measurable
  apply (intervalIntegrable_const (c := δ)).mono_fun hMeas.aestronglyMeasurable
  exact Eventually.of_forall fun r => by
    change ‖if 0 < z r.toNNReal 0 then δ else 0‖ ≤ ‖δ‖
    by_cases hr : 0 < z r.toNNReal 0 <;> simp [hr]

private theorem measurableSet_canonicalAbsorbedBessel (x : ℝ) :
    MeasurableSet {z : ScalarSample | z 0 0 = x ∧ (∀ t, 0 ≤ z t 0) ∧
      ∀ s t, s ≤ t → z s 0 = 0 → z t 0 = 0} := by
  have hInitial : MeasurableSet {z : ScalarSample | z 0 0 = x} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0)) measurable_const
  have hNonneg : MeasurableSet {z : ScalarSample | ∀ t : ℝ≥0, 0 ≤ z t 0} := by
    have he : {z : ScalarSample | ∀ t : ℝ≥0, 0 ≤ z t 0} =
        {z : ScalarSample | MapsTo z univ {v : Fin 1 → ℝ | 0 ≤ v 0}} := by
      ext z
      simp [MapsTo]
    rw [he]
    exact (ContinuousMap.isClosed_setOfPred_mapsTo (isClosed_le continuous_const (continuous_apply 0)) _).measurableSet
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let Good := fun r : D => {z : ScalarSample | z r.val 0 ≤ 0 ∨
    MapsTo z (Icc 0 r.val) {v : Fin 1 → ℝ | 0 < v 0}}
  have hGood (r : D) : MeasurableSet (Good r) :=
    (measurableSet_le ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval r.val))
      measurable_const).union
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
        (isOpen_lt continuous_const (continuous_apply 0))).measurableSet
  have he : {z : ScalarSample | z 0 0 = x ∧ (∀ t, 0 ≤ z t 0) ∧
      ∀ s t, s ≤ t → z s 0 = 0 → z t 0 = 0} =
      {z : ScalarSample | z 0 0 = x} ∩ {z : ScalarSample | ∀ t : ℝ≥0, 0 ≤ z t 0} ∩ ⋂ r : D, Good r := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Good]
    constructor
    · rintro ⟨h0, hn, hAbs⟩
      refine ⟨⟨h0, hn⟩, fun r => or_iff_not_imp_left.mpr ?_⟩
      intro hr s hs
      have hp : z s 0 ≠ 0 := fun he => hr (hAbs s r.val hs.2 he).le
      exact lt_of_le_of_ne (hn s) (Ne.symm hp)
    · rintro ⟨⟨h0, hn⟩, hEvery⟩
      refine ⟨h0, hn, fun s t hst hzs => ?_⟩
      by_contra hzt
      have hPos : 0 < z t 0 := lt_of_le_of_ne (hn t) (Ne.symm hzt)
      have hs : s < t := lt_of_le_of_ne hst (fun h => hzt (h ▸ hzs))
      let U := Ioi s ∩ {r : ℝ≥0 | 0 < z r 0}
      have ho : IsOpen U := isOpen_Ioi.inter (isOpen_lt continuous_const ((continuous_apply 0).comp z.continuous))
      obtain ⟨r, hrD, hr⟩ := hDense.exists_mem_open ho ⟨t, hs, hPos⟩
      have hStrict := (hEvery ⟨r, hrD⟩).resolve_left hr.2.not_ge
      have hc : 0 < z s 0 := hStrict ⟨bot_le, hr.1.le⟩
      exact hc.ne' hzs
  rw [he]
  let : Countable D := hCount.to_subtype
  exact (hInitial.inter hNonneg).inter (MeasurableSet.iInter hGood)

private theorem Process.canonicalScalarProcess_coordinateLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Process Ω 1)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A) (t : ℝ≥0) :
    Measure.map (fun z => P.canonicalScalarProcess.path t z 0) P.canonicalScalarProcess.law =
      Measure.map (fun ω => P.path t ω 0) P.law := by
  change (P.law.map P.scalarPathVersion).map (fun z : ScalarSample => z t 0) = _
  have hm : Measurable (fun z : ScalarSample => z t 0) :=
    (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t)
  rw [Measure.map_map hm (P.scalarPathVersion_measurable hNull)]
  apply Measure.map_congr
  filter_upwards [P.scalarPathVersion_eq_ae] with ω hω
  exact congrFun (hω t) 0

section BrownianFamily

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {δ x : ℝ} {E : ScalarInteriorExhaustion positiveHalfLine.carrier x}
  (S : ScalarInteriorFamily μ B hB F hBa hind (bessel δ).a (bessel δ).b E)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)

def canonicalAbsorbedBesselProcess : Process ScalarSample 1 :=
  (besselAbsorbedProcess S hNull).canonicalScalarProcess

theorem canonicalAbsorbedBesselProcess_hasDynamics :
    HasDynamics (canonicalAbsorbedBesselProcess S hNull) (bessel δ).a
      (fun i y => if 0 < y i then δ else 0) (fun _ _ _ => 0) := by
  let P := besselAbsorbedProcess S hNull
  have hD : HasDynamics P (bessel δ).a (fun _ y => absorbedBesselDrift δ (y 0)) (fun _ _ _ => 0) := by
    simpa only [absorbedBesselDrift, Fin.eq_zero] using besselAbsorbedProcess_hasDynamics S hNull
  simpa only [canonicalAbsorbedBesselProcess, absorbedBesselDrift, Fin.eq_zero] using
    P.canonicalScalarProcess_hasDynamics_of_primitive (bessel δ) (absorbedBesselDrift δ) hNull
      (canonicalBesselDriftPrimitive δ) (canonicalBesselDriftPrimitive_adapted P δ)
      (fun _ _ => rfl) (canonicalBesselDrift_intervalIntegrable δ) hD

theorem canonicalAbsorbedBesselProcess_absorbedAtZero :
    let P := canonicalAbsorbedBesselProcess S hNull
    ∀ᵐ z ∂P.law, P.path 0 z 0 = x ∧ (∀ t, 0 ≤ P.path t z 0) ∧
      ∀ s t, s ≤ t → P.path s z 0 = 0 → P.path t z 0 = 0 := by
  let P := besselAbsorbedProcess S hNull
  change ∀ᵐ z ∂μ.map P.scalarPathVersion, z 0 0 = x ∧ (∀ t, 0 ≤ z t 0) ∧
    ∀ s t, s ≤ t → z s 0 = 0 → z t 0 = 0
  apply (ae_map_iff (P.scalarPathVersion_measurable hNull).aemeasurable
    (measurableSet_canonicalAbsorbedBessel x)).2
  filter_upwards [P.scalarPathVersion_eq_ae,
    besselAbsorbedPosition_spec_ae S (fun A _ hA => hNull A hA)] with ω hPath hSpec
  have hEq (t : ℝ≥0) : P.scalarPathVersion ω t 0 = besselAbsorbedPosition S t ω :=
    congrFun (hPath t) 0
  refine ⟨(hEq 0).trans (besselAbsorbedPosition_zero S ω), ?_, ?_⟩
  · intro t
    rw [hEq t]
    by_cases ht : (t : WithTop ℝ≥0) < S.lifetime ω
    · exact (hSpec.2.1 t ht).2.le
    · exact (hSpec.2.2 t (le_of_not_gt ht)).symm.le
  · intro s t hst hs
    have hDead : S.lifetime ω ≤ (s : WithTop ℝ≥0) := by
      by_contra! hh
      exact (hSpec.2.1 s hh).2.ne' ((hEq s).symm.trans hs)
    exact (hEq t).trans (hSpec.2.2 t (hDead.trans (WithTop.coe_le_coe.mpr hst)))

theorem canonicalAbsorbedBesselProcess_coordinateLaw (t : ℝ≥0) :
    let P := canonicalAbsorbedBesselProcess S hNull
    (Measure.map (fun z => P.path t z 0) P.law).restrict (Ioi 0) =
      (S.killedLaw t).restrict (Ioi 0) := by
  dsimp only [canonicalAbsorbedBesselProcess]
  rw [Process.canonicalScalarProcess_coordinateLaw _ hNull]
  exact besselAbsorbedPosition_restrict_coordinateLaw S (fun A _ hA => hNull A hA) t

end BrownianFamily

section KernelFamily

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {F : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted F B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) μ}
  {δ c : ℝ} {E : ScalarInteriorExhaustion positiveHalfLine.carrier c}
  (H : LifetimeScalarKernelFamily (bessel δ).a (bessel δ).b E hB F hBa hind)
  (R : ScalarDiffusionRegularOn (bessel δ).a (bessel δ).b positiveHalfLine.carrier)
  (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[F 0] A)
  (hc : c ∈ positiveHalfLine.carrier) {k : ℝ} (hk : 0 < k)

private def positiveStartOr (c : positiveHalfLine.carrier) (x : ℝ) : positiveHalfLine.carrier := by
  classical
  exact if hx : x ∈ positiveHalfLine.carrier then ⟨x, hx⟩ else c

private theorem positiveStartOr_coe (c x : positiveHalfLine.carrier) :
    positiveStartOr c x.val = x := by
  simp [positiveStartOr, x.property]

set_option maxHeartbeats 1500000 in
/-- Construct every receiving killed BESQ field from the actual lifetime
family. The state at zero is retained by the path law and excluded from
its density formula. -/
def killedBesselTransitionsOfFamily : KilledBesselTransitions δ where
  density t x y := actualLifetimeRegularDensity H R hNull hc hk t.toNNReal x y
  law x := canonicalAbsorbedBesselProcess (H.interior (positiveStartOr ⟨c,hc⟩ x)) hNull
  dynamics x hx := canonicalAbsorbedBesselProcess_hasDynamics _ hNull
  absorbedAtZero x hx := by
    let z : positiveHalfLine.carrier := ⟨x, positiveHalfLine_mem_iff.mpr hx⟩
    have hz : positiveStartOr ⟨c,hc⟩ x = z := positiveStartOr_coe _ z
    rw [hz]
    exact canonicalAbsorbedBesselProcess_absorbedAtZero (H.interior z) hNull
  densityFormula t ht x hx := by
    let z : positiveHalfLine.carrier := ⟨x, positiveHalfLine_mem_iff.mpr hx⟩
    have hp := (actualLifetimeRegularDensity_properties H R hNull hc hk ht).1 z
    have hCoord := canonicalAbsorbedBesselProcess_coordinateLaw (H.interior z) hNull t
    rw [← H.kernel_apply R z t, hp.2, restrict_withDensity measurableSet_Ioi] at hCoord
    have hz : positiveStartOr ⟨c,hc⟩ x = z := positiveStartOr_coe _ z
    rw [hz]
    simpa only [Real.toNNReal_coe] using hCoord
  nonnegative t ht x hx y hy :=
    (actualLifetimeRegularDensity_properties H R hNull hc hk (Real.toNNReal_pos.mpr ht)).2.1
      ⟨x, positiveHalfLine_mem_iff.mpr hx⟩ y
  smooth t ht := by
    have ha : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (bessel δ).a := by unfold Coefficients.a; fun_prop
    have hb : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (bessel δ).b := by unfold Coefficients.b; fun_prop
    rw [← positiveHalfLine_carrier]
    change ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (actualLifetimeRegularDensity H R hNull hc hk t.toNNReal))
      (positiveHalfLine.carrier ×ˢ positiveHalfLine.carrier)
    exact actualLifetimeRegularDensity_contDiffOn_pair_of_smooth H R hNull hc hk
        ha.contDiffOn hb.contDiffOn (Real.toNNReal_pos.mpr ht)

theorem killedBesselTransitionsOfFamily_coordinateLaw (t : ℝ≥0) (x : positiveHalfLine.carrier) :
    let q := killedBesselTransitionsOfFamily H R hNull hc hk
    (Measure.map (fun z => (q.law x.val).path t z 0) (q.law x.val).law).restrict (Ioi 0) =
      (H.kernel R (x,t)).restrict (Ioi 0) := by
  let M := fun y : positiveHalfLine.carrier =>
    let P := canonicalAbsorbedBesselProcess (H.interior y) hNull
    (Measure.map (fun z => P.path t z 0) P.law).restrict (Ioi 0)
  change M (positiveStartOr ⟨c,hc⟩ x.val) = (H.kernel R (x,t)).restrict (Ioi 0)
  calc
    _ = M x := congrArg M (positiveStartOr_coe _ x)
    _ = _ := (canonicalAbsorbedBesselProcess_coordinateLaw (H.interior x) hNull t).trans
      (congrArg (fun m : Measure ℝ => m.restrict (Ioi 0)) (H.kernel_apply R x t).symm)

end KernelFamily

#print axioms canonicalAbsorbedBesselProcess_hasDynamics
#print axioms canonicalAbsorbedBesselProcess_absorbedAtZero
#print axioms canonicalAbsorbedBesselProcess_coordinateLaw
#print axioms killedBesselTransitionsOfFamily
#print axioms killedBesselTransitionsOfFamily_coordinateLaw

end ExactSolIPS
