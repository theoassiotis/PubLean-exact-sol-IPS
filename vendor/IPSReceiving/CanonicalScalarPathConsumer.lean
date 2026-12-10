import ActualScalarTransitionsConsumer
import LocalMartingaleTransportConsumer

/-! Canonical continuous-path realization of the actual scalar process. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExactSolIPS

attribute [local instance] Process.probabilityLaw

/-- A continuous-path version with a fixed continuous zero path on the null
exceptional event. All positive-probability trajectories retain every time. -/
def Process.scalarPathVersion {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) (ω : Ω) : ScalarSample := by
  classical
  exact if h : Continuous (fun t => P.path t ω) then ⟨fun t => P.path t ω,h⟩ else 0

theorem Process.scalarPathVersion_eq_ae {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) :
    ∀ᵐ ω ∂P.law, ∀ t, P.scalarPathVersion ω t = P.path t ω := by
  filter_upwards [P.continuous] with ω h t
  simp [Process.scalarPathVersion,h]

theorem Process.scalarPathVersion_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A) :
    Measurable P.scalarPathVersion := by
  classical
  let Good := {ω | Continuous (fun t => P.path t ω)}
  have hGood : MeasurableSet Good := by
    have hN : P.law Goodᶜ = 0 := ae_iff.mp P.continuous
    simpa only [compl_compl] using (P.filtration.le 0 _ (hNull _ hN)).compl
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun ω => P.scalarPathVersion ω t) = Good.piecewise (P.path t) (fun _ => 0) := by
    funext ω
    by_cases h : ω ∈ Good
    · simp only [Set.piecewise,ite_eq_left h]
      simp [Process.scalarPathVersion,show Continuous (fun t => P.path t ω) from h]
    · simp only [Set.piecewise,ite_eq_right h]
      simp [Process.scalarPathVersion,show ¬Continuous (fun t => P.path t ω) from h]
  rw [he]
  exact ((P.adapted t).mono (P.filtration.le t)).measurable.piecewise hGood measurable_const

/-- The raw canonical evaluation process; its natural filtration is selected
in `canonicalScalarProcess`. -/
private def Process.rawCanonicalScalarProcess {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) :
    Process ScalarSample 1 where
  law := P.law.map P.scalarPathVersion
  probabilityLaw := inferInstance
  filtration := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ScalarSample) le_rfl
  path t z := z t
  adapted t := (ContinuousMap.measurable_eval t).stronglyMeasurable
  continuous := Eventually.of_forall fun z => z.continuous

/-- The same trajectory law on the continuous scalar-path sample
space, equipped with its natural filtration. -/
def Process.canonicalScalarProcess {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1) :
    Process ScalarSample 1 :=
  { P.rawCanonicalScalarProcess with
    filtration := P.rawCanonicalScalarProcess.naturalFiltration
    adapted := P.rawCanonicalScalarProcess.naturalFiltration_stronglyAdapted }

/-- The canonical natural past pulls back into the original filtration,
including the null exceptional paths at time zero. -/
theorem Process.scalarPathVersion_past_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A) (t : ℝ≥0) :
    @Measurable Ω ScalarSample (P.filtration t) (P.canonicalScalarProcess.filtration t) P.scalarPathVersion := by
  classical
  let Good := {ω | Continuous (fun t => P.path t ω)}
  have hGood : MeasurableSet[P.filtration t] Good := by
    have hN : P.law Goodᶜ = 0 := ae_iff.mp P.continuous
    simpa only [compl_compl] using (P.filtration.mono bot_le _ (hNull _ hN)).compl
  change @Measurable Ω ScalarSample (P.filtration t) (P.rawCanonicalScalarProcess.naturalFiltration t) P.scalarPathVersion
  rw [Process.naturalFiltration,Filtration.natural_eq_comap]
  apply measurable_iff_comap_le.mpr
  rw [MeasurableSpace.comap_comp]
  apply measurable_iff_comap_le.mp
  change @Measurable Ω (Iic t → Fin 1 → ℝ) (P.filtration t) _ (fun ω s => P.scalarPathVersion ω s.val)
  apply @Measurable.of_eval Ω (Iic t) (fun _ => Fin 1 → ℝ) (P.filtration t) (fun _ => inferInstance)
  intro s
  change Measurable[P.filtration t] (fun ω => P.scalarPathVersion ω s.val)
  have he : (fun ω => P.scalarPathVersion ω s.val) = Good.piecewise (P.path s.val) (fun _ => 0) := by
    funext ω
    by_cases h : ω ∈ Good
    · simp only [Set.piecewise,ite_eq_left h]
      simp [Process.scalarPathVersion,show Continuous (fun t => P.path t ω) from h]
    · simp only [Set.piecewise,ite_eq_right h]
      simp [Process.scalarPathVersion,show ¬Continuous (fun t => P.path t ω) from h]
  rw [he]
  exact (((P.adapted s.val).mono (P.filtration.mono s.property)).measurable).piecewise hGood measurable_const

/-- Whole product-measurable trajectory law is retained by canonicalization. -/
theorem Process.canonicalScalarProcess_trajectoryLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Process Ω 1)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A) :
    P.canonicalScalarProcess.law.map P.canonicalScalarProcess.trajectory = P.law.map P.trajectory := by
  unfold Process.canonicalScalarProcess Process.rawCanonicalScalarProcess
  change (P.law.map P.scalarPathVersion).map P.canonicalScalarProcess.trajectory = _
  rw [Measure.map_map P.canonicalScalarProcess.measurable_trajectory (P.scalarPathVersion_measurable hNull)]
  apply Measure.map_congr
  filter_upwards [P.scalarPathVersion_eq_ae] with ω h
  exact funext h

set_option maxHeartbeats 1200000 in
/-- Deterministic-time Markov laws pass to the canonical natural filtration
under the exact continuous-path sample map. -/
theorem Process.canonicalScalarProcess_hasTransitions
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Process Ω 1)
    (hNull : ∀ A : Set Ω, P.law A = 0 → MeasurableSet[P.filtration 0] A)
    (K : ℝ≥0 → Kernel (Fin 1 → ℝ) (Fin 1 → ℝ))
    (hMass : ∀ t z, K t z univ ≤ 1)
    (hMarkov : HasTransitions P (fun t z => K t z)) :
    HasTransitions P.canonicalScalarProcess (fun t z => K t z) := by
  let Q := P.canonicalScalarProcess
  let f := P.scalarPathVersion
  have hf := P.scalarPathVersion_measurable hNull
  have hPast := P.scalarPathVersion_past_measurable hNull
  intro s t A hA
  let g : ScalarSample → ℝ := fun z => (K t (Q.path s z) A).toReal
  have hGa : StronglyMeasurable[Q.filtration s] g :=
    (((K t).measurable_coe hA).comp (Q.adapted s).measurable).ennreal_toReal.stronglyMeasurable
  have hBound (z : ScalarSample) : ‖g z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (by norm_num) ((measure_mono (subset_univ A)).trans (hMass t _))).trans_eq (by norm_num)
  have hInt : Integrable g Q.law := (integrable_const (1:ℝ)).mono'
    (hGa.mono (Q.filtration.le s)).aestronglyMeasurable (Eventually.of_forall hBound)
  have hFuture : Integrable (fun z => A.indicator (fun _ => (1:ℝ)) (Q.path (s+t) z)) Q.law := by
    have he : (fun z => A.indicator (fun _ => (1:ℝ)) (Q.path (s+t) z)) =
        (Q.path (s+t) ⁻¹' A).indicator (fun _ => (1:ℝ)) := by funext z; rfl
    rw [he]
    exact (integrable_const _).indicator (((Q.adapted (s+t)).mono (Q.filtration.le (s+t))).measurable hA)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (Q.filtration.le s) hFuture
    (fun _ _ _ => hInt.integrableOn) ?_ hGa.aestronglyMeasurable).symm
  intro U hU _
  have hUm : MeasurableSet U := Q.filtration.le s _ hU
  have hPre : MeasurableSet[P.filtration s] (f ⁻¹' U) := hPast s hU
  have hPreM : MeasurableSet (f ⁻¹' U) := P.filtration.le s _ hPre
  change (∫ z in U, g z ∂P.law.map f) = ∫ z in U, A.indicator (fun _ => (1:ℝ)) (Q.path (s+t) z) ∂P.law.map f
  have hFm : StronglyMeasurable (fun z => A.indicator (fun _ => (1:ℝ)) (Q.path (s+t) z)) :=
    ((measurable_const.indicator hA).comp ((Q.adapted (s+t)).mono (Q.filtration.le (s+t))).measurable).stronglyMeasurable
  rw [setIntegral_map hUm (hGa.mono (Q.filtration.le s)).aestronglyMeasurable hf.aemeasurable,
    setIntegral_map hUm hFm.aestronglyMeasurable hf.aemeasurable]
  have hPull (u : ℝ≥0) : ∀ᵐ ω ∂P.law, Q.path u (f ω) = P.path u ω :=
    P.scalarPathVersion_eq_ae.mono fun _ h => h u
  calc
    (∫ ω in f ⁻¹' U, g (f ω) ∂P.law) = ∫ ω in f ⁻¹' U, (K t (P.path s ω) A).toReal ∂P.law := by
      apply setIntegral_congr_ae hPreM
      filter_upwards [hPull s] with ω h _
      change (K t (Q.path s (f ω)) A).toReal = _
      rw [h]
    _ = ∫ ω in f ⁻¹' U, condExp (P.filtration s) P.law
        (fun ω => A.indicator (fun _ => (1:ℝ)) (P.path (s+t) ω)) ω ∂P.law := by
      apply setIntegral_congr_ae hPreM
      filter_upwards [hMarkov s t A hA] with ω h _
      exact h.symm
    _ = ∫ ω in f ⁻¹' U, A.indicator (fun _ => (1:ℝ)) (P.path (s+t) ω) ∂P.law := by
      apply setIntegral_condExp (P.filtration.le s) _ hPre
      have he : (fun ω => A.indicator (fun _ => (1:ℝ)) (P.path (s+t) ω)) =
          (P.path (s+t) ⁻¹' A).indicator (fun _ => (1:ℝ)) := by funext ω; rfl
      rw [he]
      exact (integrable_const _).indicator (((P.adapted (s+t)).mono (P.filtration.le (s+t))).measurable hA)
    _ = ∫ ω in f ⁻¹' U, A.indicator (fun _ => (1:ℝ)) (Q.path (s+t) (f ω)) ∂P.law := by
      apply setIntegral_congr_ae hPreM
      filter_upwards [hPull (s+t)] with ω h _
      rw [h]

#print axioms Process.canonicalScalarProcess_hasTransitions
#print axioms Process.scalarPathVersion_measurable
#print axioms Process.scalarPathVersion_past_measurable
#print axioms Process.canonicalScalarProcess_trajectoryLaw

end ExactSolIPS
