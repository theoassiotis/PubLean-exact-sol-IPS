module

public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel

/-! Close the finite original scalar prefix at every horizon after
nonarrival at the opposite endpoint. The actual physical push is retained. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {ξ : Ω → ℝ}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b E ξ)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hLife : ∀ᵐ ω ∂P, F.lifetime ω = ⊤)

include R D hNull hLife in
set_option maxHeartbeats 1550000 in
/-- An actual original finite-horizon reflected equation with the
physical path and push of the maximal one-wall construction. -/
theorem exists_liveOriginalPrefix (T : ℝ≥0) :
    ∃ U : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b
        isLower (scalarConstantWall wall) (fun _ => T),
      U.path = F.path ∧ ∀ᵐ ω ∂P, ∀ t, U.push ω t = F.push t ω := by
  classical
  let S := insert wall I
  let z₀ : S := ⟨wall,mem_insert _ _⟩
  let Z (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (F.path t ω)
  have hS : MeasurableSet S := R.isOpen.measurableSet.insert wall
  have hZa : StronglyAdapted ℱ Z := fun t =>
    ((measurable_observationIn hS z₀ measurable_id).comp (F.path_adapted t).measurable).stronglyMeasurable
  have hGeo : ∀ᵐ ω ∂P,
      Continuous (fun t => F.path t ω) ∧ Continuous (fun t => F.push t ω) ∧
      (∀ t, F.path t ω ∈ S) ∧ Monotone (fun t => F.push t ω) := by
    filter_upwards [hLife,F.path_push_continuousAt_before_lifetime,F.path_mem_before_lifetime,
      F.push_monotone_before_lifetime] with ω hl hc hm hp
    have h (t : ℝ≥0) : (t : WithTop ℝ≥0) < F.lifetime ω := hl ▸ WithTop.coe_lt_top t
    exact ⟨continuous_iff_continuousAt.mpr fun t => (hc t (h t)).1,
      continuous_iff_continuousAt.mpr fun t => (hc t (h t)).2,
      fun t => hm t (h t),fun s t hst => hp s t hst (h t)⟩
  have hObs : ∀ᵐ ω ∂P, ∀ t, (Z t ω).val = F.path t ω :=
    hGeo.mono fun _ h t => observationIn_coe_of_mem z₀ id _ (h.2.2.1 t)
  let σ : ℝ → ℝ := fun z => Real.sqrt (2*a z)
  let K (t : ℝ≥0) (ω : Ω) := σ (Z t ω).val
  let H (t : ℝ≥0) (ω : Ω) := b (Z t ω).val
  have hσ : ContinuousOn σ S := (continuousOn_const.mul (D.continuousOn_insertWall R).1).sqrt
  have hb : ContinuousOn b S := (D.continuousOn_insertWall R).2
  have hKa : StronglyAdapted ℱ K := fun t =>
    (continuousOn_iff_continuous_domRestrict.mp hσ).comp_stronglyMeasurable (hZa t)
  have hHa : StronglyAdapted ℱ H := fun t =>
    (continuousOn_iff_continuous_domRestrict.mp hb).comp_stronglyMeasurable (hZa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hGeo,hObs] with ω hg he
    have h : (fun t => K t ω) = σ ∘ fun t => F.path t ω := funext fun t => congrArg σ (he t)
    rw [h]
    exact hσ.comp_continuous hg.1 hg.2.2.1
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := by
    filter_upwards [hGeo,hObs] with ω hg he
    have h : (fun t => H t ω) = b ∘ fun t => F.path t ω := funext fun t => congrArg b (he t)
    rw [h]
    exact hb.comp_continuous hg.1 hg.2.2.1
  obtain ⟨N,hNcover,hNm,hN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hGeo)
  have hNf : MeasurableSet[ℱ 0] N := hNull N hN₀
  have hGood (ω : Ω) (hω : ω ∉ N) : Continuous (fun t => F.push t ω) ∧ Monotone (fun t => F.push t ω) := by
    have hh : Continuous (fun t => F.path t ω) ∧ Continuous (fun t => F.push t ω) ∧
        (∀ t, F.path t ω ∈ S) ∧ Monotone (fun t => F.push t ω) := by
      by_contra hn
      exact hω (hNcover hn)
    exact ⟨hh.2.1,hh.2.2.2⟩
  let L (ω : Ω) : StieltjesFunction ℝ≥0 :=
    if hω : ω ∈ N then 0 else ⟨fun t => F.push t ω,(hGood ω hω).2,
      fun t => (hGood ω hω).1.continuousWithinAt⟩
  have hL (t : ℝ≥0) (ω : Ω) : L ω t = N.piecewise (fun _ => (0 : ℝ)) (F.push t) ω := by
    by_cases hω : ω ∈ N <;> simp [L,Set.piecewise,hω]
  have hLa : StronglyAdapted ℱ (fun t ω => L ω t) := by
    intro t
    change StronglyMeasurable[ℱ t] (fun ω => L ω t)
    simp_rw [hL]
    exact stronglyMeasurable_const.piecewise (ℱ.mono bot_le _ hNf) (F.push_adapted t)
  have hNot : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hN₀
  have hLω : ∀ᵐ ω ∂P, ∀ t, L ω t = F.push t ω := by
    filter_upwards [hNot] with ω hω t
    rw [hL,piecewise_eq_of_notMem _ _ _ hω]
  have hWall : ∀ᵐ ω ∂P, ∀ t ≤ T, if isLower then wall ≤ F.path t ω else F.path t ω ≤ wall := by
    filter_upwards [hLife,F.path_mem_prefix] with ω hl hm t _
    obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp (hl ▸ WithTop.coe_lt_top t)
    have h := hm n t hn.le
    cases isLower
    · exact h.2
    · exact h.1
  refine ⟨{
    path := F.path
    noise := K
    drift := H
    push := L
    adapted := F.path_adapted
    continuous_path := hGeo.mono fun _ h => h.1
    continuous_push := ?_
    push_zero := hLω.mono fun ω h => (h 0).trans (F.push_zero ω)
    push_adapted := hLa
    wall_bound := hWall
    contact := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hHa
    drift_continuous := hHc
    drift_integrable := hHc.mono fun _ h r t =>
      (h.comp continuous_real_toNNReal).intervalIntegrable r t
    noise_prefix := hObs.mono fun _ h t _ => congrArg σ (h t)
    drift_prefix := hObs.mono fun _ h t _ => congrArg b (h t)
    integral_equation := ?_ },rfl,hLω⟩
  · filter_upwards [hGeo,hLω] with ω hg hh
    have he : (L ω : ℝ≥0 → ℝ) = fun t => F.push t ω := funext hh
    rw [he]
    exact hg.2.1
  · filter_upwards [hLife,F.local_regulator,hLω] with ω hl hr he
    obtain ⟨J,_,_,hJ,hContact⟩ := hr T (hl ▸ WithTop.coe_lt_top T)
    have hh : stoppedStieltjes (L ω) T = stoppedStieltjes J T := by
      ext t
      simp only [stoppedStieltjes_apply,he, hJ _ (min_le_right _ _)]
    rw [← stoppedStieltjes_measure,hh,stoppedStieltjes_measure]
    exact hContact
  · have hLoc (n : ℕ) :=
      continuousLocalIto_prefix_locality_imp (hB := hB) (hBa := hBa) (hind := hind)
        (F.prefixEquation n).noise K (F.prefixEquation n).noise_adapted hKa
        (F.prefixEquation n).noise_continuous hKc
    filter_upwards [hLife,hObs,hLω,F.original_equation_prefix,F.original_noise_prefix,
      ae_all_iff.mpr hLoc] with ω hl hZ hL hEq hN hLocal t _
    obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp (hl ▸ WithTop.coe_lt_top t)
    have hIto := hLocal n t (fun r hr =>
      (hN n r (hr.trans hn.le)).trans (congrArg σ (hZ r)).symm) t le_rfl
    have hInt : (∫ r in Ioc (0 : ℝ) (t : ℝ), H r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (F.path r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun r _ => congrArg b (hZ r.toNNReal)
    rw [hInt,hL,F.path_initial]
    exact (hEq n t hn.le).trans hIto

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
