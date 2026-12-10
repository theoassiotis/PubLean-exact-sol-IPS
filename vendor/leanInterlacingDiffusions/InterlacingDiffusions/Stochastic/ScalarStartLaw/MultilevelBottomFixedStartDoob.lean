module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRankOneKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGlueTransport

/-! A surviving lower Doob reference from each strict scalar start,
obtained from the original killed physical scalar diffusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "K" => actualFellerKMKernel (n := 1) F R hNull hc hk

/-- The physical scalar path put in the literal lower one-particle row. -/
def physicalBottomRowPath (x : I) : ℝ≥0 → Ω → GTPhysicalRow 0 :=
  fun t ω _ => (F.interior x).path t ω

theorem physicalBottomRowPath_adapted (x : I) :
    StronglyAdapted ℱ (physicalBottomRowPath F x) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hm : Measurable[ℱ t] (physicalBottomRowPath F x t) :=
    Measurable.of_eval fun _ => ((F.interior x).path_adapted t).measurable
  exact hm.stronglyMeasurable

theorem physicalBottomRowPath_live (x : I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < (F.interior x).lifetime ω →
      physicalBottomRowPath F x t ω ∈ (interiorStrictChamber I 1 : Set _) := by
  filter_upwards [(F.interior x).path_mem_before_lifetime] with ω hω t ht
  exact (scalarBottomRowEquiv I ⟨(F.interior x).path t ω,hω t ht⟩).property

/-- The actual killed rank-one row restarts on every original event
measurable at the deterministic earlier time. -/
theorem physicalBottomRowPath_killed_restart (x : I) (z₀ : GTInteriorRow I 0)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀
        (physicalBottomRowPath F x) (F.interior x).lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀
        (physicalBottomRowPath F x) (F.interior x).lifetime s).bind (K (t-s)) := by
  let e := scalarBottomRowEquiv I
  let X := F.interior x
  let Z := physicalBottomRowPath F x
  let d := t-s
  let v : GTPhysicalRow 0 → ℝ := fun y => y 0
  let p : GTInteriorRow I 0 → ℝ := v ∘ Subtype.val
  let κ : ℝ → Measure ℝ := fun y => F.realStartKernel R (y,d)
  let D (r : ℝ≥0) := nnrealKilledCarrierMeasure (P.restrict A) z₀ Z X.lifetime r
  have hV : Measurable v := measurable_pi_apply 0
  have hp : MeasurableEmbedding p := by
    change MeasurableEmbedding ((Subtype.val : I → ℝ) ∘ e.symm)
    exact (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).comp e.symm.measurableEmbedding
  have hκ : Measurable κ :=
    (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
  have hS : MeasurableSet (interiorStrictChamber I 1 : Set _) :=
    (isOpen_interiorStrictChamber R.isOpen 1).measurableSet
  have hM (r) : Measurable (Z r) := ((physicalBottomRowPath_adapted F x r).mono (ℱ.le r)).measurable
  have hτ (r : ℝ≥0) : MeasurableSet {ω | (r : WithTop ℝ≥0) < X.lifetime ω} :=
    measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable'
  have hLive := ae_restrict_of_ae (s := A) (physicalBottomRowPath_live F x)
  have hAmbient (r : ℝ≥0) : (D r).map p = (P.restrict
      (A ∩ {ω | (r : WithTop ℝ≥0) < X.lifetime ω})).map (X.path r) := by
    change Measure.map (v ∘ Subtype.val) (D r) = _
    rw [← Measure.map_map hV measurable_subtype_coe]
    rw [show Measure.map Subtype.val (D r) = _ from
      nnrealKilledCarrierMeasure_map_subtypeVal hS z₀ Z X.lifetime hM hτ hLive (r : ℝ)]
    rw [Real.toNNReal_coe,Measure.restrict_restrict (hτ r),Set.inter_comm,
      Measure.map_map hV (hM r)]
    rfl
  have hpK (y : GTInteriorRow I 0) : (K d y).map p = κ (p y) := by
    rw [actualFellerKMKernel_rankOne,scalarBottomRowKernel,Kernel.map_apply _ e.measurable,
      Kernel.comap_apply,Measure.map_map hp.measurable e.measurable]
    change Measure.map (Subtype.val : I → ℝ) (F.interiorTransition R d (e.symm y)) =
      F.realStartKernel R ((e.symm y).val,d)
    rw [F.interiorTransition_map R,F.realStartKernel_apply_of_mem R _ (e.symm y).property,
      F.kernel_apply]
  change D t = (D s).bind (K d)
  apply hp.map_injective
  rw [Measure.map_bind (K d).measurable.aemeasurable hp.measurable.aemeasurable,
    show (fun y => (K d y).map p) = (fun y => κ (p y)) from funext hpK,
    ← Measure.bind_map hp.measurable.aemeasurable hκ.aemeasurable,hAmbient,hAmbient]
  have hRestart := F.restart_of_regular R (fun N _ => hNull N) x s d hA
  rwa [show s+d = t from add_tsub_cancel_of_le hst] at hRestart

set_option maxHeartbeats 1200000 in
/-- Each rank-one lower Doob law has a continuous version staying
strictly in the carrier at all times, including from every Dirac start. -/
theorem exists_fixedStart_bottomDoob_path
    (z₀ : GTInteriorRow I 0)
    (h : GTInteriorRow I 0 → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1)
    (hη : ∀ t, 0 < η t ∧ η t < ∞) (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (heigen : ∀ d z, ∫⁻ z', h z' ∂K d z = η d*h z)
    (M : MarkovTransitionFamily (GTInteriorRow I 0))
    (hM : ∀ s t, s ≤ t → letI := actualFellerKMKernel_isFinite (n := 1) F R hNull hc hk (t-s)
      M.kernel s t = hTransform (K (t-s)) (η (t-s)) h)
    (x : I) :
    ∃ Q : Measure (GTPhysicalPath 0), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, f t ∈ (interiorStrictChamber I 1 : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn z₀ id (f t))
        (Measure.dirac (scalarBottomRowEquiv I x)) M := by
  let X := F.interior x
  let Z := physicalBottomRowPath F x
  have hS := isOpen_interiorStrictChamber R.isOpen 1
  let _ (d : ℝ≥0) : IsFiniteKernel (K d) := actualFellerKMKernel_isFinite F R hNull hc hk d
  have hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < X.lifetime ω →
      ContinuousAt (fun r => Z r ω) t := by
    filter_upwards [X.path_continuousAt_before_lifetime] with ω hc t ht
    exact continuousAt_pi.mpr fun _ => hc t ht
  obtain ⟨Q,_,hQ,_,_,_,hQLive,hQ₀,M',hJ,hM',hMarkov⟩ :=
    exists_continuousPositionLaw_of_killedDoob hS.isLocallyClosed z₀ P ℱ Z X.lifetime
      X.lifetime_isStoppingTime (fun N _ => hNull N) (physicalBottomRowPath_adapted F x)
      hCont (physicalBottomRowPath_live F x) (Eventually.of_forall X.lifetime_pos)
      K (actualFellerKMKernel_zero F R hNull hc hk) (actualFellerKMKernel_add F R hNull hc hk)
      h hh hPosFin η hη₀ hη hηAdd heigen
      (fun s t hst A hA => physicalBottomRowPath_killed_restart F R hNull hc hk x z₀ s t hst.le A hA)
  let := hQ
  let J (t : ℝ≥0) (f : GTPhysicalPath 0) := observationIn z₀ id (f t)
  have hInit : P.map (liveCarrierPath z₀ Z 0) = Measure.dirac (scalarBottomRowEquiv I x) := by
    have hp : liveCarrierPath z₀ Z 0 = fun _ => scalarBottomRowEquiv I x := by
      funext ω
      apply Subtype.ext
      have hz : Z (0 : ℝ).toNNReal ω = (scalarBottomRowEquiv I x).val := by
        rw [Real.toNNReal_zero]
        funext i
        exact X.path_initial ω
      rw [liveCarrierPath_coe_of_mem _ _ _ _ (hz ▸ (scalarBottomRowEquiv I x).property),hz]
    rw [hp,Measure.map_const,measure_univ,one_smul]
  have hTarget : HasNaturalMarkovProperty Q J hJ M := by
    apply hasNaturalMarkovProperty_of_earlier_event Q (Filtration.natural J hJ) J hJ
      (fun t => (Filtration.stronglyAdapted_natural hJ t).measurable) M
    intro s t hst A hA
    rw [hM s t hst,← hM' s t]
    exact natural_markov_future_law Q M' J hJ hMarkov s t hst A hA
  have hFDD := hasMarkovFiniteDimensionalLaws_of_natural_markov Q J hJ M hTarget
  rw [hQ₀,hInit] at hFDD
  exact ⟨Q,hQ,hQLive.mono (fun f hF t => hF t ▸ (J t f).property),hFDD⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
