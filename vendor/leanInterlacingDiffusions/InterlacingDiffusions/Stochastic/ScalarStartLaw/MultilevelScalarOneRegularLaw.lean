module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneWallLifetimeRestart
public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.ScalarOneWallAtomlessness
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The actual original-coordinate diffusion with one reflecting regular
endpoint and an inaccessible opposite endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
    else scalarFellerLowerSigma a b I c k q = ⊤)

local notation "EState" => (Subtype fun y : ℝ => y ∈ insert wall I)
local notation "hEState" => (R.isOpen.measurableSet.insert wall)

/-- The exact original scalar killed row valued in its half-closed
state space. Under nonarrival this becomes a probability kernel. -/
def oneRegularScalarKernel (t : ℝ≥0) : Kernel EState EState :=
  ((F.kernel_of_regular R D hNull).comap (fun x => (x,t)) (measurable_id.prodMk measurable_const)).comapRight
    (MeasurableEmbedding.subtype_coe hEState)

theorem oneRegularScalarKernel_map (x : EState) (t : ℝ≥0) :
    (F.oneRegularScalarKernel R D hNull t x).map Subtype.val = F.law x t := by
  rw [oneRegularScalarKernel,Kernel.comapRight_apply,Kernel.comap_apply,map_comap_subtype_coe hEState]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact F.law_compl_eq_zero R x t

include R D hc hk hq hSigma in
theorem law_eq_unrestricted (x : EState) (t : ℝ≥0) :
    F.law x t = P.map ((F.actual x).path t) := by
  unfold law
  congr 1
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [(F.actual x).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hq hSigma]
    with ω hω
  change (t : WithTop ℝ≥0) < (F.actual x).lifetime ω
  rw [hω]
  exact WithTop.coe_lt_top t

omit R D hNull in
/-- Total half-closed observations of the actual original path. -/
def oneRegularObservation (z₀ x : EState) (t : ℝ≥0) (ω : Ω) : EState :=
  observationIn z₀ id ((F.actual x).path t ω)

include R in
theorem oneRegularObservation_adapted (z₀ x : EState) :
    StronglyAdapted ℱ (F.oneRegularObservation z₀ x) := fun t =>
  ((measurable_observationIn hEState z₀ measurable_id).comp
      ((F.actual x).path_adapted t).measurable).stronglyMeasurable

include R D hc hk hq hSigma in
theorem oneRegularObservation_coe (z₀ x : EState) :
    ∀ᵐ ω ∂P, ∀ t, (F.oneRegularObservation z₀ x t ω).val = (F.actual x).path t ω := by
  let X := F.actual x
  filter_upwards [X.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hq hSigma,
    X.path_mem_before_lifetime] with ω hω hm t
  exact observationIn_coe_of_mem z₀ id _ (hm t (hω ▸ WithTop.coe_lt_top t))

include hc hk hq hSigma in
theorem oneRegularObservation_law (z₀ x : EState) (t : ℝ≥0) :
    P.map (F.oneRegularObservation z₀ x t) = F.oneRegularScalarKernel R D hNull t x := by
  have hObs : (Subtype.val : EState → ℝ) ∘ F.oneRegularObservation z₀ x t =ᵐ[P]
      (F.actual x).path t :=
    (F.oneRegularObservation_coe R D hc hk hq hSigma z₀ x).mono fun _ h => h t
  apply (MeasurableEmbedding.subtype_coe hEState).map_injective
  rw [Measure.map_map measurable_subtype_coe (((F.oneRegularObservation_adapted R z₀ x t).mono
    (ℱ.le t)).measurable),Measure.map_congr hObs,
    F.oneRegularScalarKernel_map R D hNull,F.law_eq_unrestricted R D hc hk hq hSigma]

include hc hk hq hSigma in
/-- Earlier-event restart for the actual unrestricted reflecting path. -/
theorem oneRegularObservation_restart (z₀ x : EState) (s t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (F.oneRegularObservation z₀ x (s+t)) =
      F.oneRegularScalarKernel R D hNull t ∘ₘ
        (P.restrict A).map (F.oneRegularObservation z₀ x s) := by
  let X := F.actual x
  let Y := F.oneRegularObservation z₀ x
  have hYm (r : ℝ≥0) : Measurable (Y r) :=
    (((F.oneRegularObservation_adapted R z₀ x r).mono (ℱ.le r))).measurable
  have hKm : Measurable (fun y : ℝ => F.realStartKernel_of_regular R D hNull (y,t)) :=
    (F.realStartKernel_of_regular R D hNull).measurable.comp (measurable_id.prodMk measurable_const)
  have hAlive (r : ℝ≥0) : P.restrict (A ∩ {ω | (r : WithTop ℝ≥0) < X.lifetime ω}) = P.restrict A := by
    rw [inter_comm,← Measure.restrict_restrict (measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable')]
    apply Measure.restrict_eq_self_of_ae_mem
    exact ae_restrict_of_ae ((X.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hq hSigma).mono
      fun ω h => by
        change (r : WithTop ℝ≥0) < X.lifetime ω
        rw [h]
        exact WithTop.coe_lt_top r)
  have hReal := F.restart_of_regular R D hNull x s t hA
  change Measure.map (X.path (s+t)) (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
    (Measure.map (X.path s) (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < X.lifetime ω}))).bind
      (fun y => F.realStartKernel_of_regular R D hNull (y,t)) at hReal
  rw [hAlive (s+t),hAlive s] at hReal
  have hEq (r : ℝ≥0) : (Subtype.val : EState → ℝ) ∘ Y r =ᵐ[P.restrict A] X.path r :=
    ae_restrict_of_ae ((F.oneRegularObservation_coe R D hc hk hq hSigma z₀ x).mono fun _ h => h r)
  apply (MeasurableEmbedding.subtype_coe hEState).map_injective
  rw [Measure.map_map measurable_subtype_coe (hYm (s+t)),Measure.map_congr (hEq (s+t)),
    Measure.map_comp _ _ measurable_subtype_coe,hReal,← Measure.map_congr (hEq s),
    ← Measure.map_map measurable_subtype_coe (hYm s),
    Measure.bind_map measurable_subtype_coe.aemeasurable hKm.aemeasurable]
  congr 1
  funext y
  rw [Kernel.map_apply _ measurable_subtype_coe,F.oneRegularScalarKernel_map R D hNull,
    realStartKernel_of_regular,extendStartKernel_apply_of_mem hEState _ _ y.property]
  rfl

include hc hk hq hSigma in
theorem oneRegularScalarKernel_add (s t : ℝ≥0) :
    F.oneRegularScalarKernel R D hNull (s+t) =
      F.oneRegularScalarKernel R D hNull t ∘ₖ F.oneRegularScalarKernel R D hNull s := by
  ext1 x
  have h := F.oneRegularObservation_restart R D hNull hc hk hq hSigma x x s t
    (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ,F.oneRegularObservation_law R D hNull hc hk hq hSigma,
    F.oneRegularObservation_law R D hNull hc hk hq hSigma] at h
  rw [Kernel.comp_apply]
  exact h

include hc hk hq hSigma in
/-- The Markov transition family in the actual half-closed physical
state, with all elapsed-time identifications. -/
def originalOneRegularScalarTransitions : MarkovTransitionFamily EState where
  kernel s t := F.oneRegularScalarKernel R D hNull (t-s)
  markov s t := ⟨fun x => by
    rw [← F.oneRegularObservation_law R D hNull hc hk hq hSigma x x (t-s)]
    exact (Measure.isProbabilityMeasure_map_iff
      (((F.oneRegularObservation_adapted R x x (t-s)).mono (ℱ.le _)).measurable.aemeasurable)).mpr
        inferInstance⟩
  identity s := by
    rw [tsub_self]
    ext1 x
    apply (MeasurableEmbedding.subtype_coe hEState).map_injective
    rw [F.oneRegularScalarKernel_map R D hNull,F.law_zero,Kernel.id_apply,
      Measure.map_dirac' measurable_subtype_coe]
  composition s t r hst htr := by
    rw [← F.oneRegularScalarKernel_add R D hNull hc hk hq hSigma,add_comm,tsub_add_tsub_cancel htr hst]

include hc hk hq hSigma in
theorem oneRegularObservation_naturalMarkov (z₀ x : EState) :
    HasNaturalMarkovProperty P (F.oneRegularObservation z₀ x)
      (fun t => (F.oneRegularObservation_adapted R z₀ x t).mono (ℱ.le t))
      (F.originalOneRegularScalarTransitions R D hNull hc hk hq hSigma) := by
  apply hasNaturalMarkovProperty_of_earlier_event P ℱ _ _
    (fun t => (F.oneRegularObservation_adapted R z₀ x t).measurable)
  intro s t hst A hA
  have he := F.oneRegularObservation_restart R D hNull hc hk hq hSigma z₀ x s (t-s) hA
  rwa [add_tsub_cancel_of_le hst] at he

include D in
/-- The actual physical reflected law has zero mass on the regular wall
at every strictly positive deterministic time. -/
theorem oneRegularScalarKernel_fixedTime_interior (x : EState) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ z ∂F.oneRegularScalarKernel R D hNull t x, z.val ∈ I := by
  have h := (F.actual x).fixedTime_singleton_zero_before_lifetime_of_bcPlus R D ht wall
  change F.law x t {wall} = 0 at h
  rw [← F.oneRegularScalarKernel_map R D hNull,Measure.map_apply measurable_subtype_coe
    (measurableSet_singleton _)] at h
  rw [ae_iff]
  apply measure_mono_null _ h
  intro y hy
  rcases y.property with he | hi
  · exact he
  · exact (hy hi).elim

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
