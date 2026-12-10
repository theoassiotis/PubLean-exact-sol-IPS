module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomCompatibility
public import InterlacingDiffusions.Kernel.EarlierEventFiniteLaws
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelDriverGluePaths

/-! Actual fixed-start scalar laws for (34). The physical continuous
path retains the reflecting endpoints. At each deterministic time the
row observation uses the interior transition on the one-point chamber. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

section Retraction

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
  (M : MarkovTransitionFamily A) (i : E → A) (p : A → E) (hi : Measurable i) (hp : Measurable p)

/-- Restrict a physical transition to the observation carrier. The
coefficient path may still use an omitted point at a random time. -/
def physicalCarrierRetract
    (hpi : LeftInverse p i)
    (hAt : ∀ s t, s ≤ t → ∀ x, ∀ᵐ y ∂M.kernel s t (i x), i (p y) = y) :
    MarkovTransitionFamily E where
  kernel s t := ((M.kernel s t).comap i hi).map p
  markov s t := Kernel.IsMarkovKernel.map _ hp
  identity s := by
    rw [M.identity]
    ext1 x
    rw [Kernel.map_apply _ hp,Kernel.comap_apply,Kernel.id_apply,Measure.map_dirac' hp,
      hpi x,Kernel.id_apply]
  composition s t u hst htu := by
    ext1 x
    rw [Kernel.comp_apply,Kernel.map_apply _ hp,Kernel.comap_apply,Kernel.map_apply _ hp,Kernel.comap_apply,
      Measure.bind_map hp.aemeasurable (((M.kernel t u).comap i hi).map p).measurable.aemeasurable,
      ← M.composition s t u hst htu,Kernel.comp_apply]
    have he := Measure.map_comp (M.kernel s t (i x)) (M.kernel t u) hp
    rw [he]
    apply Measure.bind_congr_right
    filter_upwards [hAt s t hst x] with y hy
    simp only [Kernel.map_apply _ hp,Kernel.comap_apply,hy]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableEq A]

/-- Project a literal earlier-event restart through the same
restriction, using the fixed-time physical readout on that event. -/
theorem physicalCarrierRetract_earlier_event
    (hpi : LeftInverse p i)
    (hAt : ∀ s t, s ≤ t → ∀ x, ∀ᵐ y ∂M.kernel s t (i x), i (p y) = y)
    (s t : ℝ≥0) {Ys Yt : Ω → A} (hYs : Measurable Ys) (hYt : Measurable Yt)
    (hEq : P.map Yt = M.kernel s t ∘ₘ P.map Ys)
    (hRead : ∀ᵐ ω ∂P, i (p (Ys ω)) = Ys ω) :
    P.map (p ∘ Yt) = (physicalCarrierRetract M i p hi hp hpi hAt).kernel s t ∘ₘ
      P.map (p ∘ Ys) := by
  change P.map (p ∘ Yt) = ((M.kernel s t).comap i hi).map p ∘ₘ P.map (p ∘ Ys)
  rw [← Measure.map_map hp hYt,hEq,Measure.map_comp _ _ hp,
    ← Measure.map_map hp hYs,Measure.bind_map hp.aemeasurable
      (((M.kernel s t).comap i hi).map p).measurable.aemeasurable]
  apply Measure.bind_congr_right
  have hRead' : ∀ᵐ y ∂P.map Ys, i (p y) = y := by
    have hE : MeasurableSet {y | i (p y) = y} := measurableSet_eq_fun (hi.comp hp) measurable_id
    exact (ae_map_iff hYs.aemeasurable hE).mpr hRead
  filter_upwards [hRead'] with y hy
  simp only [Kernel.map_apply _ hp,Kernel.comap_apply,hy]

end Retraction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

/-- Continuous physical paths and literal original-equation prefixes
for all fixed interior starts, coupled to the specified elapsed
scalar transition. -/
structure GTPhysicalScalarFamily (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (I : Set ℝ) (M : MarkovTransitionFamily (GTInteriorRow I 0)) where
  path : I → Ω → GTPhysicalPath 0
  path_measurable : ∀ x, Measurable (path x)
  observation : I → ℝ≥0 → Ω → GTInteriorRow I 0
  observation_measurable : ∀ x t, Measurable (observation x t)
  readout : ∀ x t, Subtype.val ∘ observation x t =ᵐ[P] fun ω => path x ω t
  elapsed : ∀ s t, s ≤ t → M.kernel s t = M.kernel 0 (t-s)
  law : ∀ x, HasMarkovFiniteDimensionalLaws P (observation x)
    (Measure.dirac (scalarBottomRowEquiv I x)) M
  equation : ∀ x T, Nonempty (GTPhysicalScalarLawPrefix P B hB ℱ hBa hind a b I (path x) T)

variable {a b : ℝ → ℝ} {I J : Set ℝ}

/-- The physical paths and prefixes depend only on the chronological
kernels of the named transition family. -/
def GTPhysicalScalarFamily.congrTransitions
    {M N : MarkovTransitionFamily (GTInteriorRow I 0)}
    (S : GTPhysicalScalarFamily P B hB ℱ hBa hind a b I M)
    (hK : ∀ s t, s ≤ t → N.kernel s t = M.kernel s t) :
    GTPhysicalScalarFamily P B hB ℱ hBa hind a b I N where
  path := S.path
  path_measurable := S.path_measurable
  observation := S.observation
  observation_measurable := S.observation_measurable
  readout := S.readout
  elapsed s t hst := by rw [hK s t hst,S.elapsed s t hst,hK 0 (t-s) bot_le]
  law x := by
    let hm (t) := (S.observation_measurable x t).stronglyMeasurable
    have hM := hasNaturalMarkovProperty_of_markovFDD P _ M (S.observation x) hm (S.law x)
    apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ N
      (Filtration.natural (S.observation x) hm) (S.observation x)
      (fun t => (Filtration.stronglyAdapted_natural hm t).measurable) (S.law x).initial
    intro s t hst A hA
    rw [hK s t hst]
    exact natural_markov_future_law P M (S.observation x) hm hM s t hst A hA
  equation := S.equation

theorem GTPhysicalScalarFamily.bottomInteriorTransition_eq_of_compatibility
    {M : MarkovTransitionFamily (GTInteriorRow I 0)}
    (S : GTPhysicalScalarFamily P B hB ℱ hBa hind a b I M)
    {c : ℝ} {D : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (z₀ : GTInteriorRow I 0)
    (hLowerReference : ∀ z : I, ∃ Q : Measure (GTPhysicalPath 0), IsProbabilityMeasure Q ∧
      (∀ᵐ f ∂Q, ∀ t, f t ∈ (interiorStrictChamber I 1 : Set _)) ∧
      HasMarkovFiniteDimensionalLaws Q (fun t f => observationIn z₀ id (f t))
        (Measure.dirac (scalarBottomRowEquiv I z)) M) :
    (∀ t z, F.interiorTransition R t z univ = 1) ∧
      ∀ s t, s ≤ t → M.kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)) :=
  bottomInteriorTransition_eq_of_compatible_physical_laws F R z₀ S.path S.path_measurable
    S.observation S.observation_measurable S.readout M S.elapsed S.law hLowerReference S.equation

/-- Include the one-particle interior row in a physical scalar carrier. -/
def physicalBottomInclude (hIJ : I ⊆ J) (x : GTInteriorRow I 0) : J :=
  ⟨x.val 0,hIJ (x.property.2 0)⟩

theorem measurable_physicalBottomInclude (hIJ : I ⊆ J) :
    Measurable (physicalBottomInclude hIJ) :=
  ((measurable_pi_apply 0).comp measurable_subtype_coe).subtype_mk

/-- Observe the unique physical coordinate at an interior point, and
use a fixed interior value on the omitted part of the carrier. -/
def physicalBottomObserve (z₀ : I) (y : J) : GTInteriorRow I 0 :=
  scalarBottomRowEquiv I (observationIn z₀ id y.val)

theorem measurable_physicalBottomObserve (hI : IsOpen I) (z₀ : I) :
    Measurable (physicalBottomObserve (J := J) z₀) :=
  (scalarBottomRowEquiv I).measurable.comp
    ((measurable_observationIn hI.measurableSet z₀ measurable_id).comp measurable_subtype_coe)

theorem physicalBottomObserve_val_of_mem (z₀ : I) (y : J) (hy : y.val ∈ I) (j : Fin 1) :
    (physicalBottomObserve z₀ y).val j = y.val :=
  observationIn_coe_of_mem z₀ id y.val hy

theorem physicalBottomInclude_observe_of_mem (hIJ : I ⊆ J) (z₀ : I) (y : J) (hy : y.val ∈ I) :
    physicalBottomInclude hIJ (physicalBottomObserve z₀ y) = y :=
  Subtype.ext (physicalBottomObserve_val_of_mem z₀ y hy 0)

theorem physicalBottomObserve_include (hIJ : I ⊆ J) (z₀ : I) (x : GTInteriorRow I 0) :
    physicalBottomObserve z₀ (physicalBottomInclude hIJ x) = x := by
  have hx : (physicalBottomInclude hIJ x).val ∈ I := x.property.2 0
  apply Subtype.ext
  funext j
  rw [physicalBottomObserve_val_of_mem z₀ _ hx j]
  exact congrArg x.val (Subsingleton.elim (0 : Fin 1) j)

/-- Observe the actual physical transition in the one-particle strict
interior chamber. The omitted reflecting ends have no mass at
deterministic times from interior starts. -/
def physicalBottomInteriorTransitions (hI : IsOpen I) (hIJ : I ⊆ J) (z₀ : I)
    (M : MarkovTransitionFamily J)
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude hIJ x), y.val ∈ I) :
    MarkovTransitionFamily (GTInteriorRow I 0) :=
  physicalCarrierRetract M (physicalBottomInclude hIJ) (physicalBottomObserve z₀)
    (measurable_physicalBottomInclude hIJ) (measurable_physicalBottomObserve hI z₀)
    (physicalBottomObserve_include hIJ z₀)
    (fun s t hst x => (hAt s t hst x).mono fun y hy => physicalBottomInclude_observe_of_mem hIJ z₀ y hy)

theorem physicalBottomInteriorTransitions_kernel (hI : IsOpen I) (hIJ : I ⊆ J) (z₀ : I)
    (M : MarkovTransitionFamily J)
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude hIJ x), y.val ∈ I)
    (s t : ℝ≥0) :
    (physicalBottomInteriorTransitions hI hIJ z₀ M hAt).kernel s t =
      ((M.kernel s t).comap (physicalBottomInclude hIJ)
        (measurable_physicalBottomInclude hIJ)).map (physicalBottomObserve z₀) :=
  rfl

set_option maxHeartbeats 1800000 in
/-- Assemble a continuous physical fixed-start family from the actual
physical restart and original-equation certificates. The deterministic
interior readout follows from the actual transition's support. -/
theorem exists_gtPhysicalScalarFamily_of_restart
    (hI : IsOpen I) (hIJ : I ⊆ J) (z₀ : I)
    (M : MarkovTransitionFamily J) (hTime : ∀ s t, s ≤ t → M.kernel s t = M.kernel 0 (t-s))
    (hAt : ∀ s t, s ≤ t → ∀ x : GTInteriorRow I 0,
      ∀ᵐ y ∂M.kernel s t (physicalBottomInclude hIJ x), y.val ∈ I)
    (X : I → ℝ≥0 → Ω → J) (hXa : ∀ x t, Measurable[ℱ t] (X x t))
    (hXc : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t => (X x t ω).val))
    (hInit : ∀ x, X x 0 =ᵐ[P] fun _ => physicalBottomInclude hIJ (scalarBottomRowEquiv I x))
    (hRestart : ∀ x s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map (X x t) = M.kernel s t ∘ₘ (P.restrict A).map (X x s))
    (hEq : ∀ x T, ∃ (lo hi : Ω → C(ℝ≥0,ℝ))
      (S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b lo hi (fun _ => T)),
      (∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = (X x t ω).val) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.lowerPush ω).measure.restrict (Iic T), S.path t ω ∉ I) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.upperPush ω).measure.restrict (Iic T), S.path t ω ∉ I)) :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
      (physicalBottomInteriorTransitions hI hIJ z₀ M hAt)) := by
  let e := scalarBottomRowEquiv I
  let inc := physicalBottomInclude hIJ
  let obs := physicalBottomObserve (J := J) z₀
  let hInc := measurable_physicalBottomInclude hIJ
  let hObs := measurable_physicalBottomObserve hI z₀ (J := J)
  let N := physicalBottomInteriorTransitions hI hIJ z₀ M hAt
  let Y x t ω : GTPhysicalRow 0 := fun _ => (X x t ω).val
  have hXm x t : Measurable (X x t) := (hXa x t).mono (ℱ.le t) le_rfl
  have hYm x t : Measurable (Y x t) := Measurable.of_eval fun _ =>
    measurable_subtype_coe.comp (hXm x t)
  have hYc x : ∀ᵐ ω ∂P, Continuous (fun t => Y x t ω) :=
    (hXc x).mono fun _ h => continuous_pi fun _ => h
  choose Z hZm hZ using fun x => exists_measurable_continuous_path_of_eval P (Y x) (hYm x) (hYc x)
  let O (x : I) (t : ℝ≥0) := obs ∘ X x t
  have hO (x : I) (t : ℝ≥0) : Measurable[ℱ t] (O x t) := hObs.comp (hXa x t)
  have hMap (x : I) (t : ℝ≥0) : P.map (X x t) = M.kernel 0 t (inc (e x)) := by
    have hR := hRestart x 0 t bot_le univ MeasurableSet.univ
    rw [Measure.restrict_univ,Measure.map_congr (hInit x)] at hR
    rw [hR]
    simp [Measure.map_const,Measure.dirac_bind (M.kernel 0 t).measurable,inc,e]
  have hXInterior (x : I) (t : ℝ≥0) : ∀ᵐ ω ∂P, (X x t ω).val ∈ I := by
    have he := hAt 0 t bot_le (e x)
    rw [← hMap x t] at he
    exact (ae_map_iff (hXm x t).aemeasurable (hI.measurableSet.preimage measurable_subtype_coe)).mp he
  refine ⟨⟨Z,hZm,O,fun x t => (hO x t).mono (ℱ.le t) le_rfl,?_,?_,?_,?_⟩⟩
  · intro x t
    filter_upwards [hXInterior x t,hZ x] with ω hX hz
    funext j
    exact (physicalBottomObserve_val_of_mem z₀ (X x t ω) hX j).trans (congrFun (hz t).symm j)
  · intro s t hs
    rw [physicalBottomInteriorTransitions_kernel,physicalBottomInteriorTransitions_kernel,hTime s t hs]
  · intro x
    apply hasMarkovFiniteDimensionalLaws_of_earlier_event P _ N ℱ (O x) (hO x)
    · have he : O x 0 =ᵐ[P] fun _ => e x :=
        (hInit x).mono fun _ h => (congrArg obs h).trans (physicalBottomObserve_include hIJ z₀ (e x))
      rw [Measure.map_congr he]
      simp [Measure.map_const,e]
    · intro s t hs A hA
      have hr : ∀ᵐ ω ∂P.restrict A, inc (obs (X x s ω)) = X x s ω :=
        ae_restrict_of_ae ((hXInterior x s).mono fun _ h =>
          physicalBottomInclude_observe_of_mem hIJ z₀ _ h)
      exact physicalCarrierRetract_earlier_event M inc obs hInc hObs
        (physicalBottomObserve_include hIJ z₀)
        (fun r v hrv y => (hAt r v hrv y).mono fun u hu => physicalBottomInclude_observe_of_mem hIJ z₀ u hu)
        s t (hXm x s) (hXm x t) (hRestart x s t hs A hA) hr
  · intro x T
    obtain ⟨lo,hi,S,he,hLo,hHi⟩ := hEq x T
    refine ⟨⟨lo,hi,S,?_,hLo,hHi⟩⟩
    filter_upwards [he,hZ x] with ω h hz t ht
    exact (h t ht).trans (congrFun (hz t).symm 0)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
