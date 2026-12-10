module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomLiveEquation
public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix
public import InterlacingDiffusions.Stochastic.FellerNonarrival

/-! The source scalar family for the bottom row when both endpoints
are inaccessible. The ordinary original equation has zero pushes. -/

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c k v : ℝ} {D : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
  (hL : scalarFellerLowerSigma a b I c k v = ⊤)
  (hU : scalarFellerUpperSigma a b I c k v = ⊤)

include hc hk hv hL hU in
/-- With both inaccessible endpoints, the actual scalar transition is
conservative by the proved Feller nonarrival theorem. -/
theorem bottomInteriorTransition_mass_one_of_both_inaccessible :
    ∀ t z, F.interiorTransition R t z univ = 1 := by
  intro t z
  have hLife := (F.interior z).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R hc hk hv hL hU
  have hRestr : P.restrict {ω | (t : WithTop ℝ≥0) < (F.interior z).lifetime ω} = P := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hLife] with ω h
    rw [h]
    exact WithTop.coe_lt_top t
  have h := congrArg (fun μ : Measure ℝ => μ univ) (F.interiorTransition_map R z t)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
    F.kernel_apply,ScalarInteriorFamily.killedLaw,hRestr] at h
  rw [h,Measure.map_apply (((F.interior z).path_adapted t).mono (ℱ.le t)).measurable
    MeasurableSet.univ,preimage_univ,measure_univ (μ := P)]

variable (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)

/-- The chronological bottom transition from the actual scalar
family, with both boundaries inaccessible. -/
def nonregularPhysicalBottomTransitions : MarkovTransitionFamily (GTInteriorRow I 0) :=
  physicalBottomInteriorTransitions R.isOpen (Subset.rfl (s := I)) ⟨c,hc⟩
    (interiorScalarTransitionFamily F R hNull
      (bottomInteriorTransition_mass_one_of_both_inaccessible F R hc hk hv hL hU))
    (fun _ _ _ _ => Eventually.of_forall fun y => y.property)

theorem nonregularPhysicalBottomTransitions_kernel (s t : ℝ≥0) :
    (nonregularPhysicalBottomTransitions F R hc hk hv hL hU hNull).kernel s t =
      scalarBottomRowKernel (F.interiorTransition R (t-s)) := by
  let e := scalarBottomRowEquiv I
  have he : physicalBottomInclude (Subset.rfl (s := I)) = e.symm := rfl
  have hObs : physicalBottomObserve (J := I) ⟨c,hc⟩ = e := by
    funext y
    apply Subtype.ext
    funext i
    exact physicalBottomObserve_val_of_mem ⟨c,hc⟩ y y.property i
  change ((F.interiorTransition R (t-s)).comap _ _).map _ = _
  rw [hObs]
  ext1 x
  simp only [scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,he,e]

set_option maxHeartbeats 1500000 in
/-- Actual continuous fixed-start laws and original equation prefixes
under (R) and the two inaccessible endpoint conditions. -/
theorem exists_gtPhysicalScalarFamily_nonregular :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
      (nonregularPhysicalBottomTransitions F R hc hk hv hL hU hNull)) := by
  let hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R hc hk hv hL hU
  let S (x : I) := (exists_randomInitialBottomLifetime F R hNull (fun _ => x) measurable_const).some
  let X (x : I) := (S x).observation x
  let J := interiorScalarTransitionFamily F R hNull hOne
  have hXc (x : I) : ∀ᵐ ω ∂P, Continuous (fun t => (X x t ω).val) := by
    filter_upwards [(S x).ae_live_geometry hOne,(S x).ae_observation_coe x hOne] with ω hG hE
    exact hG.1.congr fun t => (hE t).symm
  change Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
    (physicalBottomInteriorTransitions R.isOpen (Subset.rfl (s := I)) ⟨c,hc⟩ J _))
  apply exists_gtPhysicalScalarFamily_of_restart R.isOpen (Subset.rfl (s := I)) ⟨c,hc⟩ J
    (fun _ _ _ => by simp only [J,interiorScalarTransitionFamily,tsub_zero])
    (fun _ _ _ _ => Eventually.of_forall fun y => y.property)
    X (fun x t => ((S x).observation_adapted x t).measurable) hXc
  · intro x
    exact Eventually.of_forall fun ω => (S x).observation_zero x ω
  · intro x s t hst A hA
    have h := (S x).observation_restart x hOne s (t-s) hA
    rw [add_tsub_cancel_of_le hst] at h
    exact h
  · intro x T
    obtain ⟨U,hU⟩ := (S x).exists_livePrefix hOne x T
    refine ⟨U.selfLower,U.selfUpper,U.toReflectedSelf,?_,?_,?_⟩
    · filter_upwards [(S x).ae_observation_coe x hOne] with ω h t _
      change U.path t ω = (X x t ω).val
      rw [hU]
      exact (h t).symm
    · exact Eventually.of_forall fun ω => by rw [U.toReflectedSelf_lowerPush]; simp
    · exact Eventually.of_forall fun ω => by rw [U.toReflectedSelf_upperPush]; simp

include hL hU in
/-- The nonregular source hypotheses supply an actual scalar family
as well as its continuous fixed-start physical readouts. -/
theorem exists_gtPhysicalScalarFamily_nonregular_of_source :
    ∃ (D : ScalarInteriorExhaustion I c) (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind),
      Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
        (nonregularPhysicalBottomTransitions F R hc hk hv hL hU hNull)) := by
  obtain ⟨D⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨F⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind hNull R hc D
  exact ⟨D,F,exists_gtPhysicalScalarFamily_nonregular F R hc hk hv hL hU hNull⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
