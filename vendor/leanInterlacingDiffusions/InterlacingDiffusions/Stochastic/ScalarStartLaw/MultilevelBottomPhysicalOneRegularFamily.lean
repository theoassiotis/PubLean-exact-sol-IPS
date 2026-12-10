module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalOneRegular
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneRegularLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarOneRegularPrefix

/-! The physical one-wall scalar kernel and the original fixed-start
paths used in the bottom compatibility theorem. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {side : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I side wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
  (hSigma : if side then scalarFellerUpperSigma a b I c k v = ⊤
    else scalarFellerLowerSigma a b I c k v = ⊤)

local notation "M" => F.originalOneRegularScalarTransitions R D hNull hc hk hv hSigma

/-- The original physical one-wall kernel has literal interior
support for fixed interior starts at every deterministic time. -/
theorem physicalBottomTransitions_interior_support (s t : ℝ≥0) (hst : s ≤ t)
    (x : GTInteriorRow I 0) :
    ∀ᵐ y ∂(M).kernel s t (physicalBottomInclude (subset_insert wall I) x), y.val ∈ I := by
  by_cases h : t-s = 0
  · have he : t = s := (tsub_eq_zero_iff_le.mp h).antisymm hst
    rw [he,(M).identity,Kernel.id_apply]
    exact (ae_dirac_iff (R.isOpen.measurableSet.preimage measurable_subtype_coe)).mpr (x.property.2 0)
  · exact F.oneRegularScalarKernel_fixedTime_interior R D hNull _ (pos_iff_ne_zero.mpr h)

/-- The actual physical one-wall transition, observed on the strict
one-particle chamber at deterministic times. -/
def physicalBottomTransitions (z₀ : I) : MarkovTransitionFamily (GTInteriorRow I 0) :=
  oneRegularPhysicalBottomTransitions R.isOpen z₀ (M)
    (F.physicalBottomTransitions_interior_support R D hNull hc hk hv hSigma)

theorem physicalBottomTransitions_kernel (z₀ : I) (s t : ℝ≥0) :
    (F.physicalBottomTransitions R D hNull hc hk hv hSigma z₀).kernel s t =
      ((F.oneRegularScalarKernel R D hNull (t-s)).comap
        (physicalBottomInclude (subset_insert wall I))
        (measurable_physicalBottomInclude (subset_insert wall I))).map (physicalBottomObserve z₀) :=
  rfl

/-- The existing physical scalar restart and original fixed-wall
prefixes give the bottom compatibility family. -/
theorem exists_gtPhysicalScalarFamily_oneRegular_of_originalPrefix
    (z₀ : I)
    (hEq : ∀ (x : ↑(insert wall I : Set ℝ)) (T : ℝ≥0),
      ∃ S : OneWallPrefixEquation P B hB ℱ hBa hind (fun r => Real.sqrt (2*a r)) b side
        (scalarConstantWall wall) (fun _ => T),
        ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = (F.actual x).path t ω) :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
      (F.physicalBottomTransitions R D hNull hc hk hv hSigma z₀)) := by
  let v (x : I) := physicalBottomInclude (subset_insert wall I) (scalarBottomRowEquiv I x)
  let X (x : I) := F.oneRegularObservation (v z₀) (v x)
  have hXc (x : I) : ∀ᵐ ω ∂P, Continuous (fun t => (X x t ω).val) := by
    filter_upwards [(F.actual (v x)).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hv hSigma,
      (F.actual (v x)).path_push_continuousAt_before_lifetime,
      F.oneRegularObservation_coe R D hc hk hv hSigma (v z₀) (v x)] with ω hω hC hRead
    have hc : Continuous (fun t => (F.actual (v x)).path t ω) :=
      continuous_iff_continuousAt.mpr fun t => (hC t (hω ▸ WithTop.coe_lt_top t)).1
    exact hc.congr fun t => (hRead t).symm
  apply exists_gtPhysicalScalarFamily_oneRegular_of_restart R.isOpen z₀ D.endpoint_outside side (M)
    (fun s t _ => by simp only [originalOneRegularScalarTransitions,tsub_zero])
    (F.physicalBottomTransitions_interior_support R D hNull hc hk hv hSigma)
    X (fun x t => (F.oneRegularObservation_adapted R (v z₀) (v x) t).measurable) hXc
  · intro x
    filter_upwards [F.oneRegularObservation_coe R D hc hk hv hSigma (v z₀) (v x)] with ω hRead
    exact Subtype.ext ((hRead 0).trans ((F.actual (v x)).path_initial ω))
  · intro x s t hst A hA
    have h := F.oneRegularObservation_restart R D hNull hc hk hv hSigma (v z₀) (v x) s (t-s) hA
    rw [add_tsub_cancel_of_le hst] at h
    exact h
  · intro x T
    obtain ⟨S,hS⟩ := hEq (v x) T
    refine ⟨S,?_⟩
    filter_upwards [hS,F.oneRegularObservation_coe R D hc hk hv hSigma (v z₀) (v x)] with ω h hRead t ht
    exact (h t ht).trans (hRead t).symm

/-- The actual no-(YW) maximal one-wall solution supplies the
physical scalar family under the opposite Feller nonarrival condition. -/
theorem exists_gtPhysicalScalarFamily_oneRegular (z₀ : I) :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
      (F.physicalBottomTransitions R D hNull hc hk hv hSigma z₀)) := by
  apply F.exists_gtPhysicalScalarFamily_oneRegular_of_originalPrefix
    R D hNull hc hk hv hSigma z₀
  intro x T
  let X := F.actual x
  obtain ⟨S,hS,_⟩ := X.exists_liveOriginalPrefix R D hNull
    (X.lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hv hSigma) T
  exact ⟨S,Eventually.of_forall fun ω t _ => congrFun (congrFun hS t) ω⟩

/-- The actual one-wall source assumptions produce the requisite
scalar family, its physical path law and the original equation. -/
theorem exists_gtPhysicalScalarFamily_oneRegular_of_bcPlus
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (side : Bool) (hWall : wall ∈ closure I)
    (hSide : ∀ y ∈ I, if side then wall < y else y < wall)
    {c k v : ℝ} (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigma : if side then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (z₀ : I) :
    ∃ (E : ScalarOneWallExhaustion I side wall)
      (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind),
      Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b I
        (F.physicalBottomTransitions R D hNull hc hk hv hSigma z₀)) := by
  obtain ⟨A⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  let E := ScalarOneWallExhaustion.ofInterior (isLower := side) A R.ordConnected hWall hSide
  obtain ⟨F⟩ := exists_oneWallLifetimeKernelFamily_of_regular (E := E) R D hNull hWall hSide
  exact ⟨E,F,F.exists_gtPhysicalScalarFamily_oneRegular R D hNull hc hk hv hSigma z₀⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
