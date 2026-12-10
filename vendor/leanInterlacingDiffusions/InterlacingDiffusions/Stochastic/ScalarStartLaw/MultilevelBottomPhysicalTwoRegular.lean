module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelScalarTwoRegularLaw

/-! Original continuous source scalar paths when both finite endpoints
are regular and reflecting. The physical path includes these points
and both actual Stieltjes contact measures. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {D : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind D) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

private theorem ae_reflectedObservation_zero (x : Icc l u) :
    F.reflectedObservation hlu 0 x =ᵐ[P] fun _ => x := by
  apply (ae_map_iff (F.reflectedObservation_measurable hlu 0 x).aemeasurable
    (p := fun y => y = x) (measurableSet_singleton x)).mp
  rw [show P.map (F.reflectedObservation hlu 0 x) = Measure.dirac x from F.reflectedTimeLaw_zero hlu x]
  exact (ae_dirac_iff (measurableSet_singleton x)).mpr rfl

theorem ae_reflectedObservation_mem_interior (t : ℝ≥0) (x : Icc l u) (hx : x.val ∈ Ioo l u) :
    ∀ᵐ ω ∂P, (F.reflectedObservation hlu t x ω).val ∈ Ioo l u := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with ht | ht
  · rw [← ht]
    exact (F.ae_reflectedObservation_zero hlu x).mono fun _ h => h.symm ▸ hx
  have hAvoid (y : ℝ) : ∀ᵐ ω ∂P, (F.reflected x).path t ω ≠ y := by
    have hAtom := F.reflectedPhysicalTimeLaw_singleton_zero t ht x y hlu
    have hLaw : ∀ᵐ z ∂P.map ((F.reflected x).path t), z ≠ y := by
      rw [ae_iff]
      simpa only [ne_eq,not_not,ofPred_eq_eq_singleton] using hAtom
    exact ae_of_ae_map (((F.reflected x).path_adapted t).mono (ℱ.le t)).measurable.aemeasurable hLaw
  filter_upwards [hAvoid l,hAvoid u,F.ae_reflectedObservation_coe hlu x] with ω hL hU hRead
  let y := F.reflectedObservation hlu t x ω
  have hL' : y.val ≠ l := fun h => hL ((hRead t).symm.trans h)
  have hU' : y.val ≠ u := fun h => hU ((hRead t).symm.trans h)
  exact ⟨lt_of_le_of_ne y.property.1 hL'.symm,lt_of_le_of_ne y.property.2 hU'⟩

theorem physicalBottomTransitions_interior_support (s t : ℝ≥0) (_ : s ≤ t)
    (x : GTInteriorRow (Ioo l u) 0) :
    ∀ᵐ y ∂(F.originalTwoRegularScalarTransitions hlu hNull).kernel s t
      (physicalBottomInclude Ioo_subset_Icc_self x), y.val ∈ Ioo l u := by
  let v := physicalBottomInclude Ioo_subset_Icc_self x
  have hv : v.val ∈ Ioo l u := x.property.2 0
  change ∀ᵐ y ∂P.map (F.reflectedObservation hlu (t-s) v), y.val ∈ Ioo l u
  exact (ae_map_iff (F.reflectedObservation_measurable hlu (t-s) v).aemeasurable
    (isOpen_Ioo.measurableSet.preimage measurable_subtype_coe)).mpr
    (F.ae_reflectedObservation_mem_interior hlu (t-s) v hv)

/-- The actual two-regular physical transition observed at deterministic
times on the one-particle open chamber. -/
def physicalBottomTransitions (z₀ : Ioo l u) : MarkovTransitionFamily (GTInteriorRow (Ioo l u) 0) :=
  physicalBottomInteriorTransitions isOpen_Ioo Ioo_subset_Icc_self z₀
    (F.originalTwoRegularScalarTransitions hlu hNull) (F.physicalBottomTransitions_interior_support hlu hNull)

theorem physicalBottomTransitions_kernel (z₀ : Ioo l u) (s t : ℝ≥0) :
    (F.physicalBottomTransitions hlu hNull z₀).kernel s t =
      ((F.reflectedTimeKernel_of_regular hlu hNull (t-s)).comap
        (physicalBottomInclude Ioo_subset_Icc_self)
        (measurable_physicalBottomInclude Ioo_subset_Icc_self)).map (physicalBottomObserve z₀) :=
  rfl

set_option maxHeartbeats 1800000 in
/-- The actual two-regular scalar family is a fixed-start physical
source law with literal wall-regulator prefixes, under (R) and (BC+). -/
theorem exists_gtPhysicalScalarFamily_twoRegular (z₀ : Ioo l u) :
    Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b (Ioo l u) (F.physicalBottomTransitions hlu hNull z₀)) := by
  let v (x : Ioo l u) := physicalBottomInclude Ioo_subset_Icc_self (scalarBottomRowEquiv (Ioo l u) x)
  let X (x : Ioo l u) (t : ℝ≥0) := F.reflectedObservation hlu t (v x)
  have hXa (x : Ioo l u) (t : ℝ≥0) : Measurable[ℱ t] (X x t) :=
    continuous_projIcc.measurable.comp (((F.reflected (v x)).path_adapted t).measurable)
  have hXc (x : Ioo l u) : ∀ᵐ ω ∂P, Continuous (fun t => (X x t ω).val) := by
    obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ => hNull N) (v x) 0
    filter_upwards [S.continuous_path,F.ae_reflectedObservation_coe hlu (v x)] with ω hC hRead
    rw [hS] at hC
    exact hC.congr fun t => (hRead t).symm
  change Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b (Ioo l u)
    (physicalBottomInteriorTransitions isOpen_Ioo Ioo_subset_Icc_self z₀
      (F.originalTwoRegularScalarTransitions hlu hNull) (F.physicalBottomTransitions_interior_support hlu hNull)))
  apply exists_gtPhysicalScalarFamily_of_restart isOpen_Ioo Ioo_subset_Icc_self z₀
    (F.originalTwoRegularScalarTransitions hlu hNull) (fun s t _ => by simp only [originalTwoRegularScalarTransitions,tsub_zero])
    (F.physicalBottomTransitions_interior_support hlu hNull) X hXa hXc
  · intro x
    exact F.ae_reflectedObservation_zero hlu (v x)
  · intro x s t hst A hA
    let d := t-s
    obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ => hNull N) (v x) (s+d)
    have h := (F.reflectedTimeLaw_measurable_and_supplied_restart_of_regular hlu hNull d).2 s S A hA
    rw [hS,show s+d=t from add_tsub_cancel_of_le hst] at h
    exact h
  · intro x T
    obtain ⟨S,hS,_,_,_,_⟩ := F.exists_sourceReflectedPrefix hlu (fun N _ => hNull N) (v x) T
    refine ⟨scalarConstantWall l,scalarConstantWall u,S,?_,?_,?_⟩
    · filter_upwards [F.ae_reflectedObservation_coe hlu (v x)] with ω h t _
      rw [hS]
      exact (h t).symm
    · filter_upwards [S.lower_contact] with ω h
      filter_upwards [h] with t ht
      change S.path t ω = l at ht
      rw [ht]
      exact fun hm => (lt_irrefl l) hm.1
    · filter_upwards [S.upper_contact] with ω h
      filter_upwards [h] with t ht
      change S.path t ω = u at ht
      rw [ht]
      exact fun hm => (lt_irrefl u) hm.2

/-- The original two-regular source assumptions also construct the
scalar family that supplies every fixed-start physical law. -/
theorem exists_gtPhysicalScalarFamily_twoRegular_of_bcPlus
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (hLower : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (hUpper : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (z₀ : Ioo l u) :
    ∃ (D : ScalarTwoRegularExtension a b l u)
      (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind D),
      Nonempty (GTPhysicalScalarFamily P B hB ℱ hBa hind a b (Ioo l u)
        (F.physicalBottomTransitions hlu hNull z₀)) := by
  obtain ⟨D,⟨F⟩⟩ := exists_scalarTwoRegularSiegmundFamily_of_bcPlus hB ℱ hBa hind
    (fun N _ => hNull N) R hlu hLower hUpper
  exact ⟨D,F,F.exists_gtPhysicalScalarFamily_twoRegular hlu hNull z₀⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
