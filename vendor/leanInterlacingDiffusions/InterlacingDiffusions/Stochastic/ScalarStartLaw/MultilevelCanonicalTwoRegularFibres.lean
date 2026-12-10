module

public import InterlacingDiffusions.Kernel.ConditionalPairInputs
public import InterlacingDiffusions.Kernel.MarkovInitialMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairDisintegrationRegularSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedTransformedSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! The fixed-start stochastic systems on the actual initial fibres
of a globally live two-regular ordinary unequal pair. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon TwoRegularJointStage

variable {n : ℕ} {a b : ℝ → ℝ} {l u : ℝ}
local notation "I" => Ioo l u

local notation "Upper" => interiorStrictChamber I (n+2)
local notation "Lower" => interiorStrictChamber I (n+1)
local notation "Val" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Bundle" => C(ℝ≥0,Val)
local notation "LowerPath" => C(ℝ≥0, Fin (n+1) → ℝ)
local notation "walls" => InterlacingWallIndices.unequal (n+1)
local notation "rawUpper" => (fun (t : ℝ≥0) (f : Bundle) => (f t).1.1)
local notation "physicalLower" => (fun (t : ℝ≥0) (f : Bundle) => (f t).1.2)
local notation "lowerPath" => (fun f : Bundle => canonicalReflectedLowerRow.comp f)
local notation "driverPath" => (fun (i : Fin (n+2)) (f : Bundle) => (canonicalReflectedDriver i).comp f)
local notation "driver" => (fun (i : Fin (n+2)) (t : ℝ≥0) (f : Bundle) => canonicalReflectedDriver i (f t))

set_option maxHeartbeats 1600000 in
/-- An actual globally live two-regular ordinary unequal pair gives the fixed-start
systems on its initial fibres. The lower path kernel supplies the required
lower transition family on each fibre. -/
theorem exists_canonicalTwoRegular_transformed_system_on_fibres
    (μ : Measure Bundle) [IsProbabilityMeasure μ]
    (Ext : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b I)
    (hSDER : HasCanonicalTwoRegularReflectedSDER μ a b l u walls)
    (x₀ : Upper) (y₀ : Lower)
    (hInitial : ∀ᵐ f ∂μ, rawUpper 0 f ∈ (interiorStrictChamber I (n+2) : Set _))
    (hLower : ∀ᵐ f ∂μ, ∀ t, physicalLower t f ∈ (interiorStrictChamber I (n+1) : Set _))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (walls).lower i = some k → physicalLower t f k ≤ rawUpper t f i) ∧
      (∀ i k, (walls).upper i = some k → rawUpper t f i ≤ physicalLower t f k))
    (κ : Kernel Upper LowerPath) [IsMarkovKernel κ]
    (ν₀ : Kernel Upper Lower) (M : MarkovTransitionFamily Lower)
    (C : Kernel Upper Bundle) [IsMarkovKernel C]
    (hC : HasCondDistrib id (fun f : Bundle => observationIn x₀ Prod.fst (f 0).1) C μ)
    (hPath : HasCondDistrib lowerPath (fun f : Bundle => observationIn x₀ Prod.fst (f 0).1) κ μ)
    (hFresh : IndepFun (fun f i => driverPath i f)
      (fun f : Bundle => (observationIn x₀ Prod.fst (f 0).1, lowerPath f)) μ)
    (hIndependent : iIndepFun driverPath μ)
    (hLowerFDD : ∀ᵐ x ∂μ.map (fun f : Bundle => observationIn x₀ Prod.fst (f 0).1),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t)) (ν₀ x) M) :
    ∀ᵐ x ∂μ.map (fun f : Bundle => observationIn x₀ Prod.fst (f 0).1),
      ∃ (hB : ∀ i, IsBrownianReal (driver i) (C x))
        (hind : ∀ i s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun f => driver i t f-driver i s f) inferInstance)
            (canonicalFiltration (E := Val) s) (C x))
        (U : SuppliedTwoRegularTransformedSystem (C x) driver hB canonicalFiltration
          (fun i => canonicalFiltration_adapted (E := Val) (canonicalReflectedDriver (κ := Fin (n+1)) i))
          hind a b l u walls x.val),
        U.upper = rawUpper ∧
        U.lower = (fun t f => observationIn y₀ id (physicalLower t f)) ∧
        HasMarkovFiniteDimensionalLaws (C x) U.lower (ν₀ x) M := by
  let read (v : Val) := observationIn x₀ Prod.fst v.1
  let label (f : Bundle) := read (f 0)
  let ν := μ.map label
  have hRead : Measurable read := (measurable_observationIn
    (isOpen_interiorStrictChamber R.isOpen (n+2)).measurableSet x₀ measurable_fst).comp measurable_fst
  have hLabel : Measurable label := hRead.comp (ContinuousMap.measurable_eval 0)
  have hYRead : Measurable (observationIn y₀ id) := measurable_observationIn
    (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet y₀ measurable_id
  have hMix : μ = C ∘ₘ ν := measure_eq_comp_of_condDistrib_id μ label C hC
  have lift {p : Bundle → Prop} (hp : ∀ᵐ f ∂μ, p f) : ∀ᵐ x ∂ν, ∀ᵐ f ∂C x, p f :=
    Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  have hY : Measurable lowerPath := (canonicalReflectedLowerRow.continuous_postcomp (X := ℝ≥0)).measurable
  have hD (i : Fin (n+2)) : Measurable (driverPath i) :=
    ((canonicalReflectedDriver i).continuous_postcomp (X := ℝ≥0)).measurable
  have hDInd (i : Fin (n+2)) : IndepFun (driverPath i) label μ :=
    hFresh.comp (measurable_pi_apply i) measurable_fst
  have hEq := hSDER.ae_initial_disintegration μ read hRead C hC hDInd
  have hInputs := ae_pair_inputs_of_initial_disintegration μ label hLabel lowerPath hY
    driverPath hD κ C hC hPath hFresh hIndependent
  have hInit := ae_label_eq_of_condDistrib_id μ label hLabel C hC
  filter_upwards [hEq,hInputs,hInit,lift hInitial,lift hLower,lift hInc,hLowerFDD]
    with x hEqx hIn hInitx hInitialx hLowerx hIncx hFDDx
  let lower (t : ℝ≥0) (f : Bundle) := observationIn y₀ id (physicalLower t f)
  have hLowerRead : ∀ᵐ f ∂C x, ∀ t, (lower t f).val = physicalLower t f :=
    hLowerx.mono fun f hf t => observationIn_coe_of_mem y₀ id _ (hf t)
  have hFDD : HasMarkovFiniteDimensionalLaws (C x) lower (ν₀ x) M := by
    rw [← hIn.1.map_eq] at hFDDx
    exact hFDDx.comp_measurable hY (fun t => hYRead.comp (ContinuousMap.measurable_eval t))
  have hEval : StronglyAdapted (canonicalFiltration (E := Val)) (fun t (f : Bundle) => f t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hDObs : Measurable (fun (p : Fin (n+2) → C(ℝ≥0,ℝ)) i t => p i t) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hYObs : Measurable (fun (p : LowerPath) t => p t) :=
    Measurable.of_eval ContinuousMap.measurable_eval
  have hClosed (i : Fin (n+2)) : ∀ᵐ f ∂C x, ∀ t, rawUpper t f i ∈ Icc l u := by
    obtain ⟨_,_,_,_,hXi,_⟩ := hEqx i
    exact hXi.mono fun _ h t => (h t).1
  have hPhysical : ∀ᵐ f ∂C x, ∀ t i, rawUpper t f i ∈ Icc l u := by
    filter_upwards [ae_all_iff.mpr hClosed] with f hf t i
    exact hf i t
  have hbC : ContinuousOn b (Icc l u) :=
    (Ext.regular.drift.mono (subset_univ _)).congr (fun _ hr => (Ext.drift_eq hr).symm)
  let U : SuppliedTwoRegularTransformedSystem (C x) driver hEqx.driver_isBrownian canonicalFiltration
      (fun i => canonicalFiltration_adapted (E := Val) (canonicalReflectedDriver (κ := Fin (n+1)) i))
      hEqx.driver_increment_indep a b l u walls x.val := {
    upper := rawUpper
    lower := lower
    upper_initial := by
      filter_upwards [hInitx,hInitialx] with f h₀ hf i
      exact congrFun ((observationIn_coe_of_mem x₀ Prod.fst _ hf).symm.trans
        (congrArg Subtype.val h₀)) i
    upper_adapted := fun t => continuous_fst.comp_stronglyMeasurable
      (continuous_fst.comp_stronglyMeasurable (hEval t))
    lower_adapted := fun t =>
      (hYRead.comp ((canonicalReflectedLowerRow.continuous.comp_stronglyMeasurable (hEval t)).measurable)).stronglyMeasurable
    upper_continuous := Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous
    lower_continuous := hLowerRead.mono fun f hf =>
      (canonicalReflectedLowerRow.continuous.comp f.continuous).congr (fun t => (hf t).symm)
    upper_physical := hPhysical
    ranked_incidence := by
      filter_upwards [hIncx,hLowerRead] with f hi hy t
      rw [hy t]
      exact hi t
    drivers_independent := hIn.2.1.comp (fun i => fun p t => p t)
      (fun i => Measurable.of_eval ContinuousMap.measurable_eval)
    lower_independent_of_drivers := by
      apply (hIn.2.2.symm.comp hYObs hDObs).congr _ EventuallyEq.rfl
      exact hLowerRead.mono fun _ h => (funext h).symm
    upper_prefix := fun T => by
      let S := hEqx.toTwoRegularRankedPrefix measurableSet_Icc hbC (fun _ => T)
        (hIncx.mono fun _ h t _ => h t)
      exact ⟨{
        lower := S.lower
        upper := S.upper
        equation := S.equation
        path_eq := S.path_eq
        lower_support := by
          intro i
          filter_upwards [S.lower_support i,hLowerRead] with f h hf
          exact h.mono fun t ht => ht.elim Or.inl (fun ⟨k,hk,he⟩ =>
            Or.inr ⟨k,hk,by rwa [hf t]⟩)
        upper_support := by
          intro i
          filter_upwards [S.upper_support i,hLowerRead] with f h hf
          exact h.mono fun t ht => ht.elim Or.inl (fun ⟨k,hk,he⟩ =>
            Or.inr ⟨k,hk,by rwa [hf t]⟩) }⟩ }
  exact ⟨hEqx.driver_isBrownian,hEqx.driver_increment_indep,U,rfl,rfl,hFDD⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
