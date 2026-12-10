module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeBackwardLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEdgeProductTrace
public import InterlacingDiffusions.Kernel.DensityComposition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive-time Borel edge kernels. They are supported in the strict
terminal chamber and admit weakly ordered interior initial states. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis

/-- Weak edge order inside the physical scalar interval. -/
def edgeWeakInterior {n : ℕ} (side : Bool) (I : Set ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | (∀ i, x i ∈ I) ∧ ∀ i : Fin n,
    if side then x i.succ ≤ x i.castSucc else x i.castSucc ≤ x i.succ}

theorem measurableSet_edgeWeakInterior {n : ℕ} (side : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (edgeWeakInterior (n := n) side I) := by
  have h : MeasurableSet {x : Fin (n+1) → ℝ | ∀ i, x i ∈ I} := by
    rw [show {x : Fin (n+1) → ℝ | ∀ i, x i ∈ I} = ⋂ i, (fun x => x i) ⁻¹' I by ext x; simp]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) hI)
  have hord : MeasurableSet {x : Fin (n+1) → ℝ | ∀ i : Fin n,
      if side then x i.succ ≤ x i.castSucc else x i.castSucc ≤ x i.succ} := by
    simp_rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    cases side
    · simpa only [Bool.false_eq_true,ite_false] using
        (measurableSet_le (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ) :
          MeasurableSet {x : Fin (n+1) → ℝ | x i.castSucc ≤ x i.succ})
    · simpa only [ite_true] using
        (measurableSet_le (measurable_pi_apply i.succ) (measurable_pi_apply i.castSucc) :
          MeasurableSet {x : Fin (n+1) → ℝ | x i.succ ≤ x i.castSucc})
  exact h.inter hord

theorem edgeStrictInterior_subset_weak {n : ℕ} (side : Bool) (I : Set ℝ) :
    edgeStrictInterior (n := n+1) side I ⊆ edgeWeakInterior side I := by
  intro x hx
  exact ⟨hx.1,fun _ => by cases side <;> exact (hx.2 Fin.castSucc_lt_succ).le⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B₀ : ℝ≥0 → Ω → ℝ} {hB₀ : IsBrownianReal B₀ P}
  {ℱ : Filtration ℝ≥0 mΩ} {hB₀a : StronglyAdapted ℱ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample - B₀ s sample) inferInstance) (ℱ s) P}
  {a : ℝ → ℝ} {I : Set ℝ} {anchor : ℝ} {E : ScalarInteriorExhaustion I anchor}
  (d : Fin (n+1) → ℝ → ℝ)
  (families : ∀ i, LifetimeScalarKernelFamily a (d i) E hB₀ ℱ hB₀a hind₀)
  (dual : ∀ i : Fin n,
    LifetimeScalarKernelFamily a (fun z => deriv a z - d i.succ z) E hB₀ ℱ hB₀a hind₀)
  (regular : ∀ i, ScalarDiffusionRegularOn a (d i) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hanchor : anchor ∈ I) {scale : ℝ} (hscale : 0 < scale)
  (a₂ a₁ a₀ : ℝ) (b₁ b₀ : Fin (n+1) → ℝ)
  (ha : ∀ z ∈ I, a z = a₂*z^2+a₁*z+a₀)
  (hb : ∀ i, ∀ z ∈ I, d i z = b₁ i*z+b₀ i)
  (hAdj : ∀ i : Fin n, d i.castSucc = fun z => deriv a z + d i.succ z)
  (v : I)
  (hL : ∀ i : Fin n, scalarFellerLowerSigma a (d i.succ) I anchor scale v.val = ⊤)
  (hU : ∀ i : Fin n, scalarFellerUpperSigma a (d i.succ) I anchor scale v.val = ⊤)

local notation "q" => fun side => edgeDeterminant (fun i => edgeScalarEntryBySide side I
  (actualEdgeRankDensity d families regular hNull hanchor hscale i))

/-- The literal signed determinant, extended by zero off its initial and
terminal states before forming the Borel density. -/
def actualEdgeCutDensity (side : Bool) (t : ℝ) (x y : Fin (n+1) → ℝ) : ℝ := by
  classical
  exact if x ∈ edgeWeakInterior side I ∧ y ∈ edgeStrictInterior side I
    then q side t x y else 0

/-- The transition candidate at positive time, as a kernel on the ambient
coordinate space. It is zero at initial states outside the weak chamber. -/
def actualEdgeTransitionKernel (side : Bool) (t : ℝ) : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → ℝ) :=
  densityKernel (volume.restrict (edgeStrictInterior side I))
    (fun x y => ENNReal.ofReal (actualEdgeCutDensity d families regular hNull hanchor hscale side t x y))

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- Measurability in both spatial arguments follows from the actual
terminal-parametric backward density jets. -/
theorem measurable_actualEdgeCutDensity (side : Bool) {t : ℝ} (ht : 0 < t) :
    Measurable (uncurry (actualEdgeCutDensity d families regular hNull hanchor hscale side t)) := by
  classical
  let W := edgeWeakInterior (n := n) side I ×ˢ edgeStrictInterior (n := n+1) side I
  have hI := (regular 0).isOpen
  have hW : MeasurableSet W := (measurableSet_edgeWeakInterior side hI.measurableSet).prod
    (isOpen_edgeStrictInterior side hI).measurableSet
  obtain ⟨J,_⟩ := exists_actualEdgeRank_backward_parametricJets d families dual regular
    hNull hanchor hscale a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side
  let H (z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (fun i j => edgeScalarEntryBySide side I
      (actualEdgeRankDensity d families regular hNull hanchor hscale i) ((i.val : ℤ) - j.val) t (z.1 i) (z.2 j))
  have hH : ContinuousOn H W := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e (z : W) : (ℝ × ℝ) × I := ((t,z.val.1 i),⟨z.val.2 j,z.prop.2.1 j⟩)
    have he : Continuous e := (continuous_const.prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have hMaps : MapsTo e univ ((Ioi (0 : ℝ) ×ˢ I) ×ˢ (univ : Set I)) :=
      fun z _ => ⟨⟨ht,z.prop.1.1 i⟩,mem_univ _⟩
    exact continuousOn_univ.mp ((J i j).continuous_value.comp he.continuousOn hMaps)
  exact ContinuousOn.measurable_piecewise (continuous_id.matrix_det.comp_continuousOn hH)
    continuous_const.continuousOn hW

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
private theorem actualEdgeTransitionKernel_as_density (side : Bool) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+1) → ℝ) :
    actualEdgeTransitionKernel d families regular hNull hanchor hscale side t x =
      (volume.restrict (edgeStrictInterior side I)).withDensity
        (fun y => ENNReal.ofReal (actualEdgeCutDensity d families regular hNull hanchor hscale side t x y)) := by
  have hMeas := measurable_actualEdgeCutDensity d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side ht
  exact densityKernel_apply _ (f := fun u v => ENNReal.ofReal
    (actualEdgeCutDensity d families regular hNull hanchor hscale side t u v))
    (ENNReal.measurable_ofReal.comp hMeas) x

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- A positive-time Borel row on the weak chamber is exactly the determinant
against volume on the strict terminal chamber. -/
theorem actualEdgeTransitionKernel_apply (side : Bool) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I) :
    actualEdgeTransitionKernel d families regular hNull hanchor hscale side t x =
      (volume.restrict (edgeStrictInterior side I)).withDensity (fun y => ENNReal.ofReal (q side t x y)) := by
  rw [actualEdgeTransitionKernel_as_density d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side ht]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_edgeStrictInterior side (regular 0).isOpen).measurableSet] with y hy
  simp [actualEdgeCutDensity,hx,hy]

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- The Borel transition candidate gives the zero measure outside its
initial state space. -/
theorem actualEdgeTransitionKernel_apply_outside (side : Bool) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+1) → ℝ) (hx : x ∉ edgeWeakInterior side I) :
    actualEdgeTransitionKernel d families regular hNull hanchor hscale side t x = 0 := by
  rw [actualEdgeTransitionKernel_as_density d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side ht]
  simp [actualEdgeCutDensity,hx,withDensity_zero]

include dual a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU in
/-- Integration of a boxed product test against a nonnegative literal row. -/
theorem integral_actualEdgeTransitionKernel_productTest (side : Bool) {t : ℝ} (ht : 0 < t)
    (x : Fin (n+1) → ℝ) (hx : x ∈ edgeWeakInterior side I)
    (hnon : ∀ y ∈ edgeStrictInterior side I, 0 ≤ q side t x y)
    (l u : Fin (n+1) → ℝ) (hBox : Icc l u ⊆ edgeStrictInterior side I)
    (f : Fin (n+1) → ℝ → ℝ) (hSupp : ∀ j, tsupport (f j) ⊆ Icc (l j) (u j)) :
    (∫ y, ∏ j, f j (y j) ∂actualEdgeTransitionKernel d families regular hNull hanchor hscale side t x) =
      ∫ y in Icc l u, (∏ j, f j (y j)) * q side t x y := by
  have hMeas := measurable_actualEdgeCutDensity d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side ht
  let U := edgeStrictInterior (n := n+1) side I
  let g (y : Fin (n+1) → ℝ) := ∏ j, f j (y j)
  let w (y : Fin (n+1) → ℝ) := ENNReal.ofReal (actualEdgeCutDensity d families regular hNull hanchor hscale side t x y)
  have hRestr : (volume.restrict U).restrict (Icc l u) = volume.restrict (Icc l u) := by
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hBox]
  rw [actualEdgeTransitionKernel_as_density d families dual regular hNull hanchor hscale
    a₂ a₁ a₀ b₁ b₀ ha hb hAdj v hL hU side ht]
  change (∫ y, g y ∂(volume.restrict U).withDensity w) = ∫ y in Icc l u, g y * q side t x y
  have hw : Measurable w := ENNReal.measurable_ofReal.comp hMeas.of_uncurry_left
  rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    ← hRestr,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  by_cases hmem : y ∈ Icc l u
  · have hwy : w y = ENNReal.ofReal (q side t x y) := by
      dsimp only [w,actualEdgeCutDensity]
      rw [if_pos ⟨hx,hBox hmem⟩]
    rw [indicator_of_mem hmem,hwy,ENNReal.toReal_ofReal (hnon y (hBox hmem)),smul_eq_mul,mul_comm]
  · rw [indicator_of_notMem hmem,show g y = 0 from edgeProductTest_eq_zero_off_box l u f hSupp hmem,smul_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
