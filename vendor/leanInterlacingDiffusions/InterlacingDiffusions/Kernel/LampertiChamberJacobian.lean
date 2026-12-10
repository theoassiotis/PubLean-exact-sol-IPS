module

public import InterlacingDiffusions.Analysis.ScalarLamperti
public import InterlacingDiffusions.Kernel.GaussianKM
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregor
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables on the physical strict chamber for the scalar
Lamperti primitive, with its exact product Jacobian. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace InterlacingDiffusions

variable {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {c : ℝ}

theorem ScalarDiffusionRegularOn.strictMonoOn_lampertiPrimitive
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    StrictMonoOn (scalarLampertiPrimitive a c) I := by
  apply strictMonoOn_of_deriv_pos R.ordConnected.convex
    (R.lampertiPrimitive_contDiffOn hc).continuousOn
  intro z hz
  have hzI := interior_subset hz
  rw [(R.hasDerivAt_lampertiPrimitive hc hzI).deriv]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z hzI)))

/-- Coordinatewise application of the scalar Lamperti primitive. -/
def lampertiCoordinates (a : ℝ → ℝ) (c : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => scalarLampertiPrimitive a c (z i)

/-- The strictly ordered Lamperti readout of an interior chamber state. -/
def lampertiChamber (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (z : interiorStrictChamber I n) : StrictY n :=
  ⟨lampertiCoordinates a c z.val, fun i j hij =>
    R.strictMonoOn_lampertiPrimitive hc (z.property.2 i) (z.property.2 j) (z.property.1 hij)⟩

@[simp] theorem lampertiChamber_val (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (z : interiorStrictChamber I n) : (lampertiChamber R hc z).val = lampertiCoordinates a c z.val :=
  rfl

theorem continuous_lampertiCoordinates_subtype (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    Continuous (fun z : interiorStrictChamber I n => lampertiCoordinates a c z.val) := by
  apply continuous_pi
  intro i
  exact (R.lampertiPrimitive_contDiffOn hc).continuousOn.comp_continuous
    ((continuous_apply i).comp continuous_subtype_val) (fun z => z.property.2 i)

theorem continuous_lampertiChamber (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    Continuous (lampertiChamber (n := n) R hc) :=
  (continuous_lampertiCoordinates_subtype R hc).subtype_mk _

theorem lampertiCoordinates_injOn (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    InjOn (lampertiCoordinates (n := n) a c) (interiorStrictChamber I n) := by
  intro x hx y hy hxy
  funext i
  exact (R.strictMonoOn_lampertiPrimitive hc).injOn (hx.2 i) (hy.2 i) (congrFun hxy i)

private def lampertiChamberFDeriv (a : ℝ → ℝ) (z : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.toSpanSingleton ℝ
    (scalarLampertiSlope a (z i))).comp (ContinuousLinearMap.proj i)

private theorem hasFDerivAt_lampertiCoordinates (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {z : Fin n → ℝ} (hz : z ∈ interiorStrictChamber I n) :
    HasFDerivAt (lampertiCoordinates a c) (lampertiChamberFDeriv a z) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (R.hasDerivAt_lampertiPrimitive hc (hz.2 i)).hasFDerivAt.comp z (hasFDerivAt_apply i z)

private theorem det_lampertiChamberFDeriv (a : ℝ → ℝ) (z : Fin n → ℝ) :
    (lampertiChamberFDeriv a z).det = ∏ i, scalarLampertiSlope a (z i) := by
  simp only [lampertiChamberFDeriv, ContinuousLinearMap.det_pi]
  apply Finset.prod_congr rfl
  intro i _
  have he : ContinuousLinearMap.toSpanSingleton ℝ (scalarLampertiSlope a (z i)) =
      scalarLampertiSlope a (z i) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [mul_comm]
  rw [he]
  change LinearMap.det (scalarLampertiSlope a (z i) • LinearMap.id) = _
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]

theorem measurableEmbedding_lampertiCoordinates_subtype (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) :
    MeasurableEmbedding (fun z : interiorStrictChamber I n => lampertiCoordinates a c z.val) :=
  measurableEmbedding_of_fderivWithin (isOpen_interiorStrictChamber R.isOpen n).measurableSet
    (fun _ hz => (hasFDerivAt_lampertiCoordinates R hc hz).hasFDerivWithinAt)
    (lampertiCoordinates_injOn R hc)

theorem measurableEmbedding_lampertiChamber (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    MeasurableEmbedding (lampertiChamber (n := n) R hc) := by
  have hb := measurableEmbedding_lampertiCoordinates_subtype (n := n) R hc
  refine ⟨fun x y h => hb.injective (congrArg Subtype.val h),
    (continuous_lampertiChamber R hc).measurable, fun s hs => ?_⟩
  apply (MeasurableEmbedding.subtype_coe (measurableSet_strictChamber n)).measurableSet_image.mp
  rw [image_image]
  exact hb.measurableSet_image.mpr hs

theorem measurableSet_lampertiCoordinates_image (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hSub : S ⊆ interiorStrictChamber I n) :
    MeasurableSet (lampertiCoordinates a c '' S) := by
  have hEq : (Subtype.val : interiorStrictChamber I n → Fin n → ℝ) '' (Subtype.val ⁻¹' S) = S := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hSub]
  rw [← hEq, image_image]
  exact (measurableEmbedding_lampertiCoordinates_subtype R hc).measurableSet_image.mpr
    (hS.preimage measurable_subtype_coe)

theorem lampertiCoordinates_image_chart (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I) :
    (lampertiCoordinates a c '' interiorStrictChamber (Ioo l u) n) =
      interiorStrictChamber (Ioo (scalarLampertiPrimitive a c l) (scalarLampertiPrimitive a c u)) n := by
  let φ := scalarLampertiPrimitive a c
  have hMon := (R.strictMonoOn_lampertiPrimitive hc).mono hseg
  have hIoo := ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg).image_Ioo_of_strictMonoOn hlu hMon
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i j hij => hMon (Ioo_subset_Icc_self (hz.2 i)) (Ioo_subset_Icc_self (hz.2 j))
      (hz.1 hij), fun i => ?_⟩
    rw [← hIoo]
    exact ⟨z i, hz.2 i, rfl⟩
  · intro hy
    have hex (i : Fin n) : ∃ x ∈ Ioo l u, φ x = y i := by
      have := hy.2 i
      rwa [← hIoo] at this
    choose z hz hzy using hex
    refine ⟨z, ⟨fun i j hij => ?_, hz⟩, funext hzy⟩
    apply (hMon.lt_iff_lt (Ioo_subset_Icc_self (hz i)) (Ioo_subset_Icc_self (hz j))).mp
    change φ (z i) < φ (z j)
    rw [hzy i, hzy j]
    exact hy.1 hij

theorem lampertiChamberJacobian_pos (R : ScalarDiffusionRegularOn a b I)
    {z : Fin n → ℝ} (hz : z ∈ interiorStrictChamber I n) :
    0 < ∏ i, scalarLampertiSlope a (z i) := by
  exact Finset.prod_pos fun i _ => inv_pos.mpr
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive (z i) (hz.2 i))))

theorem interiorChamberReferenceMeasure_volume (hI : IsOpen I) :
    interiorChamberReferenceMeasure (n := n) volume I =
      (volume : Measure (Fin n → ℝ)).comap Subtype.val := by
  have hJ : MeasurableSet (interiorStrictChamber I n) := (isOpen_interiorStrictChamber hI n).measurableSet
  rw [interiorChamberReferenceMeasure, ← Measure.restrict_pi_pi,
    ← volume_pi, (MeasurableEmbedding.subtype_coe hJ).comap_restrict]
  have hpre : (Subtype.val : interiorStrictChamber I n → Fin n → ℝ) ⁻¹'
      (univ.pi (fun _ : Fin n => I)) = univ := eq_univ_of_forall fun z => fun i _ => z.property.2 i
  rw [hpre, Measure.restrict_univ]

/-- The Lamperti change of variables for an arbitrary measurable subset of
the physical strict chamber and a nonnegative terminal integrand. -/
theorem lintegral_lampertiChamber_image (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    {S : Set (interiorStrictChamber I n)} (hS : MeasurableSet S) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ z in lampertiChamber R hc '' S, f z.val ∂chamberVolume n) =
      ∫⁻ y in S, ENNReal.ofReal (∏ i, scalarLampertiSlope a (y.val i)) *
        f (lampertiCoordinates a c y.val) ∂interiorChamberReferenceMeasure volume I := by
  have hI := (isOpen_interiorStrictChamber R.isOpen n).measurableSet
  have hImg : (Subtype.val : StrictY n → Fin n → ℝ) '' (lampertiChamber R hc '' S) =
      lampertiCoordinates a c '' ((Subtype.val : interiorStrictChamber I n → Fin n → ℝ) '' S) := by
    rw [image_image, image_image]
    rfl
  rw [chamberVolume, setLIntegral_subtype (measurableSet_strictChamber n), hImg,
    interiorChamberReferenceMeasure_volume R.isOpen, setLIntegral_subtype hI S (fun y =>
      ENNReal.ofReal (∏ i, scalarLampertiSlope a (y i)) * f (lampertiCoordinates a c y))]
  let W := (Subtype.val : interiorStrictChamber I n → Fin n → ℝ) '' S
  have hW : MeasurableSet W := (MeasurableEmbedding.subtype_coe hI).measurableSet_image.mpr hS
  have hWsub : W ⊆ interiorStrictChamber I n := Subtype.coe_image_subset _ _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW
    (fun z hz => (hasFDerivAt_lampertiCoordinates R hc (hWsub hz)).hasFDerivWithinAt)
    ((lampertiCoordinates_injOn R hc).mono hWsub)]
  apply setLIntegral_congr_fun hW
  intro z hz
  dsimp only
  rw [det_lampertiChamberFDeriv, abs_of_pos (lampertiChamberJacobian_pos R (hWsub hz))]

end InterlacingDiffusions
