module

public import InterlacingDiffusions.Analysis.BrownianEntranceLimit
public import InterlacingDiffusions.Kernel.LampertiChamberJacobian

/-! Gaussian Dyson transition and entrance densities in the original
physical coordinates, on the strict chamber. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

namespace InterlacingDiffusions

variable {a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {c x : ℝ}

/-- Product Jacobian of the coordinatewise Lamperti map. -/
def lampertiChamberJacobian (a : ℝ → ℝ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, scalarLampertiSlope a (y i))

/-- A Gaussian Dyson row in the original coordinates, with respect to
Lebesgue measure on the physical strict chamber. -/
def gaussianDysonLampertiDensity (a : ℝ → ℝ) (c : ℝ) (t : ℝ≥0)
    (z y : Fin n → ℝ) : ℝ≥0∞ :=
  lampertiChamberJacobian a y * ENNReal.ofReal
    (gaussianDysonDensity t (lampertiCoordinates a c z) (lampertiCoordinates a c y))

/-- The coincident Gaussian entrance density in the same coordinates. -/
def gaussianEntranceLampertiDensity (a : ℝ → ℝ) (c x : ℝ) (t : ℝ≥0)
    (y : Fin n → ℝ) : ℝ≥0∞ :=
  lampertiChamberJacobian a y * ENNReal.ofReal
    (translatedBrownianEntranceDensity n (scalarLampertiPrimitive a c x) t (lampertiCoordinates a c y))

theorem measurable_lampertiChamberJacobian (R : ScalarDiffusionRegularOn a b I) :
    Measurable (fun y : interiorStrictChamber I n => lampertiChamberJacobian a y.val) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro i _
  exact (R.lampertiSlope_contDiffOn.continuousOn.comp_continuous
    ((continuous_apply i).comp continuous_subtype_val) (fun y => y.property.2 i)).measurable

theorem measurable_gaussianDysonLampertiDensity (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (t : ℝ≥0) (z : interiorStrictChamber I n) :
    Measurable (fun y : interiorStrictChamber I n => gaussianDysonLampertiDensity a c t z.val y.val) := by
  apply (measurable_lampertiChamberJacobian R).mul
  apply Measurable.ennreal_ofReal
  have hf : Continuous (gaussianDysonDensity t (lampertiCoordinates a c z.val)) := by
    unfold gaussianDysonDensity
    apply Continuous.div_const
    refine Continuous.mul ?_ continuous_vandermonde
    unfold determinantKernel
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply]
    unfold gaussianPDFReal
    fun_prop
  exact (hf.comp (continuous_lampertiCoordinates_subtype R hc)).measurable

theorem measurable_gaussianEntranceLampertiDensity (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (x : ℝ) (t : ℝ≥0) :
    Measurable (fun y : interiorStrictChamber I n => gaussianEntranceLampertiDensity a c x t y.val) := by
  apply (measurable_lampertiChamberJacobian R).mul
  apply Measurable.ennreal_ofReal
  have hf : Continuous (translatedBrownianEntranceDensity n (scalarLampertiPrimitive a c x) t) := by
    unfold translatedBrownianEntranceDensity
    apply Continuous.div_const
    refine (continuous_vandermonde.pow 2).mul (continuous_finsetProd _ fun i _ => ?_)
    unfold gaussianPDFReal
    fun_prop
  exact (hf.comp (continuous_lampertiCoordinates_subtype R hc)).measurable

/-- Exact measure readout on the literal image of a physical Borel event. -/
theorem gaussianDysonLampertiDensity_apply (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (t : PositiveBrownianTime) (z : interiorStrictChamber I n)
    {S : Set (interiorStrictChamber I n)} (hS : MeasurableSet S) :
    ((interiorChamberReferenceMeasure volume I).withDensity
      (fun y => gaussianDysonLampertiDensity a c t.val z.val y.val)) S =
      gaussianDyson n t.val (lampertiChamber R hc z) (lampertiChamber R hc '' S) := by
  rw [withDensity_apply _ hS, gaussianDyson_eq_withDensity,
    withDensity_apply _ ((measurableEmbedding_lampertiChamber R hc).measurableSet_image.mpr hS)]
  exact (lintegral_lampertiChamber_image R hc hS (fun y => ENNReal.ofReal
    (gaussianDysonDensity t.val (lampertiCoordinates a c z.val) y))).symm

/-- The corresponding positive-time readout for the normalized Gaussian
entrance measure at the image of the common starting point. -/
theorem gaussianEntranceLampertiDensity_apply (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (x : ℝ) (t : PositiveBrownianTime)
    {S : Set (interiorStrictChamber I n)} (hS : MeasurableSet S) :
    ((interiorChamberReferenceMeasure volume I).withDensity
      (fun y => gaussianEntranceLampertiDensity a c x t.val y.val)) S =
      translatedBrownianEntranceMeasure n (scalarLampertiPrimitive a c x) t (lampertiChamber R hc '' S) := by
  rw [withDensity_apply _ hS, translatedBrownianEntranceMeasure_eq_density,
    withDensity_apply _ ((measurableEmbedding_lampertiChamber R hc).measurableSet_image.mpr hS)]
  exact (lintegral_lampertiChamber_image R hc hS (fun y => ENNReal.ofReal
    (translatedBrownianEntranceDensity n (scalarLampertiPrimitive a c x) t.val y))).symm

/-- The ambient form of the Gaussian reference readout, for use with a
terminal measure comparison on numerical positions. -/
theorem gaussianDysonLampertiDensity_apply_ambient (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (t : PositiveBrownianTime) (z : interiorStrictChamber I n)
    {S : Set (interiorStrictChamber I n)} (hS : MeasurableSet S) :
    ((interiorChamberReferenceMeasure volume I).withDensity
      (fun y => gaussianDysonLampertiDensity a c t.val z.val y.val)) S =
      (gaussianDyson n t.val (lampertiChamber R hc z)).map Subtype.val
        (lampertiCoordinates a c '' (Subtype.val '' S)) := by
  rw [gaussianDysonLampertiDensity_apply R hc t z hS]
  have hImg : (Subtype.val : StrictY n → (Fin n → ℝ)) '' (lampertiChamber R hc '' S) =
      lampertiCoordinates a c '' (Subtype.val '' S) := by
    rw [image_image, image_image]
    rfl
  rw [← hImg, (strictYEmbedding n).map_apply, (strictYEmbedding n).injective.preimage_image]

/-- Physical coalescence is carried to Gaussian coalescence at the
Lamperti anchor, inside the strictly ordered filter. -/
theorem tendsto_lampertiChamber_coalescingStarts (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hx : x ∈ I) {α : Type*} {l : Filter α}
    (z : α → interiorStrictChamber I n)
    (hz : Tendsto (fun q => (z q).val) l (𝓝 (fun _ => x))) :
    Tendsto (fun q => (lampertiChamber R hc (z q)).val) l
      (coalescingStarts n (scalarLampertiPrimitive a c x)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_), Eventually.of_forall (fun q => (lampertiChamber R hc (z q)).property)⟩
  have hzi : Tendsto (fun q => (z q).val i) l (𝓝[I] x) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_apply i).tendsto _).comp hz, Eventually.of_forall fun q => (z q).property.2 i⟩
  exact ((R.lampertiPrimitive_contDiffOn hc).continuousOn x hx).tendsto.comp hzi

/-- For each positive time and terminal state, the physical reference
density tends to the finite normalized Gaussian entrance density. -/
theorem tendsto_gaussianDysonLampertiDensity_coalescence (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hx : x ∈ I) {α : Type*} {l : Filter α}
    (z : α → interiorStrictChamber I n)
    (hz : Tendsto (fun q => (z q).val) l (𝓝 (fun _ => x)))
    {t : ℝ≥0} (ht : 0 < t) (y : interiorStrictChamber I n) :
    Tendsto (fun q => gaussianDysonLampertiDensity a c t (z q).val y.val) l
      (𝓝 (gaussianEntranceLampertiDensity a c x t y.val)) := by
  have hφ := tendsto_lampertiChamber_coalescingStarts R hc hx z hz
  have hd := (tendsto_gaussianDysonDensity_coalescence (scalarLampertiPrimitive a c x) ht.ne'
    (lampertiCoordinates a c y.val)).comp hφ
  have hJ := (lampertiChamberJacobian_pos R y.property).le
  simpa only [gaussianDysonLampertiDensity, gaussianEntranceLampertiDensity,
    lampertiChamberJacobian, ENNReal.ofReal_mul hJ, Function.comp_apply, lampertiChamber_val] using ENNReal.tendsto_ofReal
      (hd.const_mul (∏ i, scalarLampertiSlope a (y.val i)))

theorem gaussianEntranceLampertiDensity_ne_top (a : ℝ → ℝ) (c x : ℝ) (t : ℝ≥0)
    (y : Fin n → ℝ) : gaussianEntranceLampertiDensity a c x t y ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end InterlacingDiffusions
