module

public import InterlacingDiffusions.Kernel.LampertiChamberJacobian
public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation

/-! Terminal tests transported through a compact, retracted Lamperti chart. -/

@[expose] public section
noncomputable section

open Function MeasureTheory Set InterlacingDiffusions.Analysis
open scoped ENNReal

namespace InterlacingDiffusions

/-- A terminal test supported in an open strict chart has a Borel readout
on the Lamperti image. Retraction from outside the chart cannot contribute
to that readout, since it sends the offending coordinate to a chart wall. -/
theorem exists_measurable_lampertiChart_terminal_test
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hChart : S ⊆ interiorStrictChamber (Ioo l u) n)
    (w : (Fin n → ℝ) → ℝ≥0∞)
    (hw : Measurable (fun z : interiorStrictChamber (Ioo l u) n => w z.val)) :
    ∃ H : (Fin n → ℝ) → ℝ≥0∞, Measurable H ∧ ∀ z : Fin n → ℝ,
      H (fun i => retractCoefficient (scalarLampertiPrimitive a c) l u hlu (z i)) =
        S.indicator w z := by
  classical
  let φ := scalarLampertiPrimitive a c
  let V := interiorStrictChamber (Ioo l u) n
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) n
  let Ψ (z : V) := lampertiCoordinates a c z.val
  let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
  have hVI : V ⊆ interiorStrictChamber I n := fun z hz =>
    ⟨hz.1,fun i => hseg (Ioo_subset_Icc_self (hz.2 i))⟩
  let ι (z : V) : interiorStrictChamber I n := ⟨z.val,hVI z.property⟩
  have hι : MeasurableEmbedding ι := by
    let e := MeasurableEmbedding.subtype_coe
      (show IsOpen V from isOpen_interiorStrictChamber isOpen_Ioo n).measurableSet
    let f := MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun z : interiorStrictChamber I n => z.val) h), measurable_subtype_coe.subtype_mk, ?_⟩
    intro S hS
    apply f.measurableSet_image.mp
    rw [image_image]
    exact e.measurableSet_image.mpr hS
  have hΨ : MeasurableEmbedding Ψ :=
    (measurableEmbedding_lampertiCoordinates_subtype R hc).comp hι
  let H := Function.extend Ψ (fun z : V => S.indicator w z.val) (fun _ => 0)
  have htest : Measurable (fun z : V => S.indicator w z.val) := by
    change Measurable ((Subtype.val ⁻¹' S).indicator (fun z : V => w z.val))
    exact hw.indicator (hS.preimage measurable_subtype_coe)
  refine ⟨H,hΨ.measurable_extend htest measurable_const,?_⟩
  intro z
  change H (Φ z) = S.indicator w z
  by_cases hz : z ∈ V
  · have hφ : Φ z = Ψ ⟨z,hz⟩ := funext fun i =>
      retractCoefficient_eq hlu (Ioo_subset_Icc_self (hz.2 i))
    rw [hφ]
    exact hΨ.injective.extend_apply _ _ _
  · have hNo : Φ z ∉ range Ψ := by
      rintro ⟨y,hy⟩
      have hΦU : Φ z ∈ U := by
        rw [← hy]
        change lampertiCoordinates a c y.val ∈ interiorStrictChamber (Ioo (φ l) (φ u)) n
        rw [← lampertiCoordinates_image_chart R hc hlu hseg]
        exact ⟨y.val,y.property,rfl⟩
      have hInside (i : Fin n) : z i ∈ Ioo l u := by
        have hz' := hΦU.2 i
        refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
        · have he : Φ z i = φ l := by
            unfold Φ retractCoefficient
            rw [projIcc_of_le_left hlu h]
          exact hz'.1.ne he.symm
        · have he : Φ z i = φ u := by
            unfold Φ retractCoefficient
            rw [projIcc_of_right_le hlu h]
          exact hz'.2.ne he
      have he : Φ z = lampertiCoordinates a c z := funext fun i =>
        retractCoefficient_eq hlu (Ioo_subset_Icc_self (hInside i))
      refine hz ⟨fun i j hij => ?_,hInside⟩
      have hmono := (R.strictMonoOn_lampertiPrimitive hc).mono hseg
      have hlt := hΦU.1 hij
      rw [he] at hlt
      exact (hmono.lt_iff_lt (Ioo_subset_Icc_self (hInside i))
        (Ioo_subset_Icc_self (hInside j))).mp hlt
    dsimp only [H]
    rw [Function.extend_apply' _ _ _ hNo, indicator_of_notMem (fun hs => hz (hChart hs))]

end InterlacingDiffusions
