import Section6DonorUniform
import ExactSolIPS.Statements

/-! The physical joint law (P_t\Lambda) with its exact Doob density and
normalised uniform fibre (96), expressed in recursive row coordinates. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped ENNReal

namespace ExactSolIPS.Reuse

set_option backward.isDefEq.respectTransparency false

variable {I : Set ℝ} {n : ℕ}

local notation "ArrayRows" => GTPhysicalRow n × LowerRows GTPhysicalRow n
private def section6PhysicalFibre (n : ℕ) : GTPhysicalRow n × LowerRows GTPhysicalRow n → Prop :=
  fun z => z.2 ∈ section6LowerRowsSet n z.1
local notation "Fibre" => Set.ofPred (section6PhysicalFibre n)

/-- The two exact factors under the inverse in (105), in recursive row
coordinates with the strict top chamber in the reference measure. -/
def section6PhysicalGibbsWeight (d : GTPhysicalRow n → ℝ≥0∞) (z : ArrayRows) : ℝ≥0∞ :=
  (Fibre).indicator
    (fun w => d w.1 * ENNReal.ofReal (section6FibreFactorial n / InterlacingDiffusions.vandermonde w.1)) z

theorem section6PhysicalGibbsWeight_eq (d : GTPhysicalRow n → ℝ≥0∞) (z : ArrayRows) :
    section6PhysicalGibbsWeight d z = (by
      classical
      exact if z.2 ∈ section6LowerRowsSet n z.1 then
        d z.1 * ENNReal.ofReal (section6FibreFactorial n / InterlacingDiffusions.vandermonde z.1)
      else 0) := by
  classical
  rw [section6PhysicalGibbsWeight, Set.indicator]
  rfl

/-- A top-row law with an exact density and the uniform Gibbs link give the
physical Doob–Gibbs joint density. The top and lower Lebesgue factors remain
explicit, so pinning the top in (96) does not insert a zero-volume constraint. -/
theorem section6_jointLaw_eq_physicalDensity
    (κ : Measure (GTInteriorRow I n)) [IsFiniteMeasure κ]
    (ρ : Measure (GTPhysicalRow n)) (d : GTPhysicalRow n → ℝ≥0∞) (hd : Measurable d)
    (htop : κ.map Subtype.val = ρ.withDensity d)
    (link : ∀ j, Kernel (GTInteriorRow I (j+1)) (GTInteriorRow I j))
    [∀ j, IsMarkovKernel (link j)]
    (hLink : ∀ j (x : GTInteriorRow I (j+1)),
      Measure.map Subtype.val (link j x) = brownianMeasure x.val) :
    (κ ⊗ₘ lowerRowsLink link n).map
      (mapRowArray (Row := GTInteriorRow I) (Physical := GTPhysicalRow) (fun _ => Subtype.val) n) =
      (ρ.prod (section6LowerRowsVolume n)).withDensity (section6PhysicalGibbsWeight d) := by
  let read (j : ℕ) (x : GTInteriorRow I j) : GTPhysicalRow j := x.val
  let k := mapLowerRows read n
  let mapArray := mapRowArray read n
  let gm (y : GTPhysicalRow n) :=
    ENNReal.ofReal (section6FibreFactorial n / InterlacingDiffusions.vandermonde y)
  have hgm : Measurable gm :=
    (measurable_const.div continuous_vandermonde.measurable).ennreal_ofReal
  have hFibre : MeasurableSet Fibre := measurableSet_section6LowerRowsGraph n
  have hFibreY (y : GTPhysicalRow n) : MeasurableSet (section6LowerRowsSet n y) :=
    hFibre.preimage (measurable_const.prodMk measurable_id)
  have hk : Measurable k := measurable_mapLowerRows read (fun _ => measurable_subtype_coe) n
  have hMap : Measurable mapArray := measurable_mapRowArray read (fun _ => measurable_subtype_coe) n
  ext s hs
  let A := s ∩ Fibre
  have hA : MeasurableSet A := hs.inter hFibre
  let tail (y : GTPhysicalRow n) :=
    gm y * ∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) (y,z) ∂section6LowerRowsVolume n
  have hTail : Measurable tail :=
    hgm.mul ((measurable_const.indicator hA).lintegral_prod_right')
  change ((κ ⊗ₘ lowerRowsLink link n).map mapArray) s = _
  rw [Measure.map_apply hMap hs, Measure.compProd_apply (hMap hs)]
  have hSlice (x : GTInteriorRow I n) :
      lowerRowsLink link n x (Prod.mk x ⁻¹' (mapArray ⁻¹' s)) = tail x.val := by
    let S := Prod.mk x.val ⁻¹' s
    have hS : MeasurableSet S := measurable_prodMk_left hs
    change lowerRowsLink link n x (k ⁻¹' S) = _
    rw [← Measure.map_apply hk hS, ← Kernel.map_apply _ hk]
    change section6UniformLowerRowsKernel link n x S = _
    rw [section6UniformLowerRowsKernel_apply link hLink]
    change (gm x.val • (section6LowerRowsVolume n).restrict (section6LowerRowsSet n x.val)) S = _
    rw [Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    unfold tail
    have hIndicator : (fun z => A.indicator (fun _ => (1 : ℝ≥0∞)) (x.val,z)) =
        (Prod.mk x.val ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext z
      by_cases hz : (x.val,z) ∈ A <;> simp [hz]
    rw [hIndicator, lintegral_indicator (hA.preimage measurable_prodMk_left)]
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
    rfl
  simp_rw [hSlice]
  rw [← lintegral_map hTail measurable_subtype_coe, htop,
    lintegral_withDensity_eq_lintegral_mul _ hd hTail]
  rw [withDensity_apply _ hs]
  have hW : Measurable (section6PhysicalGibbsWeight d) :=
    ((hd.comp measurable_fst).mul (hgm.comp measurable_fst)).indicator hFibre
  rw [← lintegral_indicator hs, lintegral_prod _ (hW.indicator hs).aemeasurable]
  apply lintegral_congr
  intro y
  change d y * (gm y * (∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) (y,z) ∂section6LowerRowsVolume n)) = _
  have hA_y : Measurable (fun z => A.indicator (fun _ => (1 : ℝ≥0∞)) (y,z)) :=
    (measurable_const.indicator hA).comp measurable_prodMk_left
  rw [← mul_assoc, ← lintegral_const_mul _ hA_y]
  apply lintegral_congr
  intro z
  by_cases hS : (y,z) ∈ s <;> by_cases hG : (y,z) ∈ Fibre <;>
    simp [section6PhysicalGibbsWeight, A, hS, hG, gm]

end ExactSolIPS.Reuse
