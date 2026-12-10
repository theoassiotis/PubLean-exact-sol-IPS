module

public import InterlacingDiffusions.Analysis.EdgeBackwardDeterminantParametric
import Mathlib.Tactic

/-! Compact terminal test functions for the actual §4 determinants. The
integral retains the source backward equation and each reflecting face. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Function
open scoped BigOperators

set_option maxSynthPendingDepth 4

namespace InterlacingDiffusions

open Analysis

variable {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
  (S : Fin n → ℤ → ℝ → ℝ → ℝ → ℝ)
  {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKI : ∀ y ∈ K, ∀ j, y j ∈ I)
  (w : (Fin n → ℝ) → ℝ) (hw : ContinuousOn w K)
  (J : ∀ i j : Fin n, ParametricC12JetsOn (Ioi (0 : ℝ) ×ˢ I)
    (fun (z : I) t r => S i ((i.val : ℤ) - j.val) t r z.val))

local notation "terminal" => (fun (y : K) (j : Fin n) =>
  (Subtype.mk ((Subtype.val y) j) (hKI (Subtype.val y) (Subtype.prop y) j) : I))

include hKI in
/-- A compact terminal set with interior coordinates maps continuously to
the coordinatewise interior subtype. -/
theorem edgeBackwardCompactTerminal_continuous : Continuous terminal := by
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp continuous_subtype_val).subtype_mk _

local notation "hTerm" => edgeBackwardCompactTerminal_continuous hKI

/-- The jet family of the determinant on a compact interior terminal set. -/
def edgeBackwardCompactFamily :
    ParametricC12JetsOn (edgeBackwardDomain I) (fun (y : K) t x => edgeDeterminant S t x y.val) :=
  edgeBackwardParametricJets S terminal hTerm J

/-- A signed continuous weight on a compact interior terminal set gives
actual jets of its Lebesgue integral against the edge determinant. -/
def edgeBackwardWeightedIntegralJets :
    C12JetsOn (edgeBackwardDomain I)
      (fun t x => ∫ y in K, w y * edgeDeterminant S t x y) := by
  let M := edgeBackwardCompactFamily S hKI J
  exact C12JetsOn.weightedIntegralOn (K := K) (F := fun y t x => edgeDeterminant S t x y)
    (volume : Measure (Fin n → ℝ)) hK M.jets w hw (isOpen_edgeBackwardDomain (n := n) hI)
    M.continuous_value M.continuous_time M.continuous_space M.continuous_hessian

include hI hK hw J in
/-- Integrating the genuine determinant against a compact terminal test
preserves the complete row backward equation. -/
theorem edgeBackwardWeightedIntegralJets_generator (a b : Fin n → ℝ → ℝ)
    (hPDE : ∀ i j z t r, (t,r) ∈ Ioi (0 : ℝ) ×ˢ I →
      ((J i j).jets z).time t r = a i r * ((J i j).jets z).hessian t r 1 1 +
        b i r * ((J i j).jets z).space t r 1)
    {t : ℝ} {x : Fin n → ℝ} (hx : (t,x) ∈ edgeBackwardDomain I) :
    let L := edgeBackwardWeightedIntegralJets hI S hK hKI w hw J
    L.time t x = ∑ i, (a i (x i) * L.secondPartial i i t x + b i (x i) * L.partial i t x) := by
  let a' (i : Fin n) := -a i (x i)
  let b' (i : Fin n) := -b i (x i)
  let M := edgeBackwardCompactFamily S hKI J
  have hn (y : K) : (M.jets y).time t x + ∑ i,
        (a' i * (M.jets y).secondPartial i i t x + b' i * (M.jets y).partial i t x) = 0 := by
    have h : (M.jets y).time t x = ∑ i,
        (a i (x i) * (M.jets y).secondPartial i i t x + b i (x i) * (M.jets y).partial i t x) := by
      unfold M edgeBackwardCompactFamily
      exact edgeBackwardParametricJets_generator hI S terminal hTerm J a b hPDE y hx
    dsimp only [a',b']
    simpa only [neg_mul, ← neg_add, Finset.sum_neg_distrib, sub_eq_add_neg] using sub_eq_zero.mpr h
  have h := C12JetsOn.weightedIntegralOn_generator_zero (K := K)
    (G := fun y t x => edgeDeterminant S t x y)
    (volume : Measure (Fin n → ℝ)) hK M.jets (isOpen_edgeBackwardDomain (n := n) hI)
    M.continuous_value M.continuous_time M.continuous_space M.continuous_hessian w hw a' b' hx hn
  let L := edgeBackwardWeightedIntegralJets hI S hK hKI w hw J
  change L.time t x + ∑ i, (a' i * L.secondPartial i i t x + b' i * L.partial i t x) = 0 at h
  apply sub_eq_zero.mp
  simpa only [a',b',neg_mul, ← neg_add, Finset.sum_neg_distrib, sub_eq_add_neg] using h

include hI hK hw J in
set_option maxHeartbeats 500000 in
/-- A zero reflecting-coordinate derivative of each actual determinant
entry in the terminal family gives the same zero derivative after integration. -/
theorem edgeBackwardWeightedIntegralJets_coordinate_zero
    {t : ℝ} {x : Fin n → ℝ} (hx : (t,x) ∈ edgeBackwardDomain I) (i : Fin n)
    (hFace : ∀ y ∈ K, HasDerivAt (fun r => edgeDeterminant S t (update x i r) y) 0 (x i)) :
    (edgeBackwardWeightedIntegralJets hI S hK hKI w hw J).partial i t x = 0 := by
  let L := edgeBackwardWeightedIntegralJets hI S hK hKI w hw J
  let M := edgeBackwardCompactFamily S hKI J
  let μ : Measure K := (volume : Measure (Fin n → ℝ)).comap Subtype.val
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure μ := isFiniteMeasure_compactSubtype volume hK
  have hWeight : Continuous (fun y : K => w y.val) := continuousOn_univ.mp
    (hw.comp continuous_subtype_val.continuousOn (fun y _ => y.prop))
  have hSpace : Continuous (fun y : K => (M.jets y).space t x) := continuousOn_univ.mp
    (M.continuous_space.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨hx,mem_univ y⟩))
  have hi : Integrable (fun y : K => w y.val • (M.jets y).space t x) μ := by
    rw [← integrableOn_univ]
    exact (hWeight.smul hSpace).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  change L.space t x (Pi.single i 1) = 0
  change (∫ y : K, w y.val • (M.jets y).space t x ∂μ) (Pi.single i 1) = 0
  rw [ContinuousLinearMap.integral_apply hi]
  have hp (y : K) : (M.jets y).space t x (Pi.single i 1) = 0 :=
    ((M.jets y).coordinate_eq_deriv t x i hx).trans (hFace y.val y.prop).deriv
  simp only [ContinuousLinearMap.smul_apply, hp, smul_zero, integral_zero]

end InterlacingDiffusions
