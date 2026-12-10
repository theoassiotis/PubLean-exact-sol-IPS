module

public import InterlacingDiffusions.Kernel.OneWallDualRectangle
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualCDFDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangleRanks
import Mathlib.Tactic

/-! Positive-time strict interior mixed rectangles for the actual reflecting
one-wall CDF. Siegmund duality and dual interior atomlessness identify its
CDF with the transposed complement of the full absorbed dual CDF, whose
rectangle law is already checked. Both opposite-end Feller alternatives
are retained. No reflected coalescing restart is assumed or needed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
      else scalarFellerLowerSigma a b I c k q₀.val = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
      else scalarFellerLowerN a b I c k q₀.val = ⊤))

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- The inclusive full primal CDF is the transposed complementary full dual
CDF at positive time and interior arguments. Interior atomlessness, rather
than removal of any physical endpoint mass, justifies the complement. -/
theorem absorbedRealCDF_eq_one_sub_dualCDF {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    F.absorbedRealCDF t x.val y.val = 1-G.absorbedRealCDF t y.val x.val := by
  let μ := (G.interior y).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior y).absorbedLaw_probability t
  have hAtom := (G.interior y).absorbedLaw_singleton_interior R.dual
    (fun N _ hN => hNull N hN) ht x.property
  have hSum := scalar_measureReal_Iic_add_Ici_of_no_atom μ (x.val : EReal)
    measurableSet_Ici hAtom
  rw [F.dual_absorbedTail_eq_CDF G hNull R D L hb hρ hNoise hc hk q₀.property hEnd,
    G.absorbedRealCDF_apply y.property]
  change μ.real (Ici (x.val : EReal)) = 1-μ.real (Iic (x.val : EReal))
  linarith only [hSum]

include G R D hNull hc hk L hb hρ hNoise q₀ hEnd in
/-- Strictly separated source and terminal interior windows give a genuine
probability-range determinant for the actual one-wall primal CDF. The
strict target separation supplies the killed dual's strict source ranks. -/
theorem absorbedRealCDFRectangle_det_mem_Icc_of_strict_rank_separation
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {m : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (r : Fin m ≃ α ⊕ β)
    (x : α → I) (lY uY : β → I) (lX uX : α → I) (yp : β → I)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ i, lY i ≤ uY i)
    (hSource : ∀ ⦃i j⦄, i < j → Sum.elim x uY (r i) < Sum.elim x lY (r j))
    (hTarget : ∀ ⦃i j⦄, i < j → Sum.elim uX yp (r i) < Sum.elim lX yp (r j)) :
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.absorbedRealCDF t) (fun i => (x i).val) (fun i => (lX i).val)
      (fun i => (uX i).val) (fun i => (lY i).val) (fun i => (uY i).val)
      (fun i => (yp i).val)).det ∈ Icc (0 : ℝ) 1 := by
  let r' := r.trans (Equiv.sumComm α β)
  have hDualSource {i j : Fin m} (hij : i < j) :
      Sum.elim yp uX (r' i) < Sum.elim yp lX (r' j) := by
    cases hi : r i <;> cases hj : r j <;>
      simpa only [r',Equiv.trans_apply,Equiv.sumComm_apply,hi,hj,Sum.swap_inl,Sum.swap_inr,Sum.elim_inl,Sum.elim_inr]
        using hTarget hij
  have hDualTarget {i j : Fin m} (hij : i < j) :
      Sum.elim (fun i => (uY i).val) (fun i => (x i).val) (r' i) ≤
        Sum.elim (fun i => (lY i).val) (fun i => (x i).val) (r' j) := by
    have h := Subtype.coe_le_coe.mpr (hSource hij).le
    cases hi : r i <;> cases hj : r j <;>
      simpa only [r',Equiv.trans_apply,Equiv.sumComm_apply,hi,hj,Sum.swap_inl,Sum.swap_inr,Sum.elim_inl,Sum.elim_inr]
        using h
  have hDual := G.absorbedRealCDFRectangle_det_mem_Icc_of_rank_separation R.dual hc
    (fun N _ hN => hNull N hN) t r' yp lX uX (fun i => (lY i).val)
    (fun i => (uY i).val) (fun i => (x i).val) hY hX (fun {_ _} h => hDualSource h) (fun {_ _} h => hDualTarget h)
    (fun i => (lY i).property) (fun i => (uY i).property) (fun i => (x i).property)
  have hShift (i : β) (j : α) :
      flowRankShift (fun k => (r.symm k).val) (.inl j) (.inr i) =
        1-flowRankShift (fun k => (r'.symm k).val) (.inl i) (.inr j) := by
    have h := flowRankShift_sumComm_complement r j i
    change _ = 1-_ at h ⊢
    linarith only [h]
  have hAlg := flowCDFRectangle_det_transposedComplement
    (flowRankShift (fun k => (r'.symm k).val)) (flowRankShift (fun k => (r.symm k).val))
    hShift (G.absorbedRealCDF t) (fun i => (yp i).val) (fun i => (lY i).val)
    (fun i => (uY i).val) (fun i => (lX i).val) (fun i => (uX i).val) (fun i => (x i).val)
  have hComp := F.absorbedRealCDF_eq_one_sub_dualCDF G R D hNull hc hk L hb hρ hNoise q₀ hEnd ht
  have hMat : flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.absorbedRealCDF t) (fun i => (x i).val) (fun i => (lX i).val)
      (fun i => (uX i).val) (fun i => (lY i).val) (fun i => (uY i).val) (fun i => (yp i).val) =
      flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (transposedCDFComplement (G.absorbedRealCDF t)) (fun i => (x i).val)
      (fun i => (lX i).val) (fun i => (uX i).val) (fun i => (lY i).val)
      (fun i => (uY i).val) (fun i => (yp i).val) := by
    ext i j
    cases i <;> cases j <;>
      simp only [flowCDFRectangleMatrix,flowCDFColumnDifferences,Sum.elim_inl,Sum.elim_inr,
        transposedCDFComplement,hComp]
  rw [hMat,← hAlg]
  exact hDual

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
