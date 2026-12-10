module

public import InterlacingDiffusions.Kernel.OneWallDualRectangle
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDFJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangleRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MixedSiegmundOrientation

/-! Mixed rectangles of the actual two-wall primal CDF are probabilities.
The transposed complementary CDF is the full absorbed dual law, including
both absorbing atoms. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u

include hNull in
/-- The interior primal CDF is the complement of the full absorbed dual
CDF with the arguments exchanged. -/
theorem reflectedClosedRealCDF_eq_one_sub_lifetimeAbsorbedCDF
    {t : ℝ≥0} (ht : 0 < t) (x y : I) :
    F.reflectedClosedRealCDF hlu t x.val y.val = 1-G.absorbedRealCDF t y.val x.val := by
  let μ := (G.interior y).absorbedLaw t
  let : IsProbabilityMeasure μ := (G.interior y).absorbedLaw_probability t
  have hAtom := (G.interior y).absorbedLaw_singleton_interior (dualInteriorRegular (E := E))
    (fun N _ hN => hNull N hN) ht x.property
  have hSum := scalar_measureReal_Iic_add_Ici_of_no_atom μ (x.val : EReal) measurableSet_Ici hAtom
  rw [F.reflectedClosedRealCDF_eq_lifetimeAbsorbedTail hlu G t x y, G.absorbedRealCDF_apply y.property]
  change μ.real (Ici (x.val : EReal)) = 1-μ.real (Iic (x.val : EReal))
  linarith only [hSum]

include hc hNull G in
/-- Strictly separated source and terminal interior windows give a genuine
probability-range determinant for the actual two-wall primal CDF. The
strict target separation supplies the killed dual's strict source ranks. -/
theorem reflectedClosedRealCDFRectangle_det_mem_Icc_of_strict_rank_separation
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {m : ℕ}
    (t : ℝ≥0) (ht : 0 < t) (r : Fin m ≃ α ⊕ β)
    (x : α → I) (lY uY : β → I) (lX uX : α → I) (yp : β → I)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ i, lY i ≤ uY i)
    (hSource : ∀ ⦃i j⦄, i < j → Sum.elim x uY (r i) < Sum.elim x lY (r j))
    (hTarget : ∀ ⦃i j⦄, i < j → Sum.elim uX yp (r i) < Sum.elim lX yp (r j)) :
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.reflectedClosedRealCDF hlu t) (fun i => (x i).val) (fun i => (lX i).val)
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
  have hDual := G.absorbedRealCDFRectangle_det_mem_Icc_of_rank_separation (dualInteriorRegular (E := E)) hc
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
  have hComp := F.reflectedClosedRealCDF_eq_one_sub_lifetimeAbsorbedCDF hlu G hNull ht
  have hMat : flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.reflectedClosedRealCDF hlu t) (fun i => (x i).val) (fun i => (lX i).val)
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

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
